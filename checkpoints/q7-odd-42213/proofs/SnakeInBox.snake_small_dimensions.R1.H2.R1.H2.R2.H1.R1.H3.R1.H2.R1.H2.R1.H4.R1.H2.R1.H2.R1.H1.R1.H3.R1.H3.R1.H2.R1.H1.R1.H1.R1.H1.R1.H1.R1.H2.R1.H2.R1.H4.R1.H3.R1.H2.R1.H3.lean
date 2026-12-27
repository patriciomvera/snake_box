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
private def s2601304 : Store4 := (node (node (node (node (node (lf 155653) (lf 1450033) (lf 121510330671253) (lf 141304291885304)) (node (lf 112709673787525) (lf 1548349) (lf 1144037465285902542) (lf 3187075)) (node (lf 1220745) (lf 7822338331541218279556) (lf 1925347) (lf 116560447045686)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 16980549813) (lf 16912449643))) (node (node (lf 4630585349) (lf 97318457376912) (lf 549489738181656602) (lf 3211529)) (node (lf 3422740499) (lf 138551150198956) (lf 1099008067021586596) (lf 139647641436176)) (node (lf 270353) (lf 127007486173319) (lf 8523735119) (lf 15033983072)) (node (lf 483373) (lf 1695943) (lf 17249018101) (lf 483373))) (node (node (lf 4764803079) (lf 1482805) (lf 6510321749) (lf 3195179)) (node (lf 46732801122309) (lf 17114325167) (lf 127008828350631) (lf 16912769148)) (node (lf 29140078370853) (lf 128106595147913) (lf 60480388137008) (lf 15772221512)) (node (lf 4094042157) (lf 6510223377) (lf 9372081034554964132026) (lf 4094042157))) (node (node (lf 9740061023700435124228) (lf 12819292339) (lf 15101288663) (lf 3162443)) (node (lf 14429642899) (lf 1728707) (lf 66527500509225) (lf 100067638165556)) (node (lf 30239321546759) (lf 1925339) (lf 2023651) (lf 136353804124246)) (node (lf 4228259887) (lf 6107619411) (lf 2089087) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 1098995421161226388) (lf 3162371)) (node (lf 13892722831) (lf 68723570860085) (lf 6510215200) (lf 92368640737296)) (node (lf 14698111123) (lf 56630687899719) (lf 8389500973) (lf 12214689846)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 17114800375) (lf 138555109113976))) (node (node (lf 10000343173) (lf 3959857203) (lf 2056411) (lf 3293463)) (node (lf 14161191059) (lf 4228309039) (lf 1099008067021340836) (lf 12080930868)) (node (lf 1319057) (lf 8486466157489704943750) (lf 140203773452495) (lf 1925315)) (node (lf 1433773) (lf 1712209) (lf 2056315) (lf 1433773))) (node (node (lf 10134560903) (lf 32988905898004) (lf 68725718556749) (lf 3326251)) (node (lf 12147925125) (lf 4161241136) (lf 9076843046387410583718) (lf 11274838056)) (node (lf 10773132750418740527108) (lf 1044949476249747592) (lf 1007699) (lf 117661971955796)) (node (lf 7315365933) (lf 123709085573265) (lf 68727664902204) (lf 7315365933))) (node (node (lf 110510650499207) (lf 1499305) (lf 17114603735) (lf 3342667)) (node (lf 12282159239) (lf 46734143692805) (lf 136904835915977) (lf 116560312827956)) (node (lf 56628540137479) (lf 6241787981) (lf 2056403) (lf 15033262176)) (node (lf 7449468967) (lf 14295916691) (lf 8523825214) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 3288670225) (lf 5839142982) (lf 3227907)) (node (lf 2951695242168969035784) (lf 499757) (lf 17248821409) (lf 13087408144)) (node (lf 6241394709) (lf 98531217785703672605851654) (lf 16980484269) (lf 139650191573046)) (node (lf 468400752277372936) (lf 7449731143) (lf 17114783975) (lf 468400752277372936))) (node (node (lf 11074117765) (lf 92484965266054652776169490) (lf 53332555817045) (lf 3309861)) (node (lf 14161240211) (lf 69823216672815) (lf 495453140528414790) (lf 13423108168)) (node (lf 319523) (lf 44535120453641) (lf 1076488969238724782) (lf 16913031292)) (node (lf 1433763) (lf 53331750412305) (lf 8523833435) (lf 1433763))) (node (node (lf 11208417415) (lf 34638307680295) (lf 123709890978005) (lf 3350935)) (node (lf 954862087049461892) (lf 4026925088) (lf 8121032807) (lf 117659019165736)) (node (lf 11342749829) (lf 745551) (lf 679987) (lf 15772319828)) (node (lf 15906250925) (lf 123709085524113) (lf 141304224653533) (lf 15906250925))) (node (node (lf 92918464454789) (lf 2039989) (lf 2089185) (lf 3162467)) (node (lf 118209782145171) (lf 117111747322053) (lf 1117020816129196200) (lf 12080472116)) (node (lf 96218610196615) (lf 5167947789) (lf 1728691) (lf 139653010145376)) (node (lf 11879702695) (lf 8043744303020015894674) (lf 141304358953199) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 97318524493969) (lf 14430134471) (lf 3318163)) (node (lf 7674638256168252850316) (lf 8389107765) (lf 1892579) (lf 126453501706256)) (node (lf 414364153214615564) (lf 127008023060679) (lf 1957999) (lf 14228676692)) (node (lf 11342749833) (lf 14027448519) (lf 16577781943) (lf 11342749833))) (node (node (lf 13221798021) (lf 12550856883) (lf 6241869909) (lf 3227943)) (node (lf 46732801122323) (lf 17114325179) (lf 135805726957799) (lf 15436374118)) (node (lf 1368227) (lf 468418346611146760) (lf 7449747505) (lf 117661166649416)) (node (lf 1925307) (lf 53331750395921) (lf 16980599003) (lf 1925307))) (node (node (lf 1122313) (lf 34088551858214) (lf 139103322218709) (lf 3342661)) (node (lf 1252030384766599174) (lf 680003) (lf 66527500754985) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 1794253) (lf 2007267) (lf 123159664394326)) (node (lf 12684992653) (lf 1728595) (lf 9445872513900345000124) (lf 12684992653))) (node (node (lf 110512261111941) (lf 4228358203) (lf 17114521807) (lf 3342701)) (node (lf 118209782145159) (lf 117111478853765) (lf 876643) (lf 139650057355316)) (node (lf 127005875364007) (lf 15906513101) (lf 16712114389) (lf 138553901154406)) (node (lf 16040452263) (lf 50583239802900) (lf 141304359002361) (lf 16040452263))))) (node (node (node (node (lf 155655) (lf 3288719401) (lf 1098999269653364932) (lf 141304291885280)) (node (lf 112711552868493) (lf 4094124085) (lf 1843297) (lf 3219847)) (node (lf 87970997764232) (lf 1630279) (lf 2056427) (lf 117659958689846)) (node (lf 1384489) (lf 15906611405) (lf 2007253) (lf 16913358972))) (node (node (lf 2483200005) (lf 97318323159184) (lf 1810651) (lf 3326217)) (node (lf 5570224147) (lf 1564735) (lf 1062977070576468132) (lf 11274616867)) (node (lf 6509830161) (lf 127008023044231) (lf 8523735087) (lf 15435874371)) (node (lf 876589) (lf 16040714439) (lf 16712114409) (lf 876589))) (node (node (lf 2617434119) (lf 32988906012708) (lf 68725987057741) (lf 3244331)) (node (lf 12147925139) (lf 4228358193) (lf 9076870068535266394310) (lf 17046986878)) (node (lf 29139809902597) (lf 1044949476249747652) (lf 60480119504944) (lf 136352864600136)) (node (lf 7315267629) (lf 101553310987325458780586000) (lf 2072701) (lf 7315267629))) (node (node (lf 9740205138888510980100) (lf 9076653868811560468630) (lf 17114603739) (lf 3195211)) (node (lf 1237127) (lf 1859779) (lf 16712016103) (lf 12080144436)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 2023635) (lf 138552827412566)) (node (lf 7449485359) (lf 5839151123) (lf 69827243663423) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 3288703017) (lf 9003002017000365523092) (lf 3187075)) (node (lf 11745222791) (lf 4094074925) (lf 53332488618016) (lf 98965710602256)) (node (lf 119859250946194) (lf 47833655336967) (lf 7315497005) (lf 15772074038)) (node (lf 26940786647049) (lf 1695823) (lf 16712130791) (lf 139654620758136))) (node (node (lf 11074084997) (lf 3557187603) (lf 1794203) (lf 3244315)) (node (lf 12013723795) (lf 8523341879) (lf 1892455) (lf 12215148598)) (node (lf 1843361) (lf 1646665) (lf 140203773452463) (lf 16643981379)) (node (lf 1417379) (lf 53331750412361) (lf 8523849851) (lf 1417379))) (node (node (lf 11208302727) (lf 12685058213) (lf 6241820749) (lf 3227955)) (node (lf 14295408773) (lf 4161241120) (lf 9076870068535266164902) (lf 13087604776)) (node (lf 95119098552453) (lf 1044949476249731208) (lf 1007667) (lf 123159530176596)) (node (lf 11879686309) (lf 123709085556937) (lf 68727664771132) (lf 11879686309))) (node (node (lf 11342520455) (lf 2039991) (lf 1843415) (lf 3211601)) (node (lf 14429642887) (lf 46734412128261) (lf 128108608430249) (lf 117659824472116)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 2056371) (lf 15772418144)) (node (lf 4228243471) (lf 14698602707) (lf 8523726910) (lf 4228243471)))) (node (node (node (lf 1597575) (lf 401449) (lf 5839142934) (lf 3252619)) (node (lf 6493974569610265067656) (lf 8389107757) (lf 1153045214430625952) (lf 116557896908816)) (node (lf 6241624097) (lf 118211393167559) (lf 15906480301) (lf 13422362691)) (node (lf 468400752277356552) (lf 5302181903) (lf 17114783959) (lf 468400752277356552))) (node (node (lf 13221601413) (lf 12282405043) (lf 68725987057755) (lf 3326245)) (node (lf 7748434236364146507923) (lf 11732696719070832541742) (lf 495453140528414758) (lf 14228414548)) (node (lf 417827) (lf 468418346611163204) (lf 1144045712696787118) (lf 17046683715)) (node (lf 1532079) (lf 53331750395977) (lf 8523833403) (lf 1532079))) (node (node (lf 13355901063) (lf 34638307680279) (lf 139103322218715) (lf 3178821)) (node (lf 1237015) (lf 1597507) (lf 7047274569) (lf 123156577386536)) (node (lf 12148121765) (lf 12175328519692063703106) (lf 67076786634802) (lf 136353669906516)) (node (lf 12684992677) (lf 1008921229322191048) (lf 141304224653501) (lf 12684992677))) (node (node (lf 110510650499205) (lf 2039977) (lf 17114554583) (lf 3309923)) (node (lf 12282159239) (lf 13758963909) (lf 1925227) (lf 15772057652)) (node (lf 127005338443943) (lf 7315628109) (lf 9224480056518695862450) (lf 15435915366)) (node (lf 12819243183) (lf 1744981) (lf 17249067247) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 1108003719927611542) (lf 3326211)) (node (lf 7674638256168252850312) (lf 139100906021045) (lf 15906709701) (lf 15771762704)) (node (lf 1269903) (lf 118210990497927) (lf 8523735143) (lf 14362001475)) (node (lf 15637749897) (lf 1712335) (lf 16577650871) (lf 15637749897))) (node (node (lf 7231862348606289805445) (lf 12282388627) (lf 8389369947) (lf 3309863)) (node (lf 3556941829) (lf 12819292335) (lf 131407277777095) (lf 1925283)) (node (lf 1466531) (lf 114912455614661) (lf 7315726385) (lf 123158724870216)) (node (lf 1053944579064430754) (lf 6510223433) (lf 16980598971) (lf 1053944579064430754))) (node (node (lf 40134925950983) (lf 34088551858198) (lf 139103322218701) (lf 3162439)) (node (lf 1252047976952643590) (lf 811075) (lf 8121032777) (lf 136350717116456)) (node (lf 1368103) (lf 1695939) (lf 2007251) (lf 126458199326806)) (node (lf 15906349229) (lf 5839167571) (lf 9445872513899808129212) (lf 15906349229))) (node (node (lf 11342585993) (lf 4094124083) (lf 1761487) (lf 3285391)) (node (lf 1237141) (lf 13490495621) (lf 1007723) (lf 12214362166)) (node (lf 127005338427527) (lf 14027432077) (lf 16712114357) (lf 139653412798566)) (node (lf 16040583343) (lf 46734747664404) (lf 141304359002337) (lf 16040583343))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719401) (lf 990909030104334484) (lf 141304291852512)) (node (lf 112161729912964) (lf 499771) (lf 6510313552) (lf 3309947)) (node (lf 1270064576834265106) (lf 47834058006599) (lf 1941613) (lf 123157516910646)) (node (lf 26940786663461) (lf 14832738445) (lf 2007221) (lf 17046683755))) (node (node (lf 4630683653) (lf 1466419) (lf 16846135515) (lf 3211543)) (node (lf 10134659219) (lf 4228341815) (lf 1099005867595432100) (lf 11275624488)) (node (lf 794657) (lf 7896134315035445444742) (lf 69826438291535) (lf 15436636262)) (node (lf 483375) (lf 1958095) (lf 17249018089) (lf 483375))) (node (node (lf 4764917767) (lf 32988906012692) (lf 6510321741) (lf 3260715)) (node (lf 14295408787) (lf 4094042145) (lf 9076870068535266394278) (lf 98967321215016)) (node (lf 29140078338053) (lf 936859236700815496) (lf 59380607877168) (lf 138551887888456)) (node (lf 4094009381) (lf 123709085573321) (lf 68727731888189) (lf 4094009381))) (node (node (lf 9731907719) (lf 12282405033) (lf 1843419) (lf 3244363)) (node (lf 1499287) (lf 1613893) (lf 15638257865) (lf 13087703092)) (node (lf 56627600613383) (lf 1679437) (lf 2023603) (lf 139652339056726)) (node (lf 4228243495) (lf 14430150867) (lf 8523825262) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 3288702993) (lf 1098999269653250196) (lf 3195139)) (node (lf 13892968591) (lf 499765) (lf 17248821469) (lf 100065222246416)) (node (lf 4093911067) (lf 56630687948871) (lf 13429788191944845393964) (lf 136351656640566)) (node (lf 468400752277372964) (lf 5436465223) (lf 16712130775) (lf 139654889193596))) (node (node (lf 13221568645) (lf 3959873587) (lf 14698569883) (lf 3178789)) (node (lf 14161207443) (lf 8523341871) (lf 61029808365639) (lf 1335363)) (node (lf 15100813457) (lf 44535120453701) (lf 131407143362735) (lf 16644595832)) (node (lf 1532077) (lf 5436465225) (lf 8389615707) (lf 1532077))) (node (node (lf 13355786375) (lf 9002857884217955877012) (lf 8389369941) (lf 3162431)) (node (lf 14295670933) (lf 34088887386144) (lf 9076870067985174806694) (lf 109962437656616)) (node (lf 11611218085) (lf 647245) (lf 811091) (lf 126458065109076)) (node (lf 12685025453) (lf 114912724066449) (lf 68726725247036) (lf 12685025453))) (node (node (lf 13490004103) (lf 1482921) (lf 17114603727) (lf 3293521)) (node (lf 14429905047) (lf 11953832472922519257092) (lf 16712016073) (lf 123157382692916)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 1859795) (lf 136354475212896)) (node (lf 7449600047) (lf 14430134419) (lf 141304358985967) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 3288670225) (lf 47834259308566) (lf 3260675)) (node (lf 7674566190327676371080) (lf 1024061) (lf 1859683) (lf 117657408552976)) (node (lf 6241624085) (lf 127007486189767) (lf 139104127393965) (lf 13423370312)) (node (lf 11879653543) (lf 7449731087) (lf 17114783927) (lf 11879653543))) (node (node (lf 11074183301) (lf 12550840499) (lf 6510321755) (lf 3162407)) (node (lf 1220629) (lf 12819325111) (lf 468430992672604198) (lf 14362632278)) (node (lf 811043) (lf 468414498119122952) (lf 7449976913) (lf 17047249022)) (node (lf 1925295) (lf 5436448841) (lf 114248139091603012690067514) (lf 1925295))) (node (node (lf 13356032135) (lf 30239992635415) (lf 139103053766869) (lf 3227973)) (node (lf 47832446984211) (lf 565315) (lf 7047274537) (lf 126455112319016)) (node (lf 11611185285) (lf 1695949) (lf 2023669) (lf 138552693194836)) (node (lf 11611185293) (lf 941365585509941392) (lf 9445872513900345131228) (lf 11611185293))) (node (node (lf 11342520453) (lf 136351657132200) (lf 1794263) (lf 3342691)) (node (lf 14429642887) (lf 112713432342661) (lf 893035) (lf 136351522422836)) (node (lf 127005875314855) (lf 14027432133) (lf 16980582645) (lf 15772467302)) (node (lf 12819226791) (lf 51132995510293) (lf 17114816751) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 97318457409704) (lf 6241869907) (lf 3350935)) (node (lf 1204243) (lf 139100905971885) (lf 15906414757) (lf 136349106503696)) (node (lf 855771900466610318) (lf 127007083520135) (lf 7449927759) (lf 14362894422)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 2039929) (lf 8560081976655523119240))) (node (node (lf 1105927) (lf 12550824083) (lf 53332555767885) (lf 3326247)) (node (lf 5704425477) (lf 140200551833775) (lf 131407277777063) (lf 16643981347)) (node (lf 1859747) (lf 110514274869385) (lf 7315529777) (lf 126457259802696)) (node (lf 1417261) (lf 53331750363153) (lf 17114816731) (lf 1417261))) (node (node (lf 40134925950981) (lf 30239925518358) (lf 139103053717709) (lf 3293511)) (node (lf 1237139) (lf 1614019) (lf 8121032745) (lf 138549740404776)) (node (lf 30239724216359) (lf 1794255) (lf 2007219) (lf 14362173526)) (node (lf 15906218125) (lf 6107603027) (lf 9335178535360133824700) (lf 15906218125))) (node (node (lf 13490069641) (lf 12819341499) (lf 2089175) (lf 3252619)) (node (lf 1237129) (lf 14295867589) (lf 1941739) (lf 13087719478)) (node (lf 127005875298439) (lf 14832738501) (lf 2072821) (lf 16643981419)) (node (lf 16040452239) (lf 50583239688212) (lf 141304358969569) (lf 16040452239))))) (node (node (node (node (lf 1106053) (lf 401455) (lf 1098999269653364884) (lf 141304157634784)) (node (lf 9731956871) (lf 8389107771) (lf 6510313504) (lf 10939924496)) (node (lf 12550627475) (lf 43435608825863) (lf 8389501005) (lf 126456051843126)) (node (lf 22542605918217) (lf 15906480269) (lf 16443416757) (lf 17047576702))) (node (node (lf 4630814725) (lf 3691421747) (lf 1794259) (lf 3277079)) (node (lf 12013707411) (lf 8523341883) (lf 1099008066618687652) (lf 12080021539)) (node (lf 6509830161) (lf 8486430125394151096454) (lf 69826438291503) (lf 1925187)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 1153058410315284712) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 29140413874196) (lf 8389402717) (lf 3309867)) (node (lf 117110136283283) (lf 34088887386144) (lf 8781695141208057757862) (lf 100066832859176)) (node (lf 10773096719422698307588) (lf 1044945627757707400) (lf 1007715) (lf 139651399532616)) (node (lf 7315234853) (lf 114912858284177) (lf 68727664902236) (lf 7315234853))) (node (node (lf 92918464454791) (lf 1499317) (lf 15101255887) (lf 3293515)) (node (lf 1761431) (lf 46734412161093) (lf 15638257833) (lf 109963242962996)) (node (lf 56628540203047) (lf 5436448837) (lf 2056419) (lf 126458870415456)) (node (lf 3154436111) (lf 14698586323) (lf 69827176546366) (lf 3154436111)))) (node (node (node (lf 1204359) (lf 401453) (lf 1761367) (lf 3219847)) (node (lf 44532435656713) (lf 8389107765) (lf 17248821457) (lf 9664225296)) (node (lf 4093911061) (lf 56630687883271) (lf 16980484301) (lf 138550679928886)) (node (lf 468396903785332744) (lf 7449747535) (lf 16712130743) (lf 468396903785332744))) (node (node (lf 10000375941) (lf 3691405331) (lf 1810525) (lf 3227941)) (node (lf 12013756563) (lf 69823216705591) (lf 61029808136231) (lf 1597603)) (node (lf 303139) (lf 40136939708425) (lf 1144045712696983758) (lf 16912449603)) (node (lf 1925293) (lf 6510223439) (lf 8389615675) (lf 1925293))) (node (node (lf 13355835527) (lf 1499191) (lf 8389369933) (lf 3277119)) (node (lf 117110136283269) (lf 4161142816) (lf 1908841) (lf 116559507521576)) (node (lf 12148088997) (lf 745549) (lf 811059) (lf 14227955796)) (node (lf 11879686285) (lf 123709085556881) (lf 139105067180253) (lf 11879686285))) (node (node (lf 9731907717) (lf 16711590057) (lf 1843407) (lf 3318163)) (node (lf 12282159251) (lf 11953868503918561476612) (lf 15638012073) (lf 126455917625396)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 1859763) (lf 138553498501216)) (node (lf 4058562945784431820814) (lf 14698569875) (lf 17249067259) (lf 4058562945784431820814)))) (node (node (node (lf 1597587) (lf 401425) (lf 5839044630) (lf 3293443)) (node (lf 7674638247921714299016) (lf 68723570810925) (lf 13060772241828601151522) (lf 123154966773776)) (node (lf 6241624077) (lf 113812943986823) (lf 1135037413930401964) (lf 14227767363)) (node (lf 11342766217) (lf 495439944778039310) (lf 16577781975) (lf 11342766217))) (node (node (lf 13221666949) (lf 12148170899) (lf 68725718605909) (lf 3211559)) (node (lf 3556941843) (lf 140200551866551) (lf 495453140528185382) (lf 15033720928)) (node (lf 1351843) (lf 468418346611163144) (lf 7449976881) (lf 116561655005256)) (node (lf 1532067) (lf 6510223437) (lf 17114833147) (lf 1532067))) (node (node (lf 7305658333200028598407) (lf 34638307581975) (lf 123709890928845) (lf 3293509)) (node (lf 47832446984199) (lf 581699) (lf 66527500755017) (lf 11275165736)) (node (lf 12148056197) (lf 1679555) (lf 2056437) (lf 139652204838996)) (node (lf 15906218149) (lf 1008921229322190992) (lf 9445872513900345131196) (lf 15906218149))) (node (node (lf 13490004101) (lf 1531963) (lf 2089179) (lf 3309933)) (node (lf 14429905047) (lf 14295834821) (lf 909419) (lf 138550545711156)) (node (lf 127004935774343) (lf 14832771277) (lf 2040053) (lf 136354877866086)) (node (lf 11745419407) (lf 50583239802948) (lf 9445881521099734106302) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 97318457409680) (lf 8255152219) (lf 3178761)) (node (lf 1543675923) (lf 103916332548268) (lf 1099008067021586628) (lf 138548129792016)) (node (lf 1318945) (lf 127008023109831) (lf 7449927727) (lf 15033172035)) (node (lf 385069) (lf 14027448463) (lf 16712130793) (lf 385069))) (node (node (lf 1543577607) (lf 6863008549520194945170) (lf 68725987057749) (lf 3162411)) (node (lf 5704687637) (lf 17114325175) (lf 128108608413863) (lf 16644333688)) (node (lf 1351717) (lf 128107132035271) (lf 60480388137040) (lf 13422649416)) (node (lf 3288703013) (lf 5436416017) (lf 17114816699) (lf 3288703013))) (node (node (lf 40134926016521) (lf 34088551759894) (lf 1135030266232520908) (lf 3342663)) (node (lf 12282159251) (lf 1630403) (lf 7047028777) (lf 139649252048936)) (node (lf 56628003282983) (lf 1794243) (lf 2056439) (lf 15772336214)) (node (lf 3288719399) (lf 5704933395) (lf 9445872510601273245884) (lf 3288719399))) (node (node (lf 13490266249) (lf 9224227824150620029082) (lf 2089167) (lf 3162491)) (node (lf 1319061) (lf 14295801989) (lf 1958123) (lf 109963377180726)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 16980549845) (lf 16644923512)) (node (lf 8781505959783715618958) (lf 121510330785941) (lf 141304224751841) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10422dac4fb0b69 0x1344383478f8612 0x1e4e2d585e88f23 0x17a23cac3db0825) (w 0x1dc00c47978a92 0x155c2ed479980da 0xc2420b45578bbe 0x128c2ac84a88bb7)) (q (w 0xac40ae82588947 0x18b43218147034e 0x1824308860b0c26 0x146c2f344a9800a) (w 0x11bc23283628bbf 0x1e762a884128f37 0x1016206855b0809 0x15fc2ea8569080d))) (q (q (w 0x1e7e113825a881b 0x15fc3d0c5b70ba9 0x1e961ed83f88f47 0x1e9e06e80e30031) (w 0x1ea606782f90811 0x1eae11d82390215 0x1e862ba85f90f41 0x1eb637a86f70df2)) (q (w 0x10423d7c0cd080d 0x16dc2ec47b187b6 0x1ed62bc85a68f67 0x1ede13682710db5) (w 0x4723dcc5f90b4d 0x13bc24f47bb857e 0x165c0ba84c88f7b 0xc6426447bf8632)))) (q (q (q (w 0x1f0e18c841a8f83 0x1f1620885490bc9 0x1bd23e3c2f10805 0x1f263db86c504e6) (w 0x1eba3e5c5b70bad 0xaac2f447af8b0e 0x1f3e2fd87b28f9b 0x36a3e8c62501b1)) (q (w 0x79c12c47d38c4a 0xbc420241e783d6 0x1f56113824683d7 0x1f5e2c4858d0ec9) (w 0x15ee2bd85750ded 0x1d5a30cc6190c51 0x1f6637c8629819a 0xd4c323866f0ccd))) (q (q (w 0xe543e247db834e 0xa042ec43938726 0x18743244395885e 0xf942034649834e) (w 0x1f763cb84108f8b 0x1b823efc2a3059d 0x1b1a3f0c6c504d2 0x1f863f0826d04ce)) (q (w 0x1f8e1a383750691 0x1cb635f872d0031 0x1f9636b82690e11 0x6ea3f3c31b0835) (w 0x15c420d42b7856e 0x1fae1bf83628fd3 0x17a23f6c3db07f5 0x15441fd47ef8b62))))) (q (q (q (q (w 0x191e32381a68fe3 0x1fce2bf84590f9d 0x1fd636982730ed9 0x1fde211837d06c5) (w 0x39c35a871d0f4d 0x1c6435987a68ff3 0x1fee01a84a48f4f 0x111c3fec2990b95)) (q (w 0xd2c1bb84048fff 0xfa41b1879905e2 0xbdc204479987ce 0x1e6616f87991003) (w 0x200e06580c50031 0x40a3ccc2df0f32 0x84c168480580fa 0xaac10982ce900f))) (q (q (w 0x202e2fc87651013 0x202c3b1828f100d 0x203608f82d09017 0x200c20487f7080d) (w 0x10a42f785c08fef 0x1fda2f7c1b50366 0x16ac2e5480387ca 0x20461bc849e901f)) (q (w 0x1b82409c3d306ea 0x96240ac26b04e2 0xa3c40748178556 0x206e11382429033) (w 0x4741d0842b0901 0x4e418a87988857 0x12923ccc4bf00aa 0xa64121481d85ee)))) (q (q (q (w 0x20862a585ca903f 0x1222411c5510489 0x4fc0c648258776 0x20a609f84a0904f) (w 0x205c415c54b0f99 0x20be14682d0905b 0x1842418c22704b1 0x20ce00286430cfa)) (q (w 0x127c25281d70a2d 0xa6c14e81ba906b 0x20de0428096853b 0x14306860f0fa1) (w 0x20e6223848a8c1f 0xfda41dc2ff1069 0x143c24f483d85ca 0x210628784a0907f))) (q (q (w 0x210e11e85bb0ae5 0x186a422c14f0941 0x8dc059461b8c3a 0x211e11c85728c3b) (w 0x10fc424c2950b95 0x194c176484b8b56 0xd4c330884d8c16 0x21462d585c6909f)) (q (w 0x15ca429c2ab1061 0x2fc1fc48558b72 0x152c12c48578882 0x89c0ad881690b3) (w 0x21762bb85a690b7 0xb4242fc3bb0915 0x6540bf4861851e 0x16fc0dd486383e2)))))) (q (q (q (q (q (w 0x137c109819090cb 0x137c1dd833690cf 0x21ae113825c90d3 0x1222436c5090b91) (w 0x1844002486f8782 0x15dc24f46118c26 0x21c601c81588c27 0x69a439c1730375)) (q (w 0x152c12248339066 0x21de113824490eb 0xeec1994879851e 0x190e32181a690f7) (w 0x172a332c66506a5 0x21fe1fb887d8a92 0x8fa421c3ed1085 0x144425040af815e))) (q (q (w 0x220e2a585e89103 0x182e30586090009 0x1826002884d0c11 0x184a426c441090d) (w 0x140c4324885907a 0xfbe1f7857290cb 0x172c28285491109 0xf6c20a48858b9a)) (q (w 0x22262db85f6910f 0x215a431c13910c5 0x76c14f488b87b6 0x2d42178406911b) (w 0x224617f84a4911f 0x10aa449c5510829 0x96412e82a301a6 0x20864108244912b)))) (q (q (q (w 0x1ffa44bc0d304b9 0xbfc20247ff8b56 0x226e17b84029133 0x22761f4823b0ae5) (w 0xaac44fc125059d 0x1be4451c2131143 0x9c43e486f70bf2 0x1c02452c59d102a)) (q (w 0x26a453c82d0f62 0x22942d348a98252 0x22962bd84bf0b16 0x219a455c4410f49) (w 0x21c424f48ad80be 0x1292457c50f1082 0x8fc00481590602 0x22bc1b185b90ae6))) (q (q (w 0x22c41f583629163 0x6cc0da8803115e 0xc7c139817f0352 0x15416f858b0272) (w 0x229412084c1097e 0x20b436348af84d6 0x22ce1d083249163 0x22be02a82df115e)) (q (w 0x26c04c806f0109 0x225611388948133 0x225245ac88b0ead 0x22d43b248958906) (w 0x1c0c092880a916b 0x169c1358319114a 0x22c4453858b097e 0x6d43cc88b50606))))) (q (q (q (q (w 0x17e402a813902fe 0x12fc2c585a704e6 0x229413588af0632 0x201c36e480b82b6) (w 0x202c092828d04e6 0x912405c577114a 0x15cc1128299017e 0x9cc0bf84190bde)) (q (w 0x22962e180550272 0x16ac45287cd0e05 0xc0c2c587b104d6 0x1ec640585770982) (w 0x4e440187cd0e01 0x1fdc4168700914b 0x56c4528481084e 0x120c02a82df0272))) (q (q (w 0x9cc0bf44278742 0x4e41358427036a 0x202c2d5857700aa 0xc7c40144278f62) (w 0xa5c2e4448185be 0x84416847b18a12 0xa3c09486a10fef 0x10642f785729007)) (q (w 0x6cc073811d015e 0x4e40ad8895015f 0x7dc38882410982 0x47c401441983ea) (w 0x9cc0bf86df0832 0x1542c5813904d6 0x109c2bb880b0b86 0x10fc14788848833)))) (q (q (q (w 0xf3423b8362884f 0x6d40f881f70136 0x130421341f180fa 0x1a32213c80b097e) (w 0x49443045ef842e 0x1fac25248038426 0x206c09f84770942 0x5fc0da87990e02)) (q (w 0x4e413582730b42 0xa3c21384c1097e 0xe8419284191016 0x106423e805505be) (w 0x9c442586f8836b 0x15e4240441988fa 0x9c437984190dd2 0x6d440580550272))) (q (q (w 0xb7c3cc88b28833 0x22a2213c6f300aa 0x22b4433868b00b2 0xb7c19286e70732) (w 0x47c14a82d08903 0xf04093848a8f33 0x1a2a425c43f0fd7 0xc543cc884b03e2)) (q (w 0x84c21386e90902 0x5fc0fb882d0df2 0x9cc3e488630b42 0x56c135881504e2) (w 0x15416f859d0272 0x6d620c81b51016 0x21720f8c5230bc9 0x6d62c584bf036a))))))) (q (q (q (q (q (q (w 0x1066252813f0491 0x109e25f858b10b9 0x1294015851302b1 0xf2c179834b0c26) (w 0x47c05744818aee 0xdfc25040af85a2 0x120405783248f33 0xa3c12082df06aa)) (q (w 0x84c13585ff0f1a 0x1282057c2730dbe 0x120628b883510e2 0x6a40fb81f5015e) (w 0x4e4135827302fe 0x9042ff878700aa 0x130425f858b0aee 0x2be21381b50ee2))) (q (q (w 0x1be20fac5050a81 0x2be057880b84e2 0x5641bc80770695 0x15dc17984a50c26) (w 0x212c23e83249097 0x4e42bb848106aa 0x60c3b5805505be 0x9ac0bf81a904e2)) (q (w 0x130425f80550272 0x17f40da81830bf2 0x1022240c427015e 0x16743fa44c187ca) (w 0x109c05785fd036a 0x11342e540af8902 0x11343d244278532 0x12c23fac0bf0903)))) (q (q (q (w 0xfe2425c4150a9a 0x146c2f24863889a 0x138c24c84c890cf 0x14ac0dd48718b16) (w 0x22561f6841a910b 0x14ca452c59b01e2 0x149c3ed48a78746 0x153425a48a98a4a)) (q (w 0x22be24c84c4915b 0x12c2458c163096d 0x119408548b38a8e 0xf2c24948b5823a) (w 0x16ac2f248b788b6 0x1b94379879a9173 0x22ee06584068f37 0x17c45ec3bf0671))) (q (q (w 0x23064568414917f 0x1e0a461c505094d 0x146c3a648c58bae 0x232602684c8918f) (w 0x22e2465c0cd0811 0x164426448cd8a36 0x23462cb84cc919f 0x234e2c383e51195)) (q (w 0xce230dc61b0009 0xc2420a48d580be 0x236618484b691af 0x104215bc2bd056d) (w 0xc741a442bd8606 0xb3610982cc91b7 0x15ca46ec51b0a81 0x116420348df8152))))) (q (q (q (q (w 0x238e05f886291c3 0x1c3a472c5ab0bcd 0xa543bc48e7852a 0x8fe09d823e91d3) (w 0x14ba2e0c5030b81 0xb7c194452f89fe 0x14c627f85308653 0xc92193c2df064d)) (q (w 0xb841f8432585be 0xc0616e830087e3 0x6020bfc13902fd 0x13fc29941818272) (w 0x145e27e85168a67 0x229a0acc13702b1 0x13d428648a789fe 0x5ae098816a8a1b))) (q (q (w 0x5b20b7c13102dd 0x4cc118416d8262 0xbbe16a82ee8463 0xc42176c2d505d9) (w 0x13e424b431185ae 0x51e0978146892f 0x21020a4c12f0291 0x160c40e48418afa)) (q (w 0x22062be8880903b 0x232a448c5831121 0x160c41d48cb8b0e 0x22a627b88a89077) (w 0x12254c12f0951 0x183400246178c2e 0x1630a80048c1b 0x69a30ac63f034d)))) (q (q (q (w 0x19140d3463f8c82 0x8c63258230834f 0xd4a320c66106a5 0x199c1a946458cc6) (w 0xd4e33483528c97 0x125a330c675092d 0x19c424b46638ce6 0x199e34285b4892f)) (q (w 0x19322dac67f0b69 0x1a0431a464d8d02 0x196e340865a8c6b 0x190230ac6810c29) (w 0x1a0424b46418d02 0x16d634085b4892f 0x18fa306c6830c19 0x1a0c322463f8d06))) (q (q (w 0x18be33e862e8c8b 0x195231cc67d0c71 0x19f411846558cfa 0x1633d80048463) (w 0x195a0d3c67b034d 0x19bc32e46578cde 0x19a6337866c8cbb 0x192a30bc66f0c2d)) (q (w 0x1944319464b8cde 0x18f6328863c8c67 0x62311c6510c45 0xd6c00c46518e52) (w 0xb86170801886b7 0x6216ec2dd0031 0xb7c00c42d385a6 0xb8e171801885bf)))))) (q (q (q (q (q (w 0x621abc3570031 0x1b2c00c435f86be 0x19be38a80188cdb 0x62338c7190031) (w 0x1cd400c46738e62 0x19ee38e80188ceb 0x6233ec6fd0031 0x1c8400c467f8e4a)) (q (w 0x1a0e37280188d03 0xd8a00cc6910031 0x1abc1b14017802e 0x3600683628d0b) (w 0x1a12009c01306c5 0x1aec32843638d76 0xb4e35682d28ca3 0x1982171c13d05c5))) (q (q (w 0x4d43314661826a 0x4d609a84968cc7 0x19ba24bc6a50cd9 0x1acc338466d8d62) (w 0x19c636086728cdf 0x19ea339c6c30ce9 0x1aac33e46758d6a 0x19f635c867e8cf7)) (q (w 0x1a0a33fc6b70d01 0x1a1c00c46818d52 0x1a0e26f88be8033 0x10bc2b688c30b99) (w 0x1a162c184050812 0x50c11582291065 0x1cb2343c249048a 0x1dfc0068013002e)))) (q (q (q (w 0x1abe2cc84c88d23 0x2fc1fd46b182ea 0x31406584968d97 0x1b9c18486ee8dcb) (w 0x1c5628d86ee8dfb 0xb7238cc217059d 0x1c7620287af07d2 0x1c8607480df0d01)) (q (w 0x179a392c1750989 0x159c2d484cd0a32 0x1cc61dd83388e53 0x20ca39ac7f10489) (w 0x133245fc15f02ca 0xedc1a948c38a66 0x13dc2a043b7875e 0x4bc0c648eb89ea))) (q (q (w 0x19dc28641318262 0x8bc12d46778c96 0x23be05a83fa91db 0x1a42478c16f0319) (w 0x16ec2ec48f388e6 0x23de21a848691eb 0xd1247cc1630969 0xe0c2ec48fb862e)) (q (w 0x1f1e22e87c691fb 0x19ca47fc16104b9 0x24063c3800d0026 0x14fa481c42f07f1) (w 0x13dc29f49058a0a 0x17243c0490789ea 0x101a484c4f509f6 0x3d43f3490b816a))))) (q (q (q (q (w 0x1f9e2d785ca81eb 0x179a3d4c5870f51 0xfda0f1c1e103c6 0x78a486c2d905aa) (w 0x21660f081df10b2 0x12d20e0c1c10b99 0x1762487c043008a 0x1792488c24d0ad6)) (q (w 0x17a2489c4fb09ee 0x244248ac2a70b66 0xc6426149118b02 0x246628285d4922f) (w 0x122448dc38f0bc9 0x7060e181c0923b 0x179a48fc0f704c5 0xdf422f49218b66))) (q (q (w 0x56c13149238812 0x249e00b82de924b 0x24a610182090c8d 0x5c00680130ce9) (w 0x193c159492b8ebe 0xc6c07c841a8c9f 0x20ac12d492d8b36 0xd761ae845e9057)) (q (w 0x2122497c447090d 0x5c4804849888e 0x11f43ab49018f0e 0x24ce23e87469263) (w 0x1f2a49ac47d0e65 0xc6c49347cb8bf2 0xbd41a549278626 0xa4c16842f5879a)))) (q (q (q (w 0x24e60348348926f 0xb7c09d885506c5 0xaac415493b85c6 0x130c0fc817e9057) (w 0x1cc17a417f8992 0xd24016834280e7 0x24f6063840885eb 0x24fe1bc83770bb9)) (q (w 0x24a47ec8fd0f95 0x21c04949418396 0x2516200824c9287 0x12224a3c39d0a65) (w 0x243438b43ab8756 0xaa40b382589293 0x25360b4825c9297 0x13124a7c3750d21))) (q (q (w 0x1784057c4c3015e 0xa3c2e449518b12 0x25561de848892a7 0x21324abc0d702d9) (w 0xe140424959824a 0x25404d81cf005e 0x256e2bc8408805f 0x10124aec5951111)) (q (w 0x1414251495f88b2 0x232602588c892c3 0xc9a4b1c06d05c1 0x17aa193c41b0742) (w 0xe4418849658a36 0x22b6456878e92cf 0x13124b4c49d0815 0x184a0dac4c3036a)))))))) (q (q (q (q (q (q (q (w 0x106a309c4e30932 0xbdc202496b87ca 0x138c24c81b492db 0x14842f2496f8b16) (w 0xe4e1c9839692e3 0x100a1cbc521060a 0xf94201497385ca 0x109e2d5842692eb)) (q (w 0xb424bbc433090d 0x15ca0e0c2930382 0x25ee2bb89798932 0x169a486c43f1219) (w 0x160c203497d89da 0x260605f87ec92ff 0xb5416b84db10f5 0x252622089489307))) (q (q (w 0x9124c2c2f70e25 0x26261138987851a 0x130a4c5c1570499 0x26362c88529062a) (w 0x263e16c82d70821 0xb2a4a4c3f31291 0xa541654991824a 0x263c38d4993824a)) (q (w 0xb4a4cbc46b132b 0x261a4ccc017001a 0x2676113899b817e 0xb5416b84e10669) (w 0x26862cb841a933f 0x1a124d1c1d702b1 0x14a426649a585ee 0x26a620a871a934f)))) (q (q (q (w 0x26ae16a82d90d95 0x1b8a3e1c5970f85 0x18bc0a349ad9356 0x26c62bf88e0935f) (w 0x324d9c2ff12bd 0xd2c1a38399127e 0x26d61d0841a927f 0x169a4dbc1291009)) (q (w 0x26ee27489b98b16 0x23824dec2ab0595 0xdf420448e18aea 0x248c20349bf880e) (w 0x270610882ce9247 0x21724e1c5ab0f99 0x26e242ec5890bfa 0x138c2d349b989c6))) (q (q (w 0x271e15585de938b 0x24d24e4c4570809 0xfac00949cb901e 0xd243f1841b0736) (w 0x1f8e02580510b1a 0x27162c585771389 0xd224e6c51302b1 0x16ac4e349cf928e)) (q (w 0x158c24d85a693a3 0x1036470840d12be 0x1a12470c2f7093d 0x90c122813f016a) (w 0x275605a824493a7 0x121a400c5831001 0xf9420389d7885e 0x1f1e2bf87c693b3))))) (q (q (q (q (w 0xa3437180cd13b1 0x15fc38b82ab0596 0x49438d89490e2e 0xb6447781028e37) (w 0x1c6c39748ef85aa 0x1c6e49a840f1386 0x1bea49ac06b04e9 0xb3a37dc9950e36)) (q (w 0x252610b871b8242 0x233a4ecc31d068d 0x233e18e849902ee 0x1c7a4edc0b51311) (w 0x1b2237dc6fb132e 0x3344b649dd933e 0x2666009899893bf 0x26624f0c12105a1))) (q (q (w 0x77428b49998e4e 0x278e1f4880083bb 0xcd24f2c4990949 0x26624f3c2d505ae) (w 0xb224f4c46108ce 0x15a42ea49eb8556 0x15fc1ba83790806 0x21b6149886c93db)) (q (w 0x27be11382ab04b5 0x27c610b83bf0a85 0x150a4bdc58b12f5 0x1f8c0bf49f38426) (w 0xfb43e147e390e2 0xc642c687e293eb 0x21da3f1c49909d2 0x20ba4fbc28f016a)))) (q (q (q (w 0xe6c1a249f9824a 0xd6a4fec06d13f7 0x260c39549ff80da 0x280e4c1871e9403) (w 0x25d2502c0cd0f89 0x27fc1a34a0785ee 0x1ab44938999114a 0x27fe23a86fb0e4e)) (q (w 0x604504c2a304c5 0x56409381a90e32 0xb4c11d826704d2 0xc64347871f0946) (w 0xf341e583790636 0x166c076834b068e 0x6420c0c9ff0df6 0xb3c151826302b6))) (q (q (w 0x1c7a4ffc211024e 0x13644ff8a0b88d6 0x8ec1f687c30e46 0x1b4364868f05a6) (w 0x60402c807f00fa 0x166c135872b01da 0xf2c4f441818df6 0x1c66093871887db)) (q (w 0x1cba4ffc0730d1e 0xa3c2b5855d127e 0x49c16882630502 0x27fc34782130546) (w 0x56c23a899900e6 0x1b8c36484d9096a 0x1c9c16b826704d2 0xc64391859b05b6)))))) (q (q (q (q (q (w 0xd1c1cc83ed0e3e 0x1bec07680770696 0x1bec135872b0302 0x1cac4f48a0280e7) (w 0x1cc38986fb04d6 0xfb62c184028303 0x117439782991395 0x160c3718403085e)) (q (w 0x280249fc3e511a6 0x1cc38986fb04d6 0x17c36587e09397 0x279c477812d0d1e) (w 0xb5416c89cb0e3e 0x60449f8717049e 0x9ac39580ed09b6 0x60603987130df6))) (q (q (w 0x60402c826913b9 0x9ac39580730e26 0x268c24f40738df6 0x6062ad856d094a) (w 0x26522adc28d0b99 0x3144f1407380e6 0x108c1d0899891df 0xf9449f84030836)) (q (w 0x24fe37d80ed0b36 0xb5c06980ed1351 0x2434505499585b2 0x15f42c1872f0e2e) (w 0x1bec13389ac921b 0x268c49f87169347 0xe84194490d921a 0x26a615f8262927f)))) (q (q (q (w 0x26b637d85950ae2 0xbc3478121105d 0x26b4204840301fe 0xd0419f893f009e) (w 0x99c37184b502b6 0x1c8c16b84cf0df6 0x49438f433f85b6 0xddc4cc882f08a2)) (q (w 0xd141cf89ad0806 0x98a1a0c06d00ae 0x40c2b8811f0fbe 0xb4c03b80cb0812) (w 0x1ccc2ca833f0682 0x12d4258815b0a36 0x139447787230426 0x1cc26782db05ae))) (q (q (w 0x99c37182690d92 0xcfe2c186fb121a 0x98c1a0c2a30591 0x12d4391859902fa) (w 0x92411281870316 0x32c169828d048a 0x4a408180b5018a 0x267c02c805f0d1e)) (q (w 0xb6c16b833f0e26 0x9a43648073099e 0x9ac39582670dc6 0x1b2c38b40738df6) (w 0x1b8c16a82d900e6 0x1bec4ca86fb04ce 0x62e135872a80e7 0x100a169c59b04c5))))) (q (q (q (q (w 0x1e8a16bc4590afe 0x261216cc4590bf6 0x265c38f80731306 0x1772039c6fb0316) (w 0x268c38b418b885e 0x7540ac407380e6 0xcfe2ca89a883ab 0x19ba1cfc79d04b9)) (q (w 0x1d44009800d002e 0x30c064866e896b 0xa9404f88328d1f 0x1b2e12c894b04ba) (w 0x211a3efc5910985 0xe40ac48338b32 0x243624c86b0908f 0x24fe1e283cb0025))) (q (q (w 0x6ea4aec2b712b9 0x17642ea81db04fa 0x26162c18a069307 0x89c11580270c1d) (w 0x183e1fa82450492 0x1c40a5821b0339 0x265e28984a6932b 0x51a486c4e71219)) (q (w 0x185c31780d711fe 0x1732317c6470c86 0x266614b8243038e 0x35c12e80470829) (w 0x268e1818416933f 0x203a4d4c0ed0835 0x84c09849ad885e 0x22be0bc88ae8263)))) (q (q (q (w 0x2002098c4dd0261 0x4c435149cb87ca 0x4c613886bd04da 0x245a351c2810bb9) (w 0xdbc19946bd8932 0x27761bf8300922f 0x13141d1c3a30649 0x279e2c1840a93c7)) (q (w 0x90a358c9e30d61 0x1a9c09789e9851a 0x40a097c1330262 0xe6c249413180fe) (w 0x1a9e2a484108267 0x22ba4ffc91d071a 0xc0c1a348af8b32 0x1efe24c87be9403))) (q (q (w 0x198a4fac0e113e9 0xb6c330466385b6 0x4d616d81348cc3 0x1f2a0eec38703b9) (w 0x15e43e242db8aea 0x1a3e066868e8f8b 0x6d23e5c5871409 0x160c44d41b58b16)) (q (w 0x27b61bb89ec9407 0x23f23dfc4e70f7d 0x33438e48fd8b6e 0x19de27a86768e3b) (w 0xd72394c55f0e51 0x83c49b435d86aa 0x8840d48222926f 0x131c2b084ca8443))))))) (q (q (q (q (q (q (w 0x131e2fc88fc8447 0x22521cbc3ad072d 0x15a44b440a5814a 0x132e2ec85571222) (w 0x18222b0c6610aa5 0x9ec12c4609825e 0xc24258427b84f2 0x16dc2ca8572912b)) (q (w 0x2446133870e91fb 0x38607580e10ce5 0x25a606a822f04b9 0x522502c1bf0291) (w 0x17b42b94a078c5a 0x13fc44245ed8be2 0x12122f8c591099a 0x7a42a1441d883a))) (q (q (w 0x15244b8488583be 0x96402180da9417 0x16c42f24a0d84b6 0x197e32f8310941f) (w 0x28462ac856d0815 0x284e2448369090d 0x1a1a454c12f1151 0x4bc45f4687825e)) (q (w 0x182e097860a917f 0x1832002c12f0009 0x4bc30d460d825e 0x184609786108c37) (w 0x191a30bc12f0c2d 0x4bc3244647825e 0x190e09786428c93 0x18fa30ac12f0c29)))) (q (q (q (w 0x4bc0d3463f825e 0x1f6e09787da834f 0x1b2a494c12f1251 0x4bc30746cb825e) (w 0x4be097862e8c1f 0x104a317c65505d9 0x18ec0b64a1581a6 0x9a43874a178c2e)) (q (w 0x1af627286bc9433 0x131250dc6170c8d 0x287624c817509ce 0x1a7a50fc5631135) (w 0x187a510c745077a 0x185c318461f8c16 0x18e40b54a23828e 0xeec2a14a258c86))) (q (q (w 0x16242c5877a944f 0x34009867e9453 0xd4a515c76b002e 0xa944944a2d8c36) (w 0x24ba517c2cb05a2 0xddc1a2492f824a 0x26fc45d80291463 0x4e443948bb85e2)) (q (w 0x2c4216810a90e7 0x9140118a229467 0xc142084a238486 0x1f4630687d0946b) (w 0x28de0d481b3053d 0x13220d3c1a70c9d 0x193e2cb81770646 0x28e622680bf1041))))) (q (q (q (q (w 0x101251dc2e71459 0x287251ec2f90196 0x13944704a1d8b32 0x1c962cc872491c3) (w 0x28fe1ed80b510c5 0x1d42520c5810bad 0x96251fc0cd147e 0x58c0c84a4382c6)) (q (w 0x290e1138a42948b 0x13f417b8583093d 0x14243ed4a478a02 0x292e22c87509493) (w 0x1d04523c4ef148d 0x29363ca85db0ea2 0x140c1f2859b0ae5 0x293e2c382330a02))) (q (q (w 0x17da528ca470ea1 0x186c32f4a538b22 0x1284423849e8cbf 0x140427e81af108f) (w 0x295e06a841294ab 0x211252cc2950591 0x1c92422c50109fa 0x962392c50109fe)) (q (w 0xa8c52c4a5b9106 0x297e14682c894bb 0x1e1a530c2690e15 0x16144224a6388fa) (w 0x29961558a62908b 0x1e3a533c28f0591 0x1f41a44a698f2e 0x29561388a548693)))) (q (q (q (w 0x22b23e9c60d0fa5 0x187c0314a6b8612 0xc3c06b88c08c3f 0x23060c1821c861f) (w 0x2312536c16304bd 0x13f42818281051e 0x29be05c87d0918b 0x11642bf829f0bb9)) (q (w 0x20b60b1882c94e3 0x90a539c2f70689 0x4942434a75827e 0x29561398a5494ef) (w 0x295253cc5ab0b91 0x216c3854a558aee 0x140427f8725098a 0x29ee3e5875090b7))) (q (q (w 0x100a53ec07b0d35 0x23141644a7f88be 0x1b6437988c58426 0x17dc151827304e2) (w 0x169427f85030f0e 0x167e52a859f0b46 0x2312540c2130591 0x1c2c36c86f30556)) (q (w 0x167c135827304e2 0x167e52a85a30b4a 0x5622d1c13f094d 0x211436c48c5806a) (w 0x2a0e114824294ab 0xe361c68a0b0821 0x282e32181610c21 0x1f6a542c5970d79)))))) (q (q (q (q (q (w 0xa042ab4a878886 0x29343ba4a89885e 0xa4c10782c8949b 0x13f42be84a68527) (w 0x11142454a8b8a02 0x2a3e31f8636951b 0x5b2548c2a30595 0xa9c3234a8f951e)) (q (w 0x1e945254a93855a 0xa0408781130bba 0x13f428182cf0592 0x2a5613686d89497) (w 0x1e0c2c08a4b0426 0x292e133870b0556 0x292c54bc46b0ebd 0x99c4e1870a9497))) (q (q (w 0x15f446f4a4b9496 0x56c0c880590206 0x84c280850304c6 0xa7c0c548df8476) (w 0x140c0d780b50f4a 0x22fa0c5c4fd0372 0x64c0c881430282 0x1d4245fc72709e6)) (q (w 0x16408180c50316 0x15542cc8775117e 0x84c379809d11be 0xd401b8a8a8317) (w 0xac0168a8a806f 0x62c32880370206 0x47201bc2690db2 0x5f4266804f0216)))) (q (q (q (w 0xd840dc84ff0b32 0x342085c00f0a02 0x6bc538876b1496 0x292c27e81b90a06) (w 0x1d020c5c7830ed6 0x194036869b077e 0x146c2a1818b0206 0x3c003810b0eea)) (q (w 0x84c15182a7006e 0x1b643b58a4b0f06 0x1b641098a5f04d2 0x1dac52586f304d2) (w 0x29f4081403781ca 0x21dc4f580b5042e 0x89c155825b01a6 0x292c379812b051a))) (q (q (w 0xdc38582750ed6 0x167c3b58a4b0256 0x84c14689ea806f 0x1dac01b8a968217) (w 0x148421d8352806f 0xab415386490bca 0x16ac39384f30592 0x62c29b85e48317)) (q (w 0x1724407837310da 0x1664131418b8b56 0x22fc0ad877506c3 0xb2415182a70322) (w 0x1bcc147818a8bcb 0xde3b58a4b006e 0xd4a0c5c1110595 0x11c43c346518722))))) (q (q (q (q (w 0x1daa01bc76b006e 0x29623b5c78708e2 0xa3c54048bf8426 0x292e13486d891bf) (w 0x167c3bf84dd14a9 0x1dfa52ac037099e 0xdc52cc59f09ba 0x167c268877e94e3)) (q (w 0x6fc1214a7d806e 0xa3406a89eb1446 0x1d441ed899f04b6 0x1c9c26d8741148e) (w 0x1dfc52a86f3044e 0x1c9438582ab0b3e 0x29c436c8a7d0eea 0x216a392c037099e))) (q (q (w 0x1dd4392875f0b2e 0x133c53886d914fa 0x1dac52a86f3006e 0x1e0c1408a40806f) (w 0x13f428189c313d6 0x1c94133870a8e4b 0x1e1c24182130c0a 0x9b436c859f006e)) (q (w 0x121c54482d08e4b 0xdc092803709fa 0x1ec42908a868ed7 0xa3c45c880f0866) (w 0xab43b587830b56 0x13cc109860514be 0x1c9437984830e4e 0xdc3c3859f122a)))) (q (q (q (w 0x49401b44338db2 0x1ec6108882e8ed7 0x219c42dc5470965 0x5141214a418a36) (w 0x18dc31f860d0516 0x10440f484af02da 0x35406b87970bd6 0x89c41588530556)) (q (w 0x298448a872709e6 0x1bcc3c384330306 0x27e401b44338e4a 0x1e1e36c82130e4b) (w 0x291e13482670de6 0xb4414089d70bb9 0xdc27e85030ed6 0x13f610986f30b02))) (q (q (w 0x187c1408127145d 0x4fc00f824d0c2e 0x29ac5228969031a 0x15542b28163061e) (w 0x140c52985f70eea 0x10cc39384f309fe 0x297401b8a470e16 0x28fc24186070426)) (q (w 0x140e01b859f0f06 0x56c12b89a30be1 0x14040dc86bb035e 0x1bcc27e8a94835f) (w 0x6e42818a948373 0x13f63c381b98de6 0xe7c281c0d70c21 0x6bc526439f92d2))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c27e843304ae 0x83c39241af948e 0xaa40d7839f0c86 0x8c39384f3054a) (w 0x1c2c11382450486 0x288a0d7c1b9148e 0x96c10780d701aa 0x1c9c0d7839f8592)) (q (w 0x1c2c11384fd0306 0x6e414681b9148e 0x6e64d78642835f 0x12ca187c169061d) (w 0xb2a219c1e503da 0x10741a944fd8ed6 0x178c1b986610aa6 0x12142a2851b0a42))) (q (q (w 0x20143a083bb144e 0x1c9c2798245016a 0x16c3a04373806e 0x6340a186bd0c22) (w 0x219c2f2815b0eea 0x8942a5822b04c6 0x13fc324864306e6 0x166c076872709e6)) (q (w 0x47c15181af0ebe 0x84c16881270d36 0x99c3798037122a 0x8944924373855a) (w 0x298a20ec243031a 0x84c20e814106e6 0x6bc3af859b01da 0x292c13386f30546)))) (q (q (q (w 0x299427e437389fa 0xdcc38581af0ebe 0x20c40c2824286e7 0x14313441d8592) (w 0xc0c4344005941a 0x58c3ba8597099a 0xdc28084ff02b6 0x2132279c1af0ebe)) (q (w 0x293c27ec7510ed6 0x33427e44ff806e 0x213401b44fd806e 0x49c402869a8a03) (w 0x29ea2aac037023e 0x15542438501085e 0x13f637984fd006e 0xdc2798189113d))) (q (q (w 0x13fc3858a650db2 0x1f4a0c4c1af0ebe 0xb140c8805b00ba 0x97c12c822f0a02) (w 0x1b641b987270312 0x1bcc27f870b14ca 0x29da0c4c1af0ebe 0x6243a887cb085e)) (q (w 0x6bc3af84fd0e82 0x1d7c07386f3006e 0x626379826d035e 0x6260c4828d06e5) (w 0x262a0d7c2e907f9 0x49c4e0425f8ae2 0x266c2a88856858b 0x62426e86d886e7))))) (q (q (q (q (w 0x1bca279c59f0efe 0x624267884506e6 0x62201bc4f3006e 0xdc52844f394b2) (w 0x1d0201bc4f30db2 0x1dfc0c4803709b6 0x24940c640378b3e 0xb441488a928313)) (q (w 0xb3c08782c889e7 0x13fe06b861a89fb 0x5ba280c41f0aa5 0x15560c7819303be) (w 0x5ba2cfc047031d 0x28140a48191033e 0xacc16345e38aaa 0x5240d0819f038a))) (q (q (w 0x18c42f1419f940a 0x68630686170c6e 0x58c5228a05031d 0xace30b865f0c62) (w 0x17960c78a050321 0x254a313c2170a89 0xb3a32fc4f509f6 0x13ce48a892909e6)) (q (w 0x1f6a34dc28d0491 0x107c32846bb861a 0x185c54985e90bd6 0x1af613387048ca3) (w 0x19c236cc2670dfd 0x12b42a946f380da 0xd4420f8a0f0622 0x178c0908062895b)))) (q (q (q (w 0x12b4427830d09e6 0x18d432d86330c46 0x28432986590cae 0xdb4039860905da) (w 0x178a385c411008a 0x1904332862d0c72 0x186c06a85e28c83 0xc241a986330c7a)) (q (w 0x1792392c305065e 0x178a393c55304aa 0x4d4330862d0c7a 0xcbc1848553026b) (w 0x1f343e8870b0142 0x1d06208804500e6 0x1cc30480d50e15 0x1c94208804506da))) (q (q (w 0xdb40398741083e 0xf6c3ca8411008a 0x5bc25686ba8e17 0x18fc31b86430462) (w 0x20b44b385ea82df 0x24a432e816f0556 0x63c0ef89150412 0xba401080270326)) (q (w 0xdb4039870b0002 0x1e541ed8411008a 0xc3421c884e82df 0x69447841df86da) (w 0x84409085b5033e 0x198c1a880630aa6 0xf6c0ef83110bc6 0x182406a86570142)))))) (q (q (q (q (q (w 0x18d43268073008a 0x188c31986530cb6 0x18e1b682ed0cb2 0x4d42a9841f0c81) (w 0x1c9a050c1a10142 0xd4c3308631083e 0x28406a861b0c2e 0x18c182832f0612)) (q (w 0x1141b6807307b6 0x28630c80d880c7 0x9c09ac2130325 0x10443ca80630042) (w 0x632031c16f07b6 0xc14516416f8292 0x1204031419f85d2 0x18e1ed83f907f6))) (q (q (w 0x18c0d0c21311d5 0x69630d865080c7 0x2f421c844b1459 0x1cc05e87d083bf) (w 0x8c0c94231813e 0x11411842ed803a 0x8c63ca83db0822 0xe440ef435180c6)) (q (w 0x27c03982ab0bd6 0x1e541ed8411008a 0xd4603183511226 0xbb4050c0a11251) (w 0x107e3e88045013e 0x12b627d84f90aa5 0x154c0ef830d0cc1 0xa941298667095a)))) (q (q (q (w 0x45408883db058e 0x185c30d844d0872 0xb1e022809f017a 0x1cc1a882310426) (w 0xf6c208879500c6 0x1143e843518482 0x13f22dac0730822 0x244c48a82ab1252)) (q (w 0x9404f86170b6a 0x114039835107ee 0x18c3ca83db0822 0xa2c12443518482) (w 0xb0c44145b58282 0x9c12382490326 0x30453742c38042 0xb0c0d245e380e6))) (q (q (w 0x6961fd85b506da 0x190c494828b13d5 0x107a161c6110c2e 0x245404f804500e6) (w 0x107c1278274883f 0xd442ce80630de2 0xd463ca83db0822 0x11420fc0730fa1)) (q (w 0x18ce115899a8c47 0x10440228073034a 0xf6c1fc89130f2a 0x214c0ae82c2834b) (w 0x10440228073122a 0x304489879507b6 0x6942f183510172 0xf6c208804506a2))))) (q (q (q (q (w 0x148c2f541a58f2a 0x11406087d08587 0x89c0a084a886a3 0x178e04380568953) (w 0x9e62d982790bd1 0x18d603981430fa1 0x2840c94641808a 0x91c11486230042)) (q (w 0x10441fd80450c82 0x286319879507b6 0x18ce484828f0f01 0x28603181a10141) (w 0x190a2cac59504c5 0x2a0a105c20b040a 0x27c1a846418512 0x107a1a8c41100e6))) (q (q (w 0x8c4050464d813e 0x67c33185008143 0x12b41fc83fb06da 0x8c618483db044e) (w 0xfe41fd836d0c11 0x3040a187d48a03 0xf6c11885008ca3 0x1cc05f86510c2e)) (q (w 0x77a118c0d701aa 0xcbc12a83f7095a 0x46212ac193031a 0xacc082861f0242) (w 0xfdc304834d069e 0x184431583db058e 0x41603980d701aa 0xcbc2f282570591)))) (q (q (q (w 0x7140d181df07ee 0x185c31882550292 0x18c182821300e6 0x35406b84110462) (w 0x4661ed80a10f2a 0x190c1b881c50209 0xa94304818d095a 0xfdc12b82530552)) (q (w 0x18441ed82c709fa 0x104403980d701aa 0x464109879507b6 0xf6c208823100c6) (w 0x2f40d280a10f2a 0x1e54208823100c6 0x67a031c3db0142 0x2402050c2e70616))) (q (q (w 0x1042cf41058b72 0x10c01f818e8233 0x75208cc119082a 0x67e25381498062) (w 0x10520d1c0590321 0x15f425241a581aa 0xc2c02d833483ab 0x8c6074867e83bf)) (q (w 0x94e4f58113059d 0xce212ac0d511d9 0x14440ac42b3803a 0xcbe1098544858f) (w 0x129c251849909e1 0x45608a818a869b 0x20ea0c5c0370375 0xdc41a41bb806e))))))) (q (q (q (q (q (q (w 0xade01b82b6869f 0x3214ec0370539 0xdc009400d806e 0x5e01b80168027) (w 0x260a1b8c037124d 0xdc4ae44ad806e 0x179601b87e28b3f 0x21ca30fc037127d)) (q (w 0x60c0314037806e 0x37e06f823080c7 0x1bb2118c0dd0ce1 0x34340462b8d7a) (w 0x195e22683f68ca3 0x19ea32dc2a90c8d 0x19c2330c00d002e 0x4c33e4663802e))) (q (q (w 0x1942333c00d002e 0x1be2328c0170026 0x5c24b46bb817e 0xb040c5470b801a) (w 0x152c53a84a28e4b 0x1052393c5cb0a0a 0x152c12147418082 0x1d7e27389e48ea3)) (q (w 0x198e00680130cc5 0x90c51181bf0591 0xa0c14586468ed7 0x1d463a885ca8eeb) (w 0x10523bfc0630fc1 0x17523c1c0d31402 0x9b43694787920a 0x53c3af47d180c6)))) (q (q (q (w 0x9a438247e38b0a 0x51a41dc6d3106b 0xad40c548458c5a 0x24343bd42b58576) (w 0x21a6134871090af 0x1b7a439c0630dbe 0xd1a441c06304da 0x9c280489f89de)) (q (w 0xd9c196860891db 0x12141fb809f004a 0x104402280730f4a 0x15a196c79507b6) (w 0x21ba0b8c1710116 0x11041964367824e 0x121623f8a2a865b 0x11c43e8486f88ee))) (q (q (w 0x11c437647d1865a 0x227a196c32d0fa2 0x28428047d180fe 0x23b412340a1804e) (w 0xf3c331450187f6 0x2fc196489f8792 0x23b6476824891e3 0x10e411580a10491)) (q (w 0x114039899b051a 0x2861ed83fb07f2 0x1982385c0130e15 0x9a437f46618026) (w 0x1e540508410920b 0x28619683db11e2 0xcb6181830910ad 0xb3a42bc0a11105))))) (q (q (q (q (w 0x1aea441c2a9040e 0x21ca35dc0a110ae 0x35428048738142 0x1ccc439822711e3) (w 0x1e541ed8411008a 0x1aec05088570df2 0x4fc0ea878c8e67 0x139c24c87d50fea)) (q (w 0xc24196877b0e22 0x1aec1fd82e50e66 0x1b7c42b86f90822 0x28603183db0142) (w 0x28ea0eac1e502d9 0xed415942e985d2 0x1974175831107f6 0x18dc31d86450c1a))) (q (q (w 0xe4425781e902da 0x3542f58a5b0b62 0x11403182ab0f9a 0x2843ca83db0822) (w 0x18c36487e10143 0xbae29185e68567 0x1a2a159c26d0565 0x2843bf43119292)) (q (w 0x2604050c2b30dc6 0xcb60e382428567 0x15020f1c1e30591 0xa3430743918a46) (w 0xf6c208804505aa 0xace15980a10f2a 0xf6c1fc83510f29 0xcca159c0a10566)))) (q (q (q (w 0x2674050435186d2 0x9b437840a18566 0xace05080630dae 0x154c11380630fc9) (w 0xacc27c83db09f6 0x278c26440638142 0xace45384c48143 0x1eca0eec1dd0075)) (q (w 0x53444043698bf2 0x374071872c89f7 0xf241e786908aa7 0x18ee23786908c1f) (w 0x19ea32ec51b1165 0xdfc28b46bb81ba 0x1282399c4a50942 0x2104180477f93ba))) (q (q (w 0x215e28d88948f67 0x2592439c5071491 0x221450b48b38556 0x15141c78540924b) (w 0x60c03187c8924f 0x16242fe85a69253 0x2526180834e927f 0x19424aec30d0821)) (q (w 0x78a4b3c45308b6 0x21d44a941e3855a 0x81c1c84875851e 0x8c607182309303) (w 0x2582111c5190445 0xbec251496185ca 0x1cd24c1c4ef02a2 0x151c44a498b804e)))))) (q (q (q (q (q (w 0x1aee07186ba9347 0x26be07180dd0ce5 0x1f6a40cc43f1031 0x98a21bc449086e) (w 0x5a450d42bb8576 0x88e18182228893 0xba44eec5b110cd 0x235c06b80d507f6)) (q (w 0x233a4f1c3db12ba 0x35c47848cf89de 0x86c10c818a91e3 0xa941548a1a8433) (w 0x279619284cc8437 0x22de3b688b70e85 0x280623784650d21 0x280232dc2a50cb5))) (q (q (w 0x22de3b6812b116e 0x25ba39ac8ed0e69 0x1cc28048ed914e 0x281613587068a03) (w 0x35c11383db0a01 0x27ba280c79501aa 0xe5412248f191e2 0x12a60a184a8872b)) (q (w 0x21c21cac3950f49 0x7e40fd81fd0856 0x222c3b841fb8a66 0x16dc1d285f69437) (w 0x240e48185d89477 0x7ea51fc78f0ddd 0xe8c0bf41fb874a 0x64c31c820a8747)))) (q (q (q (w 0xb54174420b8aaa 0xe56113839485d3 0x5622aac5b50d0d 0xb1c2524a4783a6) (w 0x1292163c57d093e 0x1322524c2fb02ae 0x1374366405180a2 0x106617284189497)) (q (w 0x137436f47ed8fda 0x293e26e86a4949b 0x1b12528c52b0989 0x137436a4a5589ba) (w 0xbec0a8875e94b3 0x29760b18a408ebf 0x297e08e84650f55 0x19b2445c88b0de9))) (q (q (w 0x298600b800d0026 0x16440c5803714a1 0x20fe179883e94a3 0x298e42381d30941) (w 0x1c32532c00702b1 0x56c1114a6f933a 0x1c9615c87248447 0x2222538c12505a1)) (q (w 0x163c4be45318a62 0x157c2c483950e22 0xe562ba84ed0b4e 0x1cec53bc4710e8d) (w 0x286a1cac8ab072a 0xe5450dc5ff0bf2 0x11dc3854395817e 0x29f61558a4294f7))))) (q (q (q (q (w 0xf6c39a80450821 0x159c42340459356 0xa0448147358baa 0x135446e490387b6) (w 0x240c02284129507 0x240a022c57507b6 0x11411582450aea 0x13b42ba85a70abe)) (q (w 0x240e13586fe808b 0x1a1a022c0450a02 0x89c4784501855a 0x11605f804491e3) (w 0x25ba48ec54b1239 0xdac33b41fb83f6 0x9ac4788704950f 0x17fc1ed89590e3e))) (q (q (w 0x146c4b7870691e3 0x2fc4784a898a32 0x25f2022c395008a 0x1be42c486e70aea) (w 0x22cc3704395808a 0x26ec478c26b0dde 0x1141ca86e70aea 0x1a2c09481fa872b)) (q (w 0xaac3ca871901a6 0x1be4376840f102a 0x17e437c85ff11e2 0x27ca022c045072a) (w 0xeec26f896f0a32 0xe561518a4283f7 0x26e238cc2290fb5 0x28ec29848f18aea)))) (q (q (q (w 0x1e3c4ce8a048a63 0x9f414f49b987b6 0x26e647889b884fb 0x27ca502c505065d) (w 0x9ac3824a8b950e 0x278e3b389e3152b 0xb1a15dc1790575 0x1ece00581370f66)) (q (w 0x1c54bc301058d 0x2a6e0e984a69533 0x289a54eca930591 0x2a7e1098a2789be) (w 0x1dd42da864b1539 0x13dc29185210c96 0x1e9421e8431153e 0x1062218c2131356))) (q (q (w 0x15d41fd849909c6 0x1da44f1828d07b6 0x286c2ff84310e3e 0x10c619889f28833) (w 0x10664dc80bf0831 0x17fc27bc9590da5 0x28fa20cc4191372 0x1be24d5c3db03f6)) (q (w 0x1b144d586ed08e2 0x23c24dcc0450832 0x26ac37688f18bfe 0x1e6a4d5c4190d8a) (w 0x4ac2ff849308b6 0x9ac45886e093c7 0x26ac38a86ef0dfa 0x106436284df1372)))))))) (q (q (q (q (q (q (q (w 0x22ba022c0450656 0x11444544198a56 0x22be238876c9117 0x222e022878b1116) (w 0x14ca458c1410485 0x130c264817908de 0xa3437a49ab8b32 0x1fec08149b9808a)) (q (w 0x5a3fdc07705f6 0xb1c39682f308ca 0x26ac18e83150ff6 0x139424c857d01ca) (w 0x1db42f08a6f0256 0x1d0c37a888b12b2 0x50c42747fb808a 0xdb421c895d0492))) (q (q (w 0x1df41ed83fb07f2 0x1fec3bb828d0e56 0x2fc02286f50db6 0xaea3fdc0450dea) (w 0x10b41f842bb8b32 0x116c31d40b18162 0x2c413f442d88a6 0x266a058c2391066)) (q (w 0x2c40c582bb044a 0x103c1f985dd0a22 0x40a058c4990afa 0x11941f880a90346) (w 0xfcc2b9826302b6 0x3942cc84990afa 0x144454d40a98256 0x8e41fd829f05ca)))) (q (q (q (w 0x103c21680b10152 0x12642be84df0d7e 0xb2407282a307b6 0x26e44ac876d0426) (w 0x11437a86db0ff6 0x2c602d81908153 0x1e9421c844b0c95 0xaec0c581bd1526)) (q (w 0x394054856b0b76 0x1afc395877d0592 0x222c4dc8213072e 0x2a602287fb0db6) (w 0xad412485110b45 0x1e3c3bb41a38afa 0x26e443b870d0152 0x1143fd86f507b6))) (q (q (w 0x11437a80bf0153 0x22c0fe89e4885b 0x15d4263408b811a 0x7f607286ba811b) (w 0x25f20d0c4dd0341 0x1614524444b8aee 0x16ee26888dc898f 0x291216ac2d50c11)) (q (w 0x11c4437460989b2 0x1aee27a88728c77 0x1e0a045c1f70115 0xa6451c41f781fa) (w 0x11613880448e57 0x20523c1c12510bd 0x17451647a58482 0x1f32427c3b50ff7))))) (q (q (q (q (w 0x11242fc2e90b62 0x15ac131487384e6 0x9a4054488b8abe 0x1c344c486f48153) (w 0x1db2054c8730152 0x257643988dd92b2 0x21cc05482670e19 0x6cc0f988b492fb)) (q (w 0x26c04a81cf043a 0x30c064872d010e 0x4ac03e89b707a2 0xf2c1e2800c83e7) (w 0x7cc38d869c916b 0x1b6c10980d303e7 0x131c2a981f28e37 0x84c3bb849909ca))) (q (q (w 0xaac38d8a6d0db6 0x2a4136895d0db6 0x2a6439878b12fa 0x1e5406b80d510bd) (w 0xe5c3be83db07f6 0x1e2c4be80a90e86 0x213c19a40a990e6 0x22da0f9c4df0666)) (q (w 0x2a4455876d0bf6 0x49441243fb90e6 0x2a443988af0aa7 0x4944de40a987f6) (w 0x1c6e02288dc87f7 0x1264271852912a1 0x213e109818c8f2b 0x13f238dc4710e35)))) (q (q (q (w 0x1e2c133870d0556 0x2a4109842d0e36 0x1bd2022c0450db6 0x1ee2054c0a9017e) (w 0x2552216c5750b12 0x21cc054471b824e 0x1140c187b68153 0x137436940458152)) (q (w 0x1ede26d8a4a8153 0x104452d82230bd5 0xcec1ba83008447 0x2fc14687ec8677) (w 0x29543dcc063099e 0x296424c857d04ce 0x1fb6022806309a2 0x2a242fc4dd0d8d))) (q (q (w 0x18c526895908e2 0xaac1114873808a 0x1fb442f88731157 0x133c1ed84d114b2) (w 0xb7a3f6c04500c6 0x22ac3704873863a 0x22de13487ec9157 0x62a46ec26d0fd9)) (q (w 0x23d62c0829d11ea 0x15662b385590bb1 0x25562b7823914a1 0x1bba4aec2b504c5) (w 0xfbc00b497d89a2 0x26344678681047a 0x1644528875f107e 0x136c37c86e70b6e)))))) (q (q (q (q (q (w 0x15f41ed86a91156 0x1fb424c84fb116e 0x1ee40228063099e 0x8f6022857d0932) (w 0x8f44be899d0f21 0x237402288b700c6 0x8f6268873c808b 0x1e6a1f7c5ff0f69)) (q (w 0xd44af479193da 0x139417b881d058e 0x117438547b98932 0x1a42f147ed88aa) (w 0x46608c820a80d3 0x2244105c0350809 0x27fc24448ab85fe 0x5f418e8068916f))) (q (q (w 0x114c22d84b480d3 0x1264272881c88a7 0x143c17e84a688b7 0x2a4413148dd8afe) (w 0x5d42cc86b0931b 0x12640a888908d63 0xa1414886469357 0xf842d884209373)) (q (w 0x19e03385e28843 0x279615b823904c5 0xb424ffc2290489 0x286e1458249037e) (w 0x105a111c7970445 0x28e606b825d008e 0x255e4f7895710a5 0xb7251fc57104c5)))) (q (q (q (w 0xbf41b18013002e 0x5040974a4585fe 0x292e1f38a449493 0x93c37d82271491) (w 0x7d60f681f49493 0x20fa526c45d0ca1 0x11545264a6d8ada 0x2a46177833494df)) (q (w 0x35c1098207142d 0x2a6e4f789eb10a6 0x18e6321863912ad 0x90c42c818502d9) (w 0x183431b828d09fa 0x214c155822700e6 0x255e1f18a56830b 0x1f6a4fcc21313f1))) (q (q (w 0xea41974445888a 0x295e2ea84930a0a 0x14062da85010591 0x18fa52fc08714bd) (w 0x189436b86df03e2 0x107c06c8143028a 0x93c3ce84110616 0x8a42a8854b0492)) (q (w 0xa3405a82450456 0x152c0f840d984d2 0x1b4c0a2c2450aaa 0x19fc146803d04d2) (w 0x7c603987690ee2 0x1a2254ec7b90cd9 0x84c10b86cd00d2 0x98c15182c900d3))))) (q (q (q (q (w 0x89454e80e902fa 0x2a761468599048a 0x32c0f880d904d2 0x291206cc0b5018a) (w 0x40c02684cd074a 0x10142cc80e902fa 0xb240728a0883e3 0x125c17082130272)) (q (w 0x1a22504c28d0ae2 0x20bc550c213042e 0x2822551c11f025a 0x166455181f105fe) (w 0xfa413483e7080a 0x15fc22c84070ada 0x50c02d8616954b 0x6f40c681911526))) (q (q (w 0x98c083818b02b6 0xfa411d80b30576 0x2ce1518599013a 0x194043842b0bc5) (w 0x8e4446410782fa 0x222c13185d90baa 0x155405b86168577 0x6440a0805b1526)) (q (w 0x10ae156828d031a 0x1eac51580890239 0x98c15d845508ba 0x19fc00d842b02b6) (w 0xa8c34b80b3020e 0x20bc164811f0242 0xa3413486d30426 0x1dc430284db01ca)))) (q (q (q (w 0x2a943b687690d6e 0x16642bf8073081e 0x1a427e40b381b2 0x2a740be82630546) (w 0xfa42b885991412 0xb4551810280d3 0x257c072826900d2 0xe9c02b40699362)) (q (w 0x2cc06c806880af 0x4844db869680d3 0x1b4c083c213105e 0x1a439d80e504d2) (w 0x2912034c0d90166 0x25e42dc87290642 0x16642bf82630546 0x15c26640b382fa))) (q (q (w 0x32c33f40578642 0x297c34540d9818a 0xb94059868304c2 0x1a8c16440b385ae) (w 0x194415182b50a2a 0x15b41f3826300ae 0x84c05985690ae2 0x15fc3f0810101fe)) (q (w 0x11643548599049e 0x314065868102fa 0x1b9c13487b88167 0x1a02059c6f90166) (w 0x257c4d883e905fe 0xb3c08f81f084c3 0x98c3f082a30426 0x15b41f3826102fa))))))) (q (q (q (q (q (q (w 0x93c05989b10ae2 0x1a437684590b32 0x32c4d940b381ca 0x9864c4867a83e3) (w 0xaee23784651489 0x104418181711185 0x158c1ec856d00ae 0x11642bf82bb0806)) (q (w 0x32c080826102ee 0x5c613a80b5018a 0x40c098819b0141 0x103c17081390256) (w 0x29120cdc56d0ac6 0x66c0bb806b00ae 0x15b42b1895f05fe 0x5c44d883e707d2))) (q (q (w 0x1f7202bc0b304ea 0x1be418880670606 0x32c340827502ee 0x1be437082ab018a) (w 0x1a02033c0b300ae 0x4ac081802d126a 0x19c4d8895f07d2 0x98202bc0b300ae)) (q (w 0x2d406280cb01c6 0x5c61ec8a1480cf 0x4a033c0671362 0x19a0cdc375073a) (w 0x1a02033c0570166 0x19c06e80e303e2 0x2ec54d405780ae 0x354146806790ee)))) (q (q (q (w 0x35403341f193de 0x12ac0f8406793de 0x12a20f8c77100e6 0x23fa188c7d512ae) (w 0x89c188842b81ae 0x7c4382427984f2 0x15e05980570dda 0xd8c17082dd05ad)) (q (w 0x90c01181848167 0x185a0f8c22710ee 0x1c12188c0b70176 0x84c146826b13d6) (w 0x1dc413986d30953 0x15c47886ed0d47 0x64401f874080af 0x8942a8826302b6))) (q (q (w 0x98a394c2450aaa 0x644337815b0476 0x40c02c806f00ca 0x4843498729016a) (w 0xa8c15684dd05a2 0x9a436782130592 0x16643a78073051a 0x1d5c3a986e901ca)) (q (w 0x7c23a0c04500ae 0x9544f780d7051a 0x11425587570556 0x61617681848fbb) (w 0x1ba43a087dd0e01 0x1d2c095804500ae 0x1d2c478804500ae 0x6123a0c04500ae))))) (q (q (q (q (w 0x9e4429895702c2 0x84c26e891300e6 0x11541f38402830b 0xf6448542798afe) (w 0x1f763ce8413048a 0x129a3f0c54d0821 0xf9c2b9488d928a 0x4ec09e83631187)) (q (w 0xae415f823e91ff 0x16dc16084ac8573 0x24d62b48402895b 0x251625388c50815) (w 0x26ce22a845d1455 0x14b40bd83210999 0x8f626d823c82f7 0x103622c857f0819))) (q (q (w 0x1cf2504c36305c1 0x12d250ac4df09aa 0x1e5a54dc5d50a1e 0x29ac2ed878f04ae) (w 0x28be4dc8a2e953b 0xb3a1d9c3b31519 0x28be51782a90406 0x101c08183e912c5)) (q (w 0x7f41314a8d947a 0xf6415e8344954b 0x150215ec7c700fa 0x23dc3254aa783da) (w 0x872279ca1309e6 0x1f41a241cd839a 0x24662d489189553 0x219c555c5490f1d)))) (q (q (q (w 0x24d649a85d8955b 0xbdc2bf8487085e 0x24d2557c8250d9a 0xc5c38549358afe) (w 0xaf413c8497068a 0xbdc4778a3d00fa 0x1224366842f0752 0xb445508825090e)) (q (w 0xaf60928281100e 0x1764550c47f0fd9 0x2ac62bf86df0b6e 0x2ace2db89d70bb1) (w 0x275c265c57f0995 0x1144fc86f90fb2 0x69a559c57f1566 0x4945594ab583da))) (q (q (w 0x2aba558c2bd1562 0xebc2794aaf824a 0x494489898f0912 0xaf615e8ab1155e) (w 0x2922279c0cd0815 0x143c31d4aaf8552 0x1e8e15e87710f46 0x1e8c558c47f1365)) (q (w 0x16ea3d1c2bd0ee2 0x251248cc8671232 0x159c2b484f105ee 0x16ec28285d50e6a) (w 0x1cd62ce857f0956 0x2dc05d81650c35 0x19dc0a085b5031a 0x283c2a1836b06a6)))))) (q (q (q (q (q (w 0x1d9a0a0c51b0b76 0x27ac382891900d2 0x17842ce857f0dda 0xa043d186d30426) (w 0x27ac35e4069857a 0x1e8c140806902cb 0x1a615e86d30426 0x504559c0570ecd)) (q (w 0x1da438f85c30dda 0x1b4c10985e10152 0x1e8c03489b30716 0x1e8c1098165057a) (w 0x1a615e86d30502 0x1dc42db8ab10bb1 0x59615e80690afe 0x5942f082bd00ad))) (q (q (w 0x5ec2dd87668f47 0x33c47a8a2b0cfe 0x143c2af85b9018e 0x156426585050a22) (w 0x1adc2bf85570bb2 0x14142dd8ab2819f 0x1b4c10981650bc2 0x1d9a265c2bd0482)) (q (w 0x26cc1c587a30282 0x170c12084cb0aae 0x1a405487690e3e 0xaf4369821302ca) (w 0xbdc18a8aa88283 0x10843ed83b50e76 0xa14090810d0d2e 0x1c7c16482cf0522)))) (q (q (q (w 0x1d9c1d4838b0ed2 0x84c4c0832f0b76 0x132e35e85050556 0x1c1415a80df0311) (w 0x4fc0a981570f9a 0x159c2b585a9111a 0x26cc26585d70abe 0x50437680cf085e)) (q (w 0x1a405486b70afe 0xaf4369821302ca 0xb2c107865a80d3 0x7d42ee40a985a2) (w 0x101c0b88a8c819f 0x44c088824881bf 0x263c4ab84fe8283 0x5943ce8a3882cb))) (q (q (w 0x5964ab898f0c36 0x5c6148820905a1 0xbdc4ef8a3d058d 0x126424f85d10313) (w 0x826272834a83eb 0x1edc52c82f703e9 0xd320fac4cf0afe 0x64c1728505027e)) (q (w 0x85402f88d50a8a 0x25cc19a405f8656 0x8563c7830907b2 0x2a9a0fac4d103e9) (w 0xa4414286490cee 0x201c1db83af059e 0x170c50984890426 0x2094366873f11ee))))) (q (q (q (q (w 0xf0400c42bd80e6 0xc0c1a2807d00da 0x28f444d83d90822 0x121c244842f0752) (w 0x1a1a1a6c8ef05ee 0x132e4178a1b0406 0x4942bf834d0579 0xd3636c86e6857b)) (q (w 0xaf424181f500d1 0x44c088887683eb 0x121c21a83b6857b 0x7a431c43b78912) (w 0x214c155828b0bd6 0x7c6489891503e2 0x1b9a27fc26d0df1 0x9b4354455984da))) (q (q (w 0x37e2bf855901be 0x192c05488831371 0x37c06686f10abf 0x1a2a06fc073075e) (w 0x37c09483c104da 0x284c24481f511ee 0x21da06fc487085e 0xd2a2ebc28d0176)) (q (w 0x18e617b807f09de 0x37c1db85d702c9 0x12241d486390e7e 0x4942a9807303ea) (w 0xea431c890481bf 0x7d42a9848901be 0x35428140df824a 0x7d64dc80a882cb)))) (q (q (q (w 0xcdc199802105dd 0x140e152863e876f 0x188430683e30349 0xccc19b802100c2) (w 0x860398309061e 0x20720d2c7190489 0x21cc1a3463f89de 0x26ac03f88ef05ee)) (q (w 0x1b6626d86fe8d7b 0x1af622d81370d79 0x1f1a38cc4db0dcd 0xe64194801314da) (w 0x1fc31c8279068e 0x8f43cec2f70afe 0x3417047a3899e 0x1dec26b87468f8f))) (q (q (w 0x243c31a82428f9b 0x176c2a8854d07c6 0x17452446358f1e 0x25a40c682a9054a) (w 0x21ce0b18a430c12 0x84c439828d0c69 0x1bb406f87690ece 0x1edc06f86d30e76)) (q (w 0x21ce2a6878e8c6b 0x220e18481631159 0x18d412080df0c56 0x37c3b386d30e76) (w 0x118c385462b8f6e 0x18d616c850f08da 0x18d4446caad0dbd 0x295c140880c8c6b)))))))))) (q (q (q (q (w 0x22b610985b70f9e 0x124c52b89ed0209 0x2a8c22c857f0266 0x6f454341058df2) (w 0x1cd42dd89f3141e 0x22b4082851b072e 0x11642bf85c30426 0x1d1a082c0730c6a)) (q (w 0x1b3410988ad1232 0x11643db857f020a 0x4ac09941058c56 0x1ebc4af83e7148a) (w 0x18ac0828459019a 0x150c1b58644820b 0x5ac10786370b76 0xa9c15682ab144a))) (q (q (w 0x283c2a380430bbe 0x146c44a884b096e 0x1b2436b86df072e 0x21cc44a45438612) (w 0x127c2b682d68bbf 0xcbc199850505ca 0x243c3fd432f8afe 0x8542a683e107c6)) (q (w 0xcbc1da878f0bb6 0x11642bf85df0a3a 0x85603981a10612 0x150a28ec0cb0301) (w 0x8562fd87b7042a 0xf0c168808f0325 0x19dc33581c9038e 0x27cc1b5838d0c8a)))) (q (q (w 0x146c1098a0f0b76 0x1b34389873f0e8e 0x170c08285fb042a 0x167427887b701be) (w 0x614033408f8c56 0x1404176864c80cf 0xc2c033828d0fba 0x1dcc22c8213065e)) (q (w 0x1cf4238877b0afe 0xc40ac40678e46 0x143c1c480830946 0x11bc2328667148a) (w 0x19c1d483bf0d32 0x11642ce84f10dde 0x23c3db86d50e7a 0x678c56)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,212945636320753039272520499204),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(16,257522661221307970811783872528),(23,66800826099900788803485832),(27,1040433780048076967),(34,16979255381),(40,74357498236005667501695111),(43,76776124638478873618284631),(47,614092010159119535842642960401),(49,66527433515093),(51,626467180972244054569567330391),(52,77380587516760990008942679),(57,67),(69,74357461319992925010387087),(70,1148557009912176828),(76,62871669684270893737582734),(80,609136625549358436973267959942),(82,1108003719121903763),(84,1819512527600934944),(87,75264709141079201391853694),(88,3837251556495415623687),(89,5132006768635867448208732695085188),(103,5132068673496107718014824775811119),(108,1008923424519667808),(111,1139527811834060887),(112,1144032512986611838),(122,1108003719927636103),(131,67707262165158179432210473),(133,69822679785513),(138,6241632277),(140,17614380567314980266020994883139174408),(151,144294180267714720978730915843553859092484),(152,905316444572663956),(153,1153045214430617760),(154,57177356402696),(160,51130847756321),(162,314468808947946840344620072966),(163,1315075283132653572),(164,98967322140813),(172,810742502202318980),(178,14647106643980540108804),(181,10846928735012546469894),(182,10847144907794660253702),(183,722988416932649641539545645060),(184,3020234784),(189,9076838540037728886919),(191,609136625549358428175966994566),(192,8560239617486827618436),(196,76473118397809972892737704),(197,102266259734690),(205,1076480171736342663),(207,73753182877616450571665549),(208,8121049129),(209,5132009237866042250743691866447892),(210,17614096554156082120646062487361650708),(211,38085074311363111413989420),(215,414377899861377029),(218,9187550532977523703905),(220,32038674249289998237212676),(221,9298203972522273767557),(224,68725651120160),(230,103915728519336),(234,10847144917140509089798),(238,76171071275208273185276037),(239,3837314620635906121735),(241,69827176136751),(243,30239925592079),(245,990909029768831124),(248,314467600796867958813042556934),(249,17614096554155175573891340048665821190),(250,1819512527265316896),(251,8560194581488607092818),(253,1121523307318419497),(254,10134519862),(260,1040445876622360712),(261,990909029164556421),(268,837766848812695697),(269,262463237929061735117369688068),(272,11879645328),(273,8560329651539981877303),(280,138548599619708),(286,126457259958377),(287,837769598330101906),(297,572008284127944752),(298,47832917008403),(303,9002961470857877291141),(304,6715272442052010745876),(316,139102919499972),(317,33539064520742),(318,105016045502636),(329,8389115949),(334,1139514621721690274),(345,628947897455209185316324098214),(346,105015642783906),(347,1148522920622260386),(348,1148522920420991122),(349,15101239493),(350,51130982113313),(353,8523333679),(354,53330475032593),(355,76473118397796776538341508),(358,34088887328800),(361,7932955736241568268438),(362,2804229396311381688324),(363,1139534415078768836),(364,1148557009039925461),(365,1148557009912430780),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(372,262470492295739760873408970758),(373,69827176153135),(374,468400752277233669),(375,1459212463857246212),(378,1044949476249747589),(384,954875284611965060),(391,468430991934283783),(392,1823994136525709318),(402,963883583378350214),(403,74357424376962982666748038),(404,1035945575865442438),(406,490925348289396781),(413,954878033323925636),(415,1148518522240155798),(416,12818284592),(420,1044949476249747601),(422,109955995058228),(423,9298258019017209512132),(424,3837341644433029382212),(425,15053020595190753755202),(427,923326993851793540),(429,932334193106534532),(430,138553499295951),(431,986377388634980484),(432,8523251546600273920150),(433,119860593524899),(435,794641),(436,9408979025203170083004),(440,65894390187793823386845316),(441,6510256181),(456,572016533283668015),(457,4685968438515362029638),(458,860244157368016937),(459,69824827482185),(463,215421516399346320571583840296),(465,40878608940755437874414784485063458950),(469,53331616145440),(473,53331481927712),(475,97926828689898649003040838),(502,120960574963908),(503,9335174032859749687509),(504,981902380739747986),(509,69825498415159),(514,120960574849172),(518,9445872513349314060436),(524,1148545463831945391),(526,2287666511357753573417),(527,243207025469734916),(528,572007736318550042),(531,69827377668149),(533,391843407506776071),(534,140204713124072),(536,4058752110714287366153),(537,468430992672546863),(539,2535563671855448907461402672087084),(546,2150175606465544500002193808932908),(548,17614360195764928077432756408097587204),(549,140754200477897),(553,9335065932723455115348),(557,127007888842916),(576,68725315903508),(578,1148541064913191008),(587,756685010740740136),(593,129757942939812),(596,9187487424849318944809),(598,77380661434358719961358498),(602,981901280825409620),(608,1098996520874180756),(611,1044959371854258309),(613,262463237818372261827529834502),(633,9003002017000365523125),(635,123156577296424),(637,1139538264241578153),(638,4161142805),(639,139649319157812),(641,14499618258134516482092),(646,1639378441399271468),(651,138554371571884),(654,70125556800991177997615253),(663,139654017630414),(664,77380661434359820144066734),(665,139654017433774),(681,794697),(682,262463237818372264576912883718),(683,1153060608667254972),(684,109962504765492),(685,68726725247029),(687,32039854985043497655394336),(688,1837535725022232626),(701,136905640345652),(714,9408695262138332397718),(719,77380661434355418943291554),(721,1099008066618687525),(730,29140078370836),(733,572023680378134576),(736,1144052860663316666),(747,3691421701),(753,7305658333200229924999),(754,9187518998432269648040),(758,77682892848727232232439986),(759,100065222246449),(760,631419243840446821342454792354),(772,4464575966839121977352),(773,1751936540138848260),(774,1769950938648330244),(775,9150598490336890331256),(776,1787965337157812228),(777,136905037242564),(778,1751958533056086060),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(782,7748447747163028619411),(783,1013429776953188487),(785,319785261900906500),(787,59380607877137),(788,1144013821154672724),(789,626467181378130981981449560151),(791,1787970838340345860),(793,16912310325),(796,117111948648617),(797,17114431584),(798,3350823),(799,1017930627264356516),(800,68723436593188),(801,1783483730447679532),(802,14499618272979467206722),(803,1819512527466643500),(804,1842030525603495980),(805,14942340130748496445506),(806,243207025671061508),(807,8560329705974398263431),(808,981897982156111924),(810,3252549),(811,68725181661252),(813,1819512527802261548),(814,572024779621326918),(815,8389484597),(816,981897982156128310),(817,1135026966690889852),(818,14610298737421724516418),(820,3318097),(822,900800198816596040),(823,954843394345042004),(824,1134987379439861884),(825,1143994578694602878),(826,963850593599782998),(827,37480722203628425615786028),(829,819735405523927094),(830,1035908187637710950),(831,1008886589873487968),(832,810728206269186100),(833,40136738152465),(834,7859195771097120219196),(835,2150098844208105591415721020260358),(839,99515802632276),(840,1117012568181407864),(845,3557064724),(849,1144051209582936117),(851,8255103046),(855,8560329705973257527462),(856,574474002033391393988452622470),(861,37782953658532082238308398),(862,1044962121438797993),(869,17614360195764021198591594200123359236),(876,900819989153259574),(882,959359089606967336),(889,9298064316948259307644),(893,1491011),(894,8486403092793753395252),(901,981897982156013608),(906,1035926878865449012),(908,900818889641631796),(909,6510157841),(910,8117526758669507674244),(912,824257697989820468),(914,140200551743650),(915,70124929224335269256724533),(916,184096411597767561525829291506697446691695862017761300),(917,8389304373),(918,1116972980930379896),(920,468427692459982856),(921,9298258019017209249956),(928,9372085527155850346583),(936,563000534983155748),(943,1099005316161675397),(949,163426825749722230154764369926),(954,1819512527668027438),(959,604184865207686417045010022532),(961,6510313545),(963,633901773896676362161167859792),(967,56630687973449),(968,77380587521264592388259892),(969,8523849790),(970,140204444541135),(971,8523505726),(972,9003056067342384013476),(973,123708749807668),(974,76473118415821072867336361),(975,34088551882774),(976,1148557009912430812),(977,76473044556786631281942633),(978,16711589942),(979,116558367064148),(980,959382182841196677),(981,119859049816219),(982,71334740735372763992096820),(983,120960574963893),(984,29139809861649),(985,626467785914823261992053440675),(986,1153058410315186389),(987,109962438058089),(988,76473081499814376750088360),(989,9408663724294946341006),(990,9003074081740625051817),(991,1040449724912951465),(992,74357498236005668642955430),(993,1040449725517078678),(994,1121517267924459668),(995,65894242622850079749456006),(996,8053489704),(997,120960709206197),(998,9371981927318366920809),(999,9408979022453115945148),(1000,110514207752361),(1001,3173137230899041058820),(1002,30240126828564),(1003,136905774579798),(1004,1143996227424780340),(1005,262470492037476332793191841836),(1007,9408911461862038323398),(1008,6644490310),(1009,127006747828393),(1010,7181090856),(1011,68725651243067),(1012,1108003719122149526),(1013,6510313489),(1014,9335047913926496157736),(1015,8523571262),(1016,46733808001044),(1017,1148557008301629628),(1018,68725315903541),(1019,32988100558865),(1020,10134519894),(1022,68727664771125),(1023,69827377766453),(1024,117112082866324),(1025,68725986730025),(1026,905311496099233937),(1027,4026867744),(1028,69822679687200),(1029,139654687866932),(1030,10805018672),(1031,69827377725500),(1032,9003056067342652514500),(1033,73753035303679256004509896),(1034,16710549556),(1035,69822679760934),(1036,572025878663045173),(1037,32989040255012),(1038,1044959372659728548),(1039,68723033915428),(1040,563000534983155732),(1041,45633759518740),(1042,6510157856),(1043,743151116342337574),(1044,1099008067021586469),(1045,8523276310),(1046,69825901027369),(1047,3557163040),(1048,34088551882790),(1049,75566866777478066511241399),(1050,123156644495414),(1051,515044718053547153251739172996),(1052,68725986951200),(1053,123151745204264),(1054,108308070047826),(1055,9335151507164628623561),(1056,1139538264241840292),(1057,76473634987712128721838227),(1058,1747420847360221188),(1059,73753182904654541010337960),(1060,8389607521),(1061,4058752127208035762198),(1062,6510256160),(1063,57177356419108),(1064,69827377856604),(1065,69822679785510),(1066,76473634987712128990462130),(1067,4685941425714898853961),(1068,69822679752751),(1069,554003234286264358),(1070,140204444549345),(1071,819747499279196214),(1072,68723033899040),(1073,68725181661204),(1074,1148555905367113890),(1075,8523825255),(1076,139649319157814),(1077,30240126844950),(1078,8389607469),(1079,140202766598240),(1080,136904701427878),(1082,68726724927508),(1083,32989040254996),(1084,68723168157716),(1085,468427692459999300),(1086,68725651431484),(1087,563000536661000252),(1088,1139538264241578148),(1089,3837386685926861103145),(1090,57179973738535),(1091,47834460635158),(1092,9445881522749001547966),(1093,1130507972356915350),(1094,9371702650812538363944),(1095,1098995421160382485),(1096,1044959372659425413),(1097,47833453846550),(1098,4058752127208774099017),(1099,83016819294246),(1100,120960574455941),(1101,1098999269653364937),(1102,75566940623001156706558099),(1103,9298172442926566744188),(1104,69825498374192),(1105,69825498374185),(1106,118210789040275),(1107,139654017376430),(1108,314470321470415540720478142508),(1109,1044959373129588869),(1111,140204376522848),(1112,270245118056177705),(1113,8523669559),(1114,1013429776953188485),(1115,572010484829118496),(1116,8523849838),(1117,73752334255336415106220165),(1118,468414497984487432),(1119,8389115945),(1120,97318457409577),(1121,75566940623001157109457074),(1122,810742502202318997),(1123,1035944471051493460),(1124,9076843046387410083975),(1125,117112082825397),(1126,8523849831),(1127,1148544912062750855),(1128,8781690634858913120422),(1129,118211795779765),(1131,463918595878494230),(1132,4058752127208035786790),(1133,8560329696077853819015),(1134,1139534964834541732),(1135,68723637919785),(1136,9003074084491081982153),(1137,68725181661237),(1138,69827377872958),(1139,138550679412790),(1140,138553900974141),(1141,7181500464),(1142,9372067512758616572001),(1143,14295834771),(1144,139104932913377),(1145,9408956488510785290360),(1147,6510305312),(1148,3837386691973973729321),(1149,7674777890300112208007),(1150,77078356151936474907336882),(1151,75566940622994009411387555),(1152,1144034165945630846),(1153,136902620020790),(1154,109962504765494),(1155,7181500496),(1156,16912310332),(1157,1098999269653364757),(1158,127006882062505),(1160,138550612820022),(1161,1040491),(1162,1040443),(1163,4021858626415561875526),(1165,69827176308815),(1166,572010484292018208),(1167,9076766462650871070886),(1168,69826370846779),(1169,76171329655755785862004884),(1170,2109623162728739484342333489594372),(1171,59380607868976),(1172,761165517469425716),(1173,981902380337037398),(1174,968389382095954055),(1175,1024097),(1176,118211728097364),(1177,118210922790984),(1178,9445872497405590012092),(1179,8388976672),(1180,8560226109437932347527),(1181,42041825443638678169279933591151755396),(1182,9002970490152766840979),(1183,1148554810553598177),(1184,52292129844532700460974216),(1185,6493974569610130817159),(1186,40546241079721792454115694835104317608),(1187,139654017458350),(1188,623995532835135331207757758596),(1189,56628540227631),(1190,463901001544548359),(1191,9150566960191495512184),(1192,9408961004756541432034),(1193,68727664902197),(1194,631419546256301607894142754978),(1195,5838921747),(1196,794709),(1197,1121513419298078868),(1198,74355690216365974753656982),(1199,1139534415078654100),(1200,127554355568709),(1201,7785431311700773118084),(1202,8523669566),(1203,9335065932723052249140),(1205,1108003720128938134),(1206,120960574890132),(1207,136905171460193),(1208,8523825231),(1210,1098999269787607236),(1211,68725987041312),(1212,9224480056519031406770),(1213,1126036811544150194),(1214,1035926878462746676),(1215,120960574963860),(1217,129755862343813),(1218,120960709206217),(1219,3557179412),(1220,3691421716),(1221,3136216737647807332357),(1222,74355690216362675144196128),(1224,6510067772),(1225,8389402686),(1226,8560068465856640852101),(1227,9003029034199143522468),(1228,563000534513369133),(1229,5704687666),(1230,5704704053),(1231,391858251249369095),(1232,1040449725517054102),(1233,4538394495273078022217),(1234,7859218289095257071676),(1235,77078097838972647616594086),(1236,1108003719927611575),(1237,1044962121438535813),(1238,121504558719036),(1239,139648111247486),(1240,1139534415078768788),(1241,9335061429123894853728),(1242,1108003719927685270),(1243,110510986133649),(1244,222108462850094),(1245,1153058410180960457),(1246,69823015346208),(1247,1098995421161300116),(1248,34087612186641),(1249,8523849783),(1250,17181909223),(1251,69827176489015),(1252,1013427027905642644),(1253,118211795820692),(1254,8744680027829260558468),(1255,76775608134141813517041800),(1256,69827377815607),(1257,7859195749650737307698),(1258,81917643235378),(1259,14831853600),(1260,8560329692229227577479),(1261,9999671349),(1262,8523669595),(1263,120960574890165),(1264,4026925073),(1265,9335174021313266614324),(1266,631423775873356776761120276630),(1267,990909030104334484),(1268,3557179428),(1269,69823015346224),(1270,1153060607123661005),(1271,69822679785494),(1272,60480119447569),(1273,60480119504937),(1274,127008023060627),(1275,81922005327925),(1276,6509994025),(1277,932355637073445000),(1278,932355637073444999),(1279,32989308690452),(1280,136354543009912),(1281,120960574963913),(1282,130299107868713),(1283,1747425245675167748),(1284,65894242622850078675615876),(1285,17613609726801645310645872814238875652),(1286,10256777048639016419346),(1287,8523726939),(1288,1022438075987951764),(1289,6510190624),(1290,126457259827241),(1291,252559716987521837668862312452),(1292,138549807513654),(1293,29140078297108),(1294,130857387352233),(1295,1112523263144796361),(1296,9298059812248247607377),(1297,163426221028544491710826299398),(1298,262460819745340580137078677510),(1299,495449290224042025),(1300,136905774579814),(1301,1008926177124515936),(1302,262470492037476332790507159556),(1303,1819512527265275936),(1304,8154384229017440518280),(1305,14161494171),(1306,47834259382345),(1307,12685050031),(1309,9445881522749001294014),(1310,120960574890117),(1311,9076748448252361490582),(1312,69825968529446),(1313,463904850171043881),(1314,119861063303365),(1315,851279296895164548),(1316,17614035657403322253988199937570127876),(1317,117112150016197),(1318,76472712533407705503006772),(1319,92369916469353),(1320,631419546256495266526410383522),(1321,9445881521099197178046),(1322,810740300024455220),(1323,5192923331761572781402762142089257),(1324,1035920281392980070),(1325,69823149563942),(1326,572014334193360937),(1327,557130448407167381872397394055),(1328,981897982156275784),(1329,73753182904654541614383272),(1330,810742502202318983),(1331,68723637919792),(1332,572013783363952702),(1333,468430991934431270),(1335,9335047913926496256052),(1336,6510051376),(1337,959381083329708168),(1338,90713736257586),(1339,123708480929864),(1340,69827377856572),(1341,1148531168368721960),(1342,572013781216305193),(1343,623995532539951397781544468676),(1344,4161241129),(1345,572016533216559145),(1346,130857387614409),(1348,9187298273665976377398),(1349,2515291170608515828862765410648105),(1351,262474118076930293647676858374),(1352,802216580627631716584931786756),(1353,1819524075560099884),(1354,136904230830134),(1355,5132024102214232180264296217116804),(1356,5132024102214232180264296217116807),(1357,5192923331761572758883667984105556),(1358,4685941425714160541751),(1359,60479649685545),(1360,9408979009807926493224),(1361,123706333732917),(1362,74355948493304303358869558),(1365,67626878033993),(1366,69825901289545),(1367,17614035669783629415025215150672199684),(1368,9408979011457731174496),(1370,38085258972461381534007340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c041c46f1489 0x19c06687af12be 0x2592033c62b08b2 0x17ec13186df0546) (w 0x124c02980550d8e 0xa34551834510ee 0xb8405a861f00da 0x9e436285630ae2)) (q (w 0x277c501896d11de 0x11643528a3d05ee 0x23e03380df0da6 0x1554082c54f0865) (w 0x84c14682450592 0x1bb405a803d030b 0x28f44ef896d0cfe 0x23bc06f87690e3e))) (q (q (w 0x26cc23f8604842b 0x19c2ce82150617 0x37c034808f09a2 0xd2c0268342842b) (w 0x84c4068a56865f 0x13442bf89350502 0x1164501856905ee 0xe36033808f042a)) (q (w 0xb2412281050d0d 0x28f4339828d007a 0x2312219c5b500e6 0x141425385dd03a6) (w 0x9040d084330b76 0x2d417b84d10afe 0x291c2ee44338426 0xc5c009850f11ba)))) (q (q (q (w 0x1a04036861f068a 0x9e42bf8a3d13be 0xfa42b6856905ee 0x10cc280c4591406) (w 0xfa42b6856912da 0x98a219c4591406 0x17ec219454381e6 0x19c0478215071a)) (q (w 0x1c1c0d18262811f 0xd1443b805300aa 0xb84036861f051a 0x9e435c8a3d0a02) (w 0x15b42b8856305ee 0x25b405a8a0307d2 0x37c3b3806708b2 0x5944a64067811e))) (q (q (w 0xa9432d86430c2e 0xc241da8a90811f 0xea403086390e76 0x194c05485450242) (w 0x185c10781c70c42 0x2dc047860d0c16 0xa342eb88770486 0xaa43b480730306)) (q (w 0x37c022830f044e 0x2a6277879c80c3 0x18606f80611069 0x954187828d0ed5) (w 0x18441a8183044e 0x18603380df00e6 0x11b42318a4512bd 0x26c41ec878e82cb))))) (q (q (q (q (w 0x68e1468877016a 0x31406580130165 0x143c0b2846d08c6 0x68c43440b385b2) (w 0x18405980a90e8e 0x103c3d18067081e 0x268c2f3406180ce 0x2ab448241658a36)) (q (w 0x18420780a91166 0x142c2dd406180ce 0x289431b820f0c8a 0x212c25b804302d6) (w 0x146c5078309072e 0x1bb20b5c2ad054e 0x37c033806104da 0x225427c816a8347))) (q (q (w 0x156454e81650a36 0x60c05480b309fe 0x103c3d1806100e6 0x16ea030c0670346) (w 0x2a6107828b065a 0x7c20b2c2690e0d 0x214c4f7804301aa 0x2cc3bd818302ca)) (q (w 0x18403380df0ece 0x59413686ee82cb 0xb22030c06100ce 0x5f42a14067855a) (w 0x90c1528aae82cb 0x89c14684fd016e 0x37c4c4876905da 0x68e2e98a6282d7)))) (q (q (q (w 0x8e404c811b04fd 0x15140c5821d0752 0x1774282850f0a22 0x16dc24c84190346) (w 0x104431184128133 0x250a08dc83307b2 0x129c17f82dd00ca 0x46c14f81d303b2)) (q (w 0x227451b85d3039a 0x16dc2bf85910932 0x46e03080df00ae 0x126c20583e70909) (w 0x26408d85dd0a1e 0x47c09082a30d2e 0x15fc41784fd016e 0x5ac38285b70d6e))) (q (q (w 0x18402b821305da 0x37c36986ed00d2 0x26606f86d309c2 0x39408d80cf0e51) (w 0x8ac15181430d2e 0xb24124811f0242 0x15fc146882f048a 0x16dc35b87690e3e)) (q (w 0x18402b82130b22 0x1c1436986ed00d2 0x5ac04c80cf81be 0x1b4c27086ed0426) (w 0x276c067409981be 0x15c5588099016a 0x1b4c27080610dda 0x1274126409981be)))))) (q (q (q (q (q (w 0x38c08e40cf8bba 0x55c1f48a3305c2 0x28ac52288dd0816 0x11fc045811f08ee) (w 0xa6c14e82d10582 0x12642bf840f0502 0x37c39d80990d6e 0x21ba045c0610b22)) (q (w 0x16dc04585dd0a1e 0x16742bf86050426 0xc2c06f86d300d2 0x33406f80690b3a) (w 0x22e06f873b0132 0x26624c88dd10dd 0x89c04c813f13d1 0x15c41a80df00c2))) (q (q (w 0x9b403080df0dda 0xbfc253408b8116 0x37c05980568133 0x5ec14e405780c2) (w 0x27ac35540df85ba 0x1a94361821304ce 0x2914067828101be 0x15c41f483e705fe)) (q (w 0x2cc4af85630ad2 0x12642bf80cd0f5e 0x84c4f540cf88b2 0x2660ab809881bf) (w 0x22c03080cf00ad 0x9b402b808a819f 0x17440344057819e 0x127c3dc80698312)))) (q (q (q (w 0x1af424c857f05ee 0x22e02b806109ca 0xbdc24f850100d1 0x139435e84990afe) (w 0x22c120805700c2 0x1b7c15586c680af 0xc6427584c880c3 0x1f940d0877c80d3)) (q (w 0x100a045c70904d6 0x208c1fc40cf948a 0x4761098a708237 0x9c413986c5052a) (w 0x17f406f86f882d7 0x205414a816b0dda 0x9c413986f70d8a 0x5ae0ae8a0a81bf))) (q (q (w 0x5ee06f828d1501 0x141412184991051 0x274436a85ab12a6 0x1b7436985fd0dbe) (w 0x16942d0827302f6 0x5ee06f8227051a 0x626030893f0da5 0x68e1138a490485)) (q (w 0xaa415280b70176 0x11f40d18758839b 0xa9415480b70176 0xa3449f82450ed2) (w 0x5ec0c480df044e 0x9cc2d085a504d6 0x73423587648347 0xaac3c28227048a))))) (q (q (q (q (w 0x101428e8402839b 0x68c0e6877083a7 0x9cc0bd82ab0312 0xa3413585a50b42) (w 0xaec0e9417b81be 0xa343958701135a 0x1c142fe87110e1e 0x16942d0827302f6)) (q (w 0x5ee06f827104d6 0x15ca0c4c1210f61 0x1baa0d1c13b027a 0x19ba0e6c6e9008a) (w 0x179a0ecc057008a 0x166c4d441f190b6 0x24ac02284b4842b 0xa6e2b684cc84ff))) (q (q (w 0xb4a14ec5210bd5 0x65615a80f7032a 0x155c2ee85b70c09 0xaee22b8402856b) (w 0xa5c45842c1948a 0x201410880188617 0xe361f9830105a2 0x1154209c47b06c5)) (q (w 0xa84092838d0cde 0xb740db81ab0502 0x621c6c0e706fa 0xe3408f81290fee) (w 0x256433740198502 0x125c33a80190f96 0x1c0c02287008033 0x17e1df805e871b)))) (q (q (q (w 0x10ce32486790a19 0x1aea242c4e30949 0x1e3a24dc5af0b5a 0x15c3a5449d87c2) (w 0x168c12444b5808a 0x25b444d80b50ada 0x172c2e4842f0a0a 0x132227cc2f70b06)) (q (w 0x165c18c8139027a 0x11cc32844ff8d6a 0x15c0e6450188f2 0x4e4468450b8dd6) (w 0xbcc28b450d827a 0x10b42bb84a50942 0x13b409e81370356 0x1476521867c8a23))) (q (q (w 0x170c2bb84e30e65 0x150e09e81370356 0x542a6c26b0cf5 0x1a922abc0110016) (w 0x150c35c455984e6 0x155c23e86c313a2 0x4e447688708b43 0x2c00a851d0362)) (q (w 0x168e36182ab0022 0x1adc2ff89c50a39 0x1a0436182ab0b46 0x9cc24b855704e2) (w 0x1b0400a80110016 0x1afa28ec47d0b42 0x290c24b45a184e6 0x1a042ab82ab0b42))))))) (q (q (q (q (q (q (w 0x54005801104e2 0x17e429845578d7e 0x29ac33645a18b12 0x1ad40b184d50a22) (w 0x1afc2ab86730a3a 0x1564008800b002a 0x4435f854d0d7e 0xaca288c0150016)) (q (w 0x1b042718871085a 0x144435c858b0a86 0x6c409e81390d7e 0xf942bf81a28567) (w 0x13240d888a68a23 0x76433a8597098a 0x4400a800b0d82 0x1a0228ec139027a))) (q (q (w 0x9a433d826d133a 0x150e008800b002a 0x84c51384690d6d 0x76433a8543092e) (w 0x1acc00880150016 0x146428e85b70a22 0x76433a8597098a 0x19b409e81390d82)) (q (w 0x144600a80110016 0xaac28ec47d0ce5 0x150e151891f0cf6 0x13240d88469114d) (w 0x4e409e8597098a 0x14fc4b083328a9b 0x153435b81370776 0x131428c84c90606)))) (q (q (q (w 0x136c09c813d0b2e 0x54008800b0cda 0x44050453f8d72 0x19ea050c13d0272) (w 0x16442cc86c31386 0x144429f80a10a9b 0x54008800b0d72 0x7643c986c08143)) (q (w 0x1446008800b002a 0xeda1a8c36d06a1 0xe8426643b78a7a 0x4f409c86730b22) (w 0x2c00a80110d72 0x19ec0fe83608a7b 0x14441b0c2a30556 0x1ae409c813b0a7a))) (q (q (w 0x1446008800b002a 0x1444192854d0999 0x4e435a81d90d82 0x4400586b9027a) (w 0x4ec2a14511802a 0x144435c85970272 0x14f600a80110016 0x15f42538a05092d)) (q (w 0xeec19982e509ce 0x54008851c8a7f 0x14fa28ec5110016 0x4dc008800b002a) (w 0x14fe36084cf027a 0xc0c29f846b0d6d 0x1ae4286851d0f26 0x2c33680a10a22))))) (q (q (q (q (w 0x143629e80150022 0xa8c155891f0cf5 0x44005813b002a 0x146436185eb0272) (w 0x143405086b90972 0x16f447f451188fa 0x14142538a4505fa 0x160c24b82130a82)) (q (w 0x44005801509ce 0x14a4267813d026e 0x19ea28ec4b90a32 0x239415182ab154a) (w 0x1b04337851d0d86 0x144435a81d900c6 0x133c28685190972 0x5409c813b0142))) (q (q (w 0x28635c80110016 0x18c25cc45b0cdd 0x2c00a84e509fe 0x12e2286c1370022) (w 0x4dc008800b002a 0x4ec00a83608973 0xd8609c80110016 0x9b41008a670d01)) (q (w 0x54527807f033a 0x4e409b80110016 0x144635c850d099e 0x91406980b5136d) (w 0x1a0420a828f044e 0x9b4181821f0cf6 0x1fc264819d04d2 0xd843398a4f0b22)))) (q (q (q (w 0x13fc25c83db0a22 0x4dc0d5850d099e 0x540d8813d0272 0x28435c80110016) (w 0x2c23e86748363 0x13fa10fc011002a 0x6c436081d909ca 0x1ae4008800b002a)) (q (w 0x152c27c40a18142 0x33434081b1848a 0x440058015016a 0x18c3378295134a) (w 0x7643608137099e 0xd86008800b002a 0xd8409e81371039 0x9b4471868086c3))) (q (q (w 0xf6c03184d90d4a 0x1b0405083610d66 0x44005801503b2 0x12e617e851686c3) (w 0x1b0418486a70b91 0x2c00a801103b2 0x135c3f084b089f3 0xb9419985350612)) (q (w 0x160c27c8505094e 0xa54184813d026e 0x1b0426b80630cde 0x2841b0866d03b2) (w 0x4400580150566 0x166c076832686c3 0xc4c49d432787ca 0x13e6008800b002a)))))) (q (q (q (q (q (w 0x1b042e7890b04c1 0x2c00a85a912a6 0x13fe28283e50022 0x98414680b70ed5) (w 0x2c33d82270d5a 0x10c0b180150022 0x1b0c4f788170556 0xf9427f81a30b26)) (q (w 0x2c33d82270b06 0x68a27fc0150022 0x172c33985a90b26 0x2d4203842f101e) (w 0x19bc1f2829510ee 0x68e00880150016 0x11f435b83fb0d85 0x98414680b51362))) (q (q (w 0xc9c33d81a30d82 0x54005866f07ca 0xa341a041a38022 0x13fc109859b123e) (w 0x18fc17b8497094e 0x4dc09d85830346 0x284255813d0272 0x2c00a86750cde)) (q (w 0x116415041a38022 0x9b412680190d6e 0x1a3c2c387cb1196 0x19bc1f281a30d52) (w 0x6dc09b813b0356 0x4400580150cea 0x20b410f86728033 0x44005867b0142)))) (q (q (q (w 0x9b435241a3802a 0xacc1b086a90346 0x237a0d1c6a904ce 0x4e42cd891f0546) (w 0x2c13484970276 0x129a09cc0150022 0x4f409b82f30a1e 0xfac1b141378afa)) (q (w 0x4dc2be831309f2 0x106c1f584128277 0x4e436081370276 0x2c33a859b01da) (w 0x1eca09bc011002a 0x1cac360813d09e2 0x12ac2ce8269026e 0x90400c83f30142))) (q (q (w 0x2e406080048143 0x266c00c4137844e 0x68c050867b044e 0x2c00a82b306c2) (w 0xf7c1fc400b8022 0xb4a00ac0b90023 0x2914253401981ee 0xabc49040a18a0a)) (q (w 0x19ec15586728173 0xd3a09cc59b0b26 0x160447e413b899e 0x39c20d413d8466) (w 0x68e00582e105be 0x68c2cb89650cf9 0x106a0d1c47d0ce6 0xb7c0d181390ff2))))) (q (q (q (q (w 0x4e6207800b05c2 0x132426181f90a65 0x4ea0d5c4e30347 0xa640d8413b8b0a) (w 0x18c3378801016a 0x4e449582e109ba 0x2c1af835706b6 0x13b42bb834e8363)) (q (w 0x6da10fc691036f 0xb741ab82e30b86 0x13b416342618016 0xb7417182610ce2) (w 0x98600581830482 0x1cb40ec81b10ce1 0xd6c09c892b04c2 0x2984005835f06ae))) (q (q (w 0x2c1ab835b06be 0xb7c16e87d08363 0xd6c0d8849714c2 0x6c6005835f06ae) (w 0x9860d8826f0d01 0x24a43378587069d 0xb740d886810276 0x4e449581d905c6)) (q (w 0xd6c1af82610e5a 0x2984277800b06ae 0x2c1af835706b6 0xb8416e88ca8277) (w 0x6c434080630cde 0xd5c1ad81391256 0xb8c10f800b06be 0xd6c1af8a6105ba)))) (q (q (q (w 0x87e2e1800b06ae 0x87c33888cb04fd 0xd7c09c82e105ba 0x1a04005835706b6) (w 0x4f40d1421f8362 0x19f40db858b02fe 0x133c26e84d50d22 0x1a0409d8497043e)) (q (w 0xd7c1718a610362 0xd5c1ad82df05ba 0x1a0209dc00b05c2 0x11433882710fea) (w 0xd5c1ad81391256 0x19ca09ec00b06be 0x19c414c8471101e 0xb7420182d7085e))) (q (q (w 0x9c4340800b05c2 0x6c609e866f0af2 0x2ab433e858b0355 0x24ac16f82e30ce6) (w 0xd7c1ab835b0272 0x29fa0d5c13b0016 0xb8416e85c30af2 0xd5c09e866f0362)) (q (w 0x8fa0d8c00b06be 0xae42d081b304d6 0x16dc163857309c6 0x6ac2c481b10ce2) (w 0x4f4337857904e6 0xb8416e82e304e2 0xb841f6413d8016 0x4ec26d80630cde)))))))) (q (q (q (q (q (q (q (w 0x4e4495813d0e5a 0xb741af835706b6 0x10bc3fe41ab8016 0xb7446586810356) (w 0x136c031866f05c2 0x4e449581d90ce2 0x2c1af835706b6 0x6ae09d813d0e5a)) (q (w 0x14142c18a75094d 0xb7417182990b9a 0x19c426d80630cde 0xd6c09c892b03b2) (w 0x1cb4005835f06ae 0x6ac2a5813b027a 0x6c446586808363 0x18c33782e105ba))) (q (q (w 0x4f4396813b09b6 0xd5c1ad81391256 0x13ca0d8c00b06be 0x10bc4f341b78b0e) (w 0x136c031866f0362 0x24ac09e872d0276 0xd7c1ab835b0272 0x275400582dd05c2)) (q (w 0x10bc2e281b70d02 0x19bc0d5854b0362 0x76426d867100c6 0x24ac09d813d0e5a) (w 0xd6c1ab82e10272 0x4e6005835f05ba 0xd3a09dc5bd1185 0x22e209ec3431022)))) (q (q (q (w 0xb0c32341ab8a42 0x32c20441b19526 0x30c0648674836f 0x266c05f87f083b3) (w 0x98609387f6843f 0x9be1e483cf1201 0x1141ed88e30f19 0xabe0a786f88543)) (q (w 0xace0b184d5109d 0x82a15cc80b0f15 0x4a4350420b8072 0xb5e147881a85a7) (w 0x1c44146813f1035 0x256a16ec78b04d6 0xb8e1f28039006a 0x240215cc2dd0571))) (q (q (w 0x119c2308a450576 0x1c4215dc58307ca 0x23bc3ea8673125a 0x2d41f2813f0fb2) (w 0xd63ab89cb006a 0x4fc05a869b0fb1 0xaee15d875685bb 0x47c24583bd05a5)) (q (w 0x384203842f0206 0x160c1f284090072 0x1d5c01a82dd0e8e 0x1cc2169c2bb0ee2) (w 0x160c1f2840905ca 0x1d5c01a82dd0e8e 0xb4c02c82bb0ee2 0x108c1d08a448577))))) (q (q (q (q (w 0x1f342cb82d38836 0x101c01c80e10576 0x160c1f282b90812 0xd616e80350eae) (w 0xe62cb83e505a5 0x3862cb83a50985 0x24f2028c05102fd 0x70c16842bb8b0e)) (q (w 0x126435741c38392 0xaee1f482ba8393 0x1be2157c2d7055d 0x70c2e4426584ca) (w 0x207c114854b034e 0x78409f878504ca 0x1e34165871105a2 0x1d5c01a876500ae))) (q (q (w 0x15c3c682950572 0xae401a87650eae 0x1e3409f82ae84cb 0x1d5c01a876500ae) (w 0x1b7a132c2650572 0xb5c37c42af900e 0xa5413282ae85a7 0xd43b280570f1a)) (q (w 0xb4a132c2b90eae 0x138409a42af84da 0x4fc02c807d0e8e 0xc4042407d8dbe) (w 0x22404d80950396 0x115c228890104de 0x56404389408063 0x31406686730292)))) (q (q (q (w 0xc410589af0206 0x494350877100fa 0x47c15c87570242 0xabc434403184ca) (w 0xc402b878d027e 0xd43b282b90eae 0x61c44b81028063 0xa544f0403580b2)) (q (w 0x15dc24c848480fb 0x52623a8a44826b 0x101a0c3c2f9036d 0x31e2c383e9018e) (w 0x2be24c8a29015d 0x1c03b82090651 0x72e14a89bc836f 0x8261b883130019))) (q (q (w 0x1a43408843006d 0x1d7c327859709f6 0x29544be857d0932 0xddc3284037899e) (w 0x2722034c4230736 0x1e444f1420b85fa 0x274437c42658bfe 0x1bbc13586e108e2)) (q (w 0x9940e6426f938a 0x271a132c26f0dee 0x143c2ea87ad0b52 0x119c37b89670ca2) (w 0x1674137826508c2 0x1bbc2bb826b0dc2 0x17fc06f4265938a 0x148421b426584ca)))))) (q (q (q (q (q (w 0x11fc52684ac84df 0x289c28c888908ee 0x13b43e486e70426 0x1674132842d0dda) (w 0x17e42c4857b0d52 0x9cc36242af8dee 0xb6c14082a3059a 0x184c29842b98dee)) (q (w 0x28ec239865106fa 0x17e42c48a370572 0x16743d682af039a 0x49437b82db0bc2) (w 0xb3628785008573 0xae437b82af039a 0x73413286ec839b 0xc0c3f48262839b))) (q (q (w 0xabe25984b102b6 0x99437688a11029 0x1b1410981cd0df2 0x3c434041cd84e6) (w 0x11ec0a440f181f2 0x52638a88b881f3 0xae62c182c10ca1 0x29e05384290ae5)) (q (w 0x109401c80ab0ae5 0xf9405384070812 0xe624c85970b06 0x1f2053c46b0dd9) (w 0xddc22f40ab842e 0x1bd401b850a8583 0x1c5201bc5c3039a 0xaba169c519150a)))) (q (q (q (w 0x151c151859b01ee 0x297443385eb0dc2 0x73437a80370a16 0xb3437c40f78b86) (w 0x73437a850b05a6 0x275c15a42af8b86 0x122429c82d10502 0x11a4376857d055e)) (q (w 0x1bd428582d30df2 0x1bb409285c3039a 0x142c16986f908d2 0xabe2e181cd0dea) (w 0x142c4c2847914dd 0xb362e181cd0dea 0xb3616689590dd1 0x1bb2169c3030961))) (q (q (w 0x1bd428582cd08d2 0x1322166c5c3039a 0xc6424c84e503f2 0x7e629785330b2e) (w 0x13bc37780f70d89 0xd9c345834909ca 0x3de16686f9055e 0x1bbc258854710cd)) (q (w 0xdc28583030632 0x1bd416686f9055e 0x1e1a16dc5c3039a 0xf1c1e686510b72) (w 0xd9c1d480690d16 0xabc2be803701ee 0xb342e181cd0c0a 0x142c23586ed05b6))))) (q (q (q (q (w 0xde2e181cd0dea 0x193a07bc07712c5 0x2682157c49909ce 0x24bc05342cd8646) (w 0xdc2a986e685b7 0xde05382db0dee 0xce01983810601 0x4d2053c2730db9)) (q (w 0x65c0cc84c9067a 0x65e2c5849909da 0x6661f083e303e5 0x7ce436854b0615) (w 0xc920cfc19f0711 0xfac42a42db8742 0xc9e2df85f085bb 0x59219ec45d0bb9))) (q (q (w 0x54c4cb41658b32 0x4ec00943418b0a 0x114368413b8a52 0xf2404b43498d9e) (w 0xa5440340978112 0xd5e4f486f70d8a 0x62a1adca45093d 0x137c3a1435f93ca)) (q (w 0x1baa1b0c7b70db6 0xd8e37486f500c6 0xd5a1adc58306b5 0x8943d587bb023e) (w 0x4fc0be804f067e 0x4e4029826904ce 0xb1c1be85dc86af 0x291c1ab857d0b6e)))) (q (q (q (w 0x144c13482670932 0xcfa163c1390026 0x144c16384a10aba 0x4e40be80530026) (w 0x166420c835f0932 0x4e4029817d0016 0xe044a280d0858f 0x12340818095070e)) (q (w 0x2521abc491091e 0x4a425380330676 0xd5c303850f11ba 0x8e40c581ff0442) (w 0x98c2fb855d0ae2 0x16640ac82b71116 0xc7400982670932 0x9a4135804f009a))) (q (q (w 0x4e40be80530016 0x1d820ffc2c70976 0x201a110c753008a 0xa040688103023e) (w 0xbf41be8349056a 0x47c41742b58a26 0xd2406882130206 0x129c523833d06c6)) (q (w 0x99c24c85fb056a 0x9a41b0804d0646 0x7fc289831d04d6 0x17dc131855d0026) (w 0x4e4029817d1116 0x13616384bb0b32 0x17dc02684710c0d 0x14c13585991116))))))) (q (q (q (q (q (q (w 0x4e416384bb02fa 0xdec0cf404d857e 0x3461c283870702 0x5f42cc8321134d) (w 0xd6c4e6813483ff 0xad62718499148a 0x254c16485370bcd 0x1c2a163c28f0b56)) (q (w 0x1f2190c45108ae 0x6dc0ac407d8422 0x127c1c1834e8677 0x205a1abc2f703a6) (w 0x16fc528435f8a96 0x138c05743678ace 0xdc62c18978815f 0x75612d81d504b9))) (q (q (w 0xd44428836b122d 0xdae2688a5886a3 0x26aa1c0c45908a5 0x12ac057438589ce) (w 0xe1e2be883e815f 0x1af21c4c5ff0819 0x161404c43bd89de 0xcf62bf833c8133)) (q (w 0x3821e6c4f50865 0x134c42b40e1863e 0xc9e2b38326863f 0x297a1dec3bd0f39) (w 0x160c0e940f381e6 0xede29d83b683a7 0x17a09bc073026d 0x135c3bc405f8306)))) (q (q (q (w 0x137436e43e18e8a 0x4f4172865687d7 0xf6c02288870606 0xb521f6c063099e) (w 0x11341fb85cd06de 0x35406b8295017a 0xfac19583db07da 0x217c24c8585008a)) (q (w 0x18c1b58a5504ce 0x1141f583db10c6 0x1c9c2ad40bd80c6 0xb5614782e507ea) (w 0xf6c1f588e30179 0x7da05ec04500c6 0x2d41fb813105ca 0x133c1ed8481089a))) (q (q (w 0x1bda098c0bd00c6 0x2f4022813104da 0x2fc43b8a188263 0x114098872b051a) (w 0x13205ec12b017a 0x2434358800f000e 0x4c61ac83550932 0x1f8a0fbc4db0e89)) (q (w 0xd843958719107a 0x7dc226823d0b3a 0x18c05e804507b6 0xdbe0068138817b) (w 0x16143f1814f0efd 0x99c36243ed8932 0xd361a684e10d8e 0xb7c17082150cf5))))) (q (q (q (q (w 0x14b44a38342842b 0xb7e27481b5062a 0x165c24c84e50f81 0xfde09089c087eb) (w 0x103602280570e99 0x43e0878111101d 0x1b3a209c38f1171 0x12da20cc6dd00ae)) (q (w 0x1e32212c1e503da 0x10ce155842988e2 0x1de221bc3830c25 0x120c0bd89c51486) (w 0x9c437b82ab014e 0x10a6135870f0852 0x9c4229c99d0ded 0x123622b8492890b))) (q (q (w 0x179a247c0e70ec5 0x1144501449186be 0x30c33844ad87ce 0x9b422940c38192) (w 0x1e2403183eb1432 0x9ac38784850193 0x1c4a440c98192 0x12640d1817f06aa)) (q (w 0x114e192817e8347 0x205a047c94b011d 0x1dc379448582d6 0x1bc032867080ef) (w 0x1b7421983f6896f 0x20a219c91104da 0xfa415d861d0212 0x40c219869f096e)))) (q (q (q (w 0x262041c0cd0256 0x1ea42b6815703ba 0x3f411880cd05f2 0x114423786628133) (w 0x20c118889908ae 0x8c2041c76f019a 0x97c20441dd85fe 0x8c42c380cd03ba)) (q (w 0xf9c040845e83bb 0xbfc20484050076 0xa0412582610d3e 0x33407e823103ba) (w 0x9b436e84830b0e 0x42449140818106 0x4262c383e90c3a 0x98424581170121))) (q (q (w 0x1a7c51081270422 0x40c02c8109096e 0x1b7424180cd0102 0x1da040c26d0106) (w 0x120c06681030212 0x20404c80810106 0xec447b87da80ef 0xb1415484890772)) (q (w 0x1e041688291050a 0x84408f80830e5e 0x4a434f826d0dba 0x123a03bc91100ee) (w 0x20603b87550192 0xfe41ee83df05d1 0x11ac3b7408387fa 0xc8c2f14091858a)))))) (q (q (q (q (q (w 0x296c0ad81630ef2 0x3ac15580c90ec6 0xaac048869f096e 0x3243b1826d0dba) (w 0x244400780770eaa 0xc6414d40918f1a 0x14643bc87c30b2e 0x296c2f5815b02c6)) (q (w 0x1b7406487630102 0xaac03b875504da 0x12dc1df869e8103 0xcd41c782e9013a) (w 0x2663c08059066e 0xc0c266856d0835 0x1de42cb81030132 0x10c0ad81630a32))) (q (q (w 0x20ac52d85eb0b62 0x30c06487630bd2 0x9b436e83eb0122 0x1d1415580770eaa) (w 0x1d8c073878d0102 0x244403b87550192 0x1dc4ac87548103 0x11a404040918ede)) (q (w 0x1dc3aa80c90ec6 0x9c43c440818122 0xf0424540818102 0x4a43b7869f0882) (w 0x1d54040811f0256 0xc7449c407780ee 0x147c0af84b28103 0x266449825a8123)))) (q (q (q (w 0x169a061c58f0895 0x270c37c858901be 0x170c2bb826b0dc2 0x20e206fc4ed039a) (w 0xeec0e68109824a 0x37c37382650dda 0x45e2a788f881bf 0x4f40eb83790675)) (q (w 0x49e09a8613069e 0x1baa09ec2db02fd 0x11ac28541cd8f7e 0x1a020ebc0df0dea) (w 0x32c062857102ca 0x1e4c10582b90546 0x1be43cd846f08ca 0x2f437481d70dee))) (q (q (w 0x1a020b2c0df0dea 0x59437541d782fa 0x23da0b2c6ed006e 0x24bc37b41dd824a) (w 0x594108c0370a16 0x6720b2c0df0dea 0x3bc19f414d829a 0x3be0ba81650476)) (q (w 0x260a118c8cf02c9 0x52c03c819d03a2 0x5d407782310d02 0x221c374407989d6) (w 0x1efc1c283030dd6 0x25542ca80d3121a 0x1e415b817509d6 0x1ba2077c1650d52))))) (q (q (q (q (w 0x1a0444380ad06e2 0x243446780ef0606 0x165406983670b32 0xadc0ba84eb12aa) (w 0x7340b286a900f2 0x1a0411d859480f3 0x25540ca40ad81e2 0x5444ca8071033a)) (q (w 0xabc27386a9015a 0x287428c89f10d16 0x1e4373817502ca 0x1bd2038c165057e) (w 0x532056c0df0e32 0x8e44aa868b0432 0x1464464813b13e2 0x139c09885830d62))) (q (q (w 0x16643548499143a 0x5d4056807106c6 0x37c03c86e702ca 0x1e61ec841080e3) (w 0x160c52289970ca1 0x9dc1ec8118815b 0x56c19385f11066 0x93c09f8155031e)) (q (w 0x20ca077c4990956 0xd5a078c18b10ca 0x142c52a83630b06 0x1c427280df0dea) (w 0x17420f41198932 0x77c0cc8335082a 0xd3c34082e5013a 0xc941aa838b0376)))) (q (q (q (w 0x1f7c262830302fa 0x5942cc86e30de2 0xd8c2c184990d8a 0x142c038824f069a) (w 0x37c37a86eb0dce 0x12640ff82da8263 0x181a0a5c1650232 0x1344458a5308c6)) (q (w 0xc94007800701d2 0x4c428584bf0296 0x4640b280df0dea 0x2b41098826809b) (w 0xfa444e80f10b7a 0xd8c2c186c50d02 0x594038824f069a 0x37c37a81190d52))) (q (q (w 0x13340be817902b6 0x3a624c8599009a 0x16f443281550159 0x82c30340ad8d52) (w 0x294c065850b0ca2 0x13340bc80e9015a 0xd341b18599009a 0x1c412786f50232)) (q (w 0x1360b2849901be 0x1341f384230815 0x160c07480cb05fe 0x1bd408c834d06c6) (w 0x11fc06f8071049e 0x144c1ad404d82ca 0x22742de8651015b 0x16640be84bd0d02))))))))) (q (q (q (q (q (q (q (q (w 0x59429485830932 0x1bb409680f281d3 0x27c43408a270d16 0x222c2ca889d0426) (w 0x166435480f101d2 0xd8c2c184990d8a 0x1464038824f069a 0x1b9c0b2804d0a56)) (q (w 0x1c8406f86f50232 0xfa40eb826281d3 0x166439080e90ae2 0x1bd408c834d06c6) (w 0x3a606f8071049e 0x127c078c3831155 0x3ba079c2ff0b06 0x3f420a803b0862))) (q (q (w 0x3cc25e859501a6 0xf641f3865101a2 0x1b1437886a90ae2 0x1b9c28c85830932) (w 0xd8c17f80cb0dd6 0x1c412786f5069a 0x3a4003832501be 0x4640b2804d0a52)) (q (w 0x3a406582ff0812 0x4641a683630b06 0x1c412780df0dea 0xec23e81648077) (w 0x1bb201dc165057e 0x13441b1846b12b2 0xfcc01d86ef0dea 0x52437b404d81be)))) (q (q (q (w 0x37c37a80370a16 0x84437a40718076 0xae2068c6ed01be 0x1c437c846308da) (w 0x1c602686e901a2 0x1c41f280790dd5 0xd12074c04d0dd2 0x1a651e82f900d2)) (q (w 0x1a4340861f14e5 0x3a418186fd01ee 0xf9c1f4803b0d52 0x1ba403883e50dd6) (w 0x185201dc0d1009a 0x16441b8404d8552 0x1be423880d080d3 0x1bdc01b850a80e3))) (q (q (w 0x1b844e180df0dea 0xf4a01bc0710076 0x26c049837b0736 0x24aa01dc08700ca) (w 0x1242038c46308da 0x9d2043c2ab02c6 0x23ca049c10300f6 0x99c01b40d188f2)) (q (w 0x3a632e886681bf 0x1d52075c0eb0599 0x7ba077c7630192 0x149c0b380f390b2) (w 0x1f9a07ec2b103ce 0x79422441198512 0x4c6113879f04ba 0x526066845703d5))))) (q (q (q (q (w 0x12e02a804b0689 0x1d2202ac29914f1 0x2f43ab414b8e56 0x1184104414d8eca) (w 0x2f43a64155914a 0x71c12441658eb6 0x1d6a0b3c29714f2 0x12d43ac4179881a)) (q (w 0x4d425c84a0831f 0x56427184990aee 0x6663958700832b 0x19820cec70f006e) (w 0x3c09e40ad815a 0xd3c2f682f7047e 0x6b4056835907ce 0x3c428b40ad8932))) (q (q (w 0x6740568847032a 0x15dc2c586030f2a 0x12640da8273138a 0x5ea056c70509c6) (w 0x271405680f18906 0x4f64738806815b 0xb32056c7a50159 0xad2028c32300a2)) (q (w 0xe43308a450576 0xf9402880e10cf6 0x162c24c84e304e6 0x144171889080a3) (w 0x180a028c4e30932 0x1cac40a40f181e2 0x1c3c05680510e02 0x179451386fe80a3)))) (q (q (q (w 0x1b1c10983f3071a 0x17fc3828a8904e6 0x1442168711138a 0x9e433040ad89c6) (w 0x126417b838705be 0x17fc38284e3085a 0x2b438089c500a2 0x2b40fd86fe815b)) (q (w 0x1b1c02885ff0e0a 0xb72028c9c504e6 0xbfc21b40ad847e 0x138c24c88ab0376) (w 0x6d616a887e833b 0x229a028c26b00a1 0x152c4a941bb8352 0x746214876e839b))) (q (q (w 0x1d920ebc8c90ce5 0x7ae13880370542 0xdfc0d181bb0a2d 0x90c09f81350942) (w 0xfcc127858b051e 0x170c0288183044e 0x2bc27184990aee 0x240400480ac8347)) (q (w 0x14b4423850f152e 0x2624c81a90366 0x14cc0bf83551531 0x2bc0048499114e) (w 0x144127858b09c6 0x1e342ba81eb07e6 0x2612081830346 0x24056c2730dbd)))))) (q (q (q (q (q (w 0x68e13880368013 0x5cc4e740098012 0x2bc2f283f5032e 0x7ac00484e90632) (w 0x116a004c051049e 0x5ce00487570062 0xda0cbc0090c51 0x2b43b8819713f2)) (q (w 0x6ee01681d6832f 0x2b401b88030f19 0x20dc35041d78ee2 0x14b41d38683043a) (w 0x29140dd83a30336 0x2bc44882fd1102 0xfa41f381d709c6 0x93c2c584070ada))) (q (q (w 0xb942bc803100a2 0x243ab81970f8a 0x2b40c181730e8e 0xfbc0bd40ad84e2) (w 0x120c2c584e3138a 0x2b60048757015a 0x1e32057c17b1389 0x1e3421785cd052a)) (q (w 0x138c25085050ba2 0x1d5c2bc80310932 0x2b64e280ad0012 0x4d20b9c57912e9) (w 0x260048031015a 0xc622185070b99 0x2082056c26d006d 0x65e21f828f036a)))) (q (q (q (w 0x96c12c8043026d 0xaac0044137844e 0x17e40bd419b80a2 0x10720cdc19b138a) (w 0xa3401b41b5844e 0x9cc3698a8104e2 0xa3c0da419b8336 0x66c47880ae8377)) (q (w 0x66e30189c4815f 0x15dc2748271024d 0x49e3ca82f70932 0x29920ebc1ad047d) (w 0xd3c22982710a26 0x138c3ca8613026a 0x93c2c585770932 0xaac0dd41eb80a2))) (q (q (w 0x7be1dd81088377 0x65409dc1d70275 0xc0413887b50c06 0x144127858b026a) (w 0x12642bb848304e6 0x3c057896f09c6 0x54c16b803683af 0x5620fdc13f00a2)) (q (w 0x75c0fd81ff84e2 0x7fa0ebc5c304e6 0x17d42e041fb84e6 0x8fc1ad83f112f6) (w 0x7ec0d6851302a6 0x138c24c8051049e 0xd5400780af12de 0x1e6409a41ad86b2))))) (q (q (q (q (w 0x162c1d181d7035a 0x170c1398051049e 0x25bc27184990aee 0x232446d4135815e) (w 0x75e2f98602835b 0x26ec057896f0906 0x4d62e181350aee 0xe8c18a82fb036d)) (q (w 0x25bc09a800702fe 0x93c2c5849909c6 0x1e057827300a2 0x93c2c583a312a1) (w 0x10ac10d413580a2 0x89c12786fb036a 0x204c0eb89ba836f 0x1264271896f073a))) (q (q (w 0x2bc24180070aee 0x11f40cd40078b86 0x1c2e180af0906 0x1d1454f80a6800f) (w 0x25bc2f2842d0a32 0x9cc028824f09c6 0x4ea053c007015e 0x4d40ca82fd001e)) (q (w 0x3bc093819d03d6 0x93c2c58271085a 0x15dc003827300a2 0x2bc4b784e30932) (w 0xaac2f54007814e 0x25bc28c80070012 0xbd2003c051015e 0x187c3e34009916a)))) (q (q (q (w 0x2822007c3cb078a 0xa5436e4051801a 0x2540e78084814f 0x4c1b740858136) (w 0x4c0284017802e 0x14621180168027 0x17e42ba808d0bb2 0x117400b408d8b6e)) (q (w 0xf2c00b409588aa 0xa5c19685c88137 0x203c0888244815f 0x49e14a82270396) (w 0x4d62ba85ff0b4d 0x322026c2a50099 0x33a09dc0450902 0x267c51141958642))) (q (q (w 0x172c43b8549016e 0x111c11382991332 0x67623f8a7a8337 0xf2c1e284ad0e15) (w 0x31c0ac41cb86c2 0xac2898457092e 0x12641a5849f069e 0x72c2c182f708b6)) (q (w 0xae36d84cf06d6 0x1b42063c31313f9 0xd820acc6cf00c6 0xbdc0e9402b8056) (w 0x160c24c88e0839f 0x29424b41d38a0a 0x75e1f289bf1176 0x75c20180491461))))))) (q (q (q (q (q (q (w 0x164c385896b05e2 0x1c2a024c3e508f2 0x125c0eb802913f6 0xf9426080a501ea) (w 0xa420089ca8053 0xa64c285830846 0x165c03089650da9 0xa636f80290b36)) (q (w 0x160c01484730091 0x111c41040298626 0x24bc36e4049851e 0x11d423d870a814b) (w 0x75e11b803681eb 0xb440f08a1b0349 0x15c3a741a58596 0x12bc20841e18f02))) (q (q (w 0xda0f5c5eb0f2e 0x93401b40cd819a 0x7fe2c2803683f7 0xda104c587006d) (w 0x90414f42118466 0x86e11a80368433 0xda0a7c14f006d 0x55c01b415382a6)) (q (w 0x876120827482af 0xda118c7af006d 0x234c01b42339196 0x8de38e8036846b) (w 0xda11cc9df006d 0x9040c0423b8d1e 0x8fe3e580368303 0xda125c241146d)))) (q (q (q (w 0x131c01b424d8fc6 0x97e120827c84bb 0x291a130c2410e81 0xaec01b42638482) (w 0x99e1a0803684cb 0x67a136c3ed006d 0x1dc01b419f8482 0x7660ec803680ef)) (q (w 0xda049c2410125 0x9040e740378292 0x1d4c003874c8293 0x3044c58248839f) (w 0x90613587608183 0x66e12786fb0335 0x9c60e780450eb5 0x185a04dc3c50135))) (q (q (w 0x129a0b5c16b0162 0x10142b680cb04c6 0x45c12c42638806 0x58c26c87370612) (w 0x9d62388756822f 0x11406442778556 0x9e62ba83688193 0x49413988070da1)) (q (w 0x205c238876484fb 0x1c0c0b181a3044e 0x1b44003875b04d6 0xa5e3b082730ec2) (w 0x1d8214dc04d1089 0x112c39c429f84e6 0xa5c3ac8a270ec2 0x1d843b285f90fae))))) (q (q (q (q (w 0xa8614f86d10426 0xa8428c83951111 0xa7c36880070eb6 0x17e43eb82410e06) (w 0x58c42987610eca 0x1c3ad82410e06 0x58e14f86d10ec2 0xa3c14b827d0eb1)) (q (w 0x68c3b081630ec6 0x7b441841638ec2 0x16bc0dc424183d2 0x2120dcc5cb1332) (w 0xd12042c3550792 0x23bc07b82f70742 0xacc09e427d8016 0xa5e24386d2827b))) (q (q (w 0xa5c09e88e9100d 0x40c253811f027e 0xdc217845d0706 0x160c06f8239019a) (w 0xf9c00986390ada 0xf9413e832900a6 0xbdc1a2834b09ca 0xde477800b01ee)) (q (w 0x47c146898d0439 0x15c42b183ff0206 0xca4029804b09da 0xd141a584e507ca) (w 0xdc00580f705ee 0x4f631c88ef04fa 0x15c42b1895d0439 0xdc09e819f0a26)))) (q (q (q (w 0x4c194804b00a6 0xd1427684e504fa 0xbdc2c186390696 0x3dc1f283e70ada) (w 0x3201bc8ef0016 0x3c160400d8732 0x23bc1f3800b006e 0x1a1c2a780908097)) (q (w 0x1da414c85b5048a 0x124029c6d30ece 0x67e21a8444827b 0x1e0436e81850ef1) (w 0x133c272803d027a 0x25b40a482e1016a 0x3c039804b147a 0x23bc1f3800b006e))) (q (q (w 0xde41cc80128097 0x160c27787bd068e 0x3dc1f3856d05ee 0x4f601b88ef0016) (w 0xd1c0c083870019 0x98c19e400d8ada 0x160c009809506f2 0x1ec20a4c3e70ad2)) (q (w 0x1b4434a81238246 0x1a720c0c057031e 0x60436d876d0246 0x13b40a483c707ca) (w 0x3dc17b804b001a 0xf9c0058037001e 0x4a006c13d11de 0x3411c83770736)))))) (q (q (q (q (q (w 0x3647783e7006e 0x15c0bc81850da1 0xddc48383d706ba 0x1fac34f400f8752) (w 0x14c3b740378092 0xd1418b8095006e 0x3e01e842f001e 0x115c30f88fb002d)) (q (w 0x1b450182f7095a 0x340c388ef0272 0xf1c47d40378b06 0xd14027802e8097) (w 0x13e21182c0805f 0x12c04a8129005e 0x1b405a8073001e 0xbe27289d8801f))) (q (q (w 0x31c1a28095009d 0x3a025c06d0636 0x18e2007c04b06d6 0x13e27783bd009e) (w 0xbc4008233001e 0x4e401b804b00da 0x280c2c1818711de 0x13a007c2f7001a)) (q (w 0x23bc09c80370096 0x345018583030e 0xe64028402f85ee 0x12e0068a0306ee) (w 0x1db404a88030f11 0xd1c276839b0db6 0x3c03682330096 0x61c4778139006e)))) (q (q (q (w 0xbdc0068a030b06 0x2d4024402f805e 0xc5c3b680950f12 0xbc1a5834509da) (w 0x4e40368037001e 0x61c17b823311de 0x3450188010b06 0x3e22c818e801b)) (q (w 0x4e1f483e70025 0x1062017c13f0565 0xbdc19740498192 0x167401587b70396) (w 0x133c23586d100ae 0x74c46686d48057 0xa5423886df14f2 0x12e23586d10092))) (q (q (w 0xce4182801f1459 0x4c20182e50666 0x8ac34483cf0b06 0x914055844f0876) (w 0x33401e88210492 0x1b5c05a82950dca 0x13e1d483210d92 0x10141ba801312fd)) (q (w 0xac2378321009e 0x1b4402586cd0092 0x11c4300401388d6 0x167409684930057) (w 0x15c009846f0642 0x1b4402480ab0d12 0x15c052401388d6 0x26fa024c0130da6))))) (q (q (q (q (w 0x11f436f404b8b06 0x170c053880f009f 0x1b4400986d3088e 0xdf407a40518092) (w 0x1243688235047e 0x261c48e81a480a7 0x1b6146812511ee 0x1b405a89bf01e9)) (q (w 0xf9436486d700a6 0x1b4402886dd0afe 0x1b3409283b30092 0x1b4402780130da6) (w 0xa43f640138092 0x14436e80490da2 0x12436889850026 0x1fb406740138026))) (q (q (w 0xf942bc847508f6 0x652014c0130db6 0xf942bc846708c2 0x1b6c01480a50da6) (w 0x223436640298026 0x1b5401486d1001a 0xa600986db000e 0x2a843d0850f0339)) (q (w 0x4e00986db0052 0x29436984710051 0x2a410840138026 0xaac0238019144a) (w 0x7942a582a300c2 0x219c2f580e902b6 0x1b5c2688a41122a 0x150200cc51b0bc2)))) (q (q (q (w 0xa2c1078243038e 0x11e0238a248053 0x2592024c28313fd 0x6436d826b00c2) (w 0x1b3c46680c90da2 0x1b3a00cc5e10026 0x1b7a027c01312b2 0x13c369801908d2)) (q (w 0x112c3c786cc80a3 0x2f436d85890bfa 0x1b4c02886d107b6 0x1b3c00c86df009e) (w 0xab416140198026 0x1460df881a809f 0x1b6c1b0846b02b1 0x4c00c86d5000e))) (q (q (w 0x14e00986cf09ee 0xd2405e80a50da5 0x1b3c00386db0da2 0x13dc36740618026) (w 0xbcc0aa40138026 0x6b41a1849702fe 0x1a94230809b0012 0xc642cb84e50932)) (q (w 0x1b5402980610026 0x2fc08d40098032 0x663fa80c88027 0x10e41880430f3d) (w 0x4d2029ca931321 0x2c2030c4ed0b1a 0x5ac323406d89c2 0x140a052c24f0df6)))))))) (q (q (q (q (q (q (w 0x7543cf86370552 0xe1138003013e 0x23c12b83e311ad 0x1f3a047c24f0df6) (w 0x29204fc46d0702 0x178a053c2a9054a 0x7ec11d80fb0202 0x26414082250606)) (q (w 0x56c13b82c904b6 0x84c0c98191027e 0x1e7a04cc04500ae 0x2a6022805704ee) (w 0x2a409080990d25 0x15c02284e10afa 0xce41da87da8133 0x1d5c01383970842))) (q (q (w 0xa44142809f0c2e 0xa044dc8113021a 0x6440ae82570592 0x15f412786fb0326) (w 0x13842e181e100ae 0x26406b80d5008a 0x11c40a640998426 0x2c602b82ab0153)) (q (w 0x26e4148815d02dd 0x27c30b82610c62 0xa040bc805d00b6 0xb3c16481170132) (w 0x138410980b104aa 0xcac241824f0df6 0x170c0f080570afa 0x9840564099808a)))) (q (q (q (w 0xb24140809f018f 0x15c2be848304ee 0xe0454d409f808a 0x15f42db846308da) (w 0x119404b827e819f 0x9b44208033005a 0x33c130814f049a 0x126427382170d26)) (q (w 0x80402280570906 0xb42fd80c6805b 0x2a2016c483013e 0xb40bc80b114d2) (w 0xcac02b80990012 0xce094803a805b 0x16dc298824b0bb1 0x25e1d2859e8077))) (q (q (w 0x26620985250725 0x1c0204fc88f0b95 0x1143b240b18882 0x65c3ab40c78eae) (w 0x1c0405e8702819f 0x2ab43bb40d58e0a 0x1a5206bc7610f16 0x232022c693008a)) (q (w 0x28ec0d481b30432 0x17e42c480070b42 0x3a62ce8162811b 0x175207ac3bf0c4d) (w 0x1c0a07bc5b70bf6 0x137403140fb81be 0x1d2c006873a8203 0x44e0068752821b))))) (q (q (q (q (w 0x2208bc4d100c5 0x343a2406b80d6 0x27e04f88768247 0x4e209ac00d0dfd) (w 0x11d4515413d93ea 0xbfc342414988f6 0x1a7405e8692829b 0x15c1c6414f8d2a)) (q (w 0x11e400b41558e06 0x3240f0415988e6 0x1c6234807082b7 0x5220b5c17904e1) (w 0x1354048414988d6 0x5be4e180c88123 0x2620bfc5ab03c5 0x141c1db4099861a))) (q (q (w 0x61603987d28303 0x3220c3c2730011 0x139c0044193884e 0x6762778008832b) (w 0x220d4c4eb0011 0x1fc004407b80f6 0x1d603a800880ff 0x220e5c2690011)) (q (w 0x5d4004417782ee 0x5460a8800882eb 0x872004c0ad0011 0x1fc1a340ad8306) (w 0x7360e6881e8307 0x63a0e9c583094d 0x7ea016c40f005a 0x40a341d58412)))) (q (q (q (w 0x186430a80db0c5a 0x91c3ba82830516 0x4dc12d8169048a 0x190a000c22704b2) (w 0x1d9206dc5b50c5e 0x1aea0b4c76314f2 0x15602a880f0876 0x1520e9ca1103a5)) (q (w 0x15c39b40558532 0x6b417a813883c3 0x139424c81f9073a 0x6b618c8597150a) (w 0x37607180dd0271 0x6da071ca950ed9 0x21dc18580bb016e 0x1da423e8759036f))) (q (q (w 0x38e0718227051a 0x1c3b383950119 0x112c216817a811b 0x22420f1c58909da) (w 0x7e60ca849902a2 0x1d9c0d6c9f50359 0x80605a898683f7 0x68c071808d0edd)) (q (w 0x23654a81870b3a 0x2343b884a90345 0x6ac02a408d830e 0xb1c02ac2a702fe) (w 0x1dbc38f80df051e 0x103c046876d031e 0x38c4e1870481c7 0x1db4207818f0ede)))))) (q (q (q (q (w 0x80c00440e3811a 0x1c1415482950592 0x1db40c7876f01be 0x1d2a0bfc40f011a) (w 0x4ee05a80cd0276 0xaa411381b5073d 0x129417e863a836b 0x12cc3b3420f8b06)) (q (w 0x1d2c10784950932 0x2343b684dd00c6 0x1d42107c0e30ee2 0x2184107813f0282) (w 0x103c0c7876f051e 0x282107c08d0eda 0x1d9c24c854108ee 0x160c39d847f11b2))) (q (q (w 0x6343a5813f001a 0x7b410784cf00c6 0x72c10182c903ca 0x5fc14781b50e0a) (w 0x103c0c7876f0e3e 0x38c3b8808d0eda 0x9c01287d48143 0x9e14489fe804b)) (q (w 0x1a1a047c251011d 0x196417781df0222 0x2843b4871f0c92 0x434147880703e6) (w 0x1dbc28384dd0202 0x103c046876d031e 0x11fc52281d282ff 0x5fc114820108ee)))) (q (q (q (w 0x1d2c07187710a0a 0x4fc046876d0202 0x21d20e9c42f0286 0xa3c40381d30222) (w 0x2343b6818f0ede 0x28d424d41d3881e 0xa3c43e855b0b96 0x924176817e83db)) (q (w 0x7b40e981cd0c82 0x84c08084dd021a 0x1dbc14780a10e3e 0x2343b6840f031e) (w 0xb5c0d38a66821b 0x5fe0e685090c82 0x1d9c0ba81950391 0x1cec0c088950606))) (q (w 0x1dbc031874b001a 0x103c046876d031e 0x19640bf853b0a6e 0x1c142a785090c92) (w 0xb5c40f81cd0c82 0x1dbc05080e30ed2 0x2343b6840f031e 0x2eb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150190459630211200735512759746600),(1,262474117966281354402810994707),(2,212945636320753039272520499204),(3,2040039),(4,426024),(5,163),(6,1745097),(7,9335047914476721348704),(8,50583239294995),(9,50583239622709),(10,50583239565331),(11,14631420108),(12,5839167541),(16,257522661221307970811783872528),(18,37936842579973),(19,68723436593172),(20,495453137172578349),(21,141304157634785),(22,9334597489634342150199),(23,90716621955113),(24,68725986926652),(25,1008916279506116743),(26,48362493268556455063363593),(27,15101239497),(28,1040451924875976851),(29,5192928284428498160185022963236917),(33,34088551882759),(34,1139528367697166352),(35,262464748901864310168371920935),(36,3959857172),(37,117112082899092),(38,1751958533391704108),(39,1040431),(40,270246217769164845),(41,14905541226990620082220),(42,4686035980963759489077),(43,139102516093015),(47,9150683996048519929873),(48,1139547610023649481),(49,66527433515093),(51,69823015288879),(52,9408965504506602864818),(53,9195020328),(54,4464440855001540378631),(56,140202833707094),(57,67),(58,9195003944),(59,16912449588),(60,14160683078),(61,9731907624),(62,8388943889),(63,13490004008),(64,8560329696077853892743),(65,32039928803546089866297350),(66,68009715026025071334457476),(67,572017632728244265),(69,876598),(70,16711942240),(71,2150190459931999938285000047517700),(72,56631425884201),(73,74960116151608252793233461),(74,139103053717710),(75,77380661434338376513061026),(76,572025879065714767),(77,123709689569481),(79,604179122219355581139994992693),(80,123151745474607),(82,144297005019182631150448742424893144055812),(83,17614380495507203436382029689793953796),(84,1013427578130645113),(85,1024017),(86,136351656091689),(87,563017027187785773),(88,954863183070994486),(89,140204712927445),(92,69826370822199),(94,123703179010133),(96,46733271146501),(97,140754200109239),(99,1144053407936053374),(100,8322211925),(102,14295408692),(103,76775349789611552450289717),(104,1148554258851397752),(106,7896161326732369723446),(107,9372063008610239578185),(108,1008923424519667808),(109,17613812585564234610471804100627562500),(110,1237124),(111,1499188),(112,1044962122311327951),(113,123153825923159),(116,16711860310),(117,127008023134343),(119,138552828133500),(120,141304291885305),(121,38387453335714109019439118),(122,59380607819793),(123,9408979022453854183644),(124,14430150853),(125,117653515976756),(126,572013781216280623),(128,66526292647977),(130,468430990323638319),(131,67707262165158179432210473),(132,8389402704),(133,69822679785513),(134,1008859098928029737),(135,69827377242133),(137,136352931709012),(138,6241632277),(139,66527366406229),(140,68725651234869),(141,414377898989232148),(142,6510051369),(145,138552760303688),(147,69827377422389),(151,144294180267714720978730915843553859092484),(152,17614360195764928077464281604348329988),(153,1153045214430617760),(154,117110202761270),(155,3173222820734921252885),(156,9798992004),(157,1008888236590424116),(158,1040449724912550020),(160,51130847756321),(162,314468808947946840344620072966),(163,1315075283132653572),(164,14430077024),(165,963886876879142965),(166,7859051647111944708156),(167,9150598488138068394000),(168,11074052136),(169,11611185204),(170,1139528365683712054),(171,11074052148),(172,17114521804),(173,68177841971287),(177,14362280022),(178,8486515701484524347494),(179,572025875709927444),(180,9372081014205542219836),(181,1139537163924963430),(182,10847144907794660253702),(183,69824827531319),(184,3020234784),(185,1121517267924459716),(186,8264573738418419597348),(187,127004801294376),(188,1139537163924217958),(189,141304157642848),(193,1044945627757707304),(194,387322213545590788),(195,2039848),(196,3557105681),(197,102266259734690),(199,1139533865389334624),(201,69824827531317),(202,15638257704),(203,1044903839536947253),(204,954863184949723189),(205,4612122915423690072104),(206,15638011944),(207,262472608211071987804788867116),(208,8121049129),(209,2039860),(210,2150158270771006118242927549612052),(211,38085074311363111413989420),(212,128108608430120),(213,8523849807),(214,139653480636617),(215,414377899861377029),(216,1819524075560058924),(218,3210030739389908688943),(219,309517049565568571441141923881),(220,20771337597356400662571190830609244164),(221,572025875844210729),(224,68725651120160),(225,7315234848),(229,1499176),(231,116556286443604),(232,138555176222816),(234,7859159749997756579892),(235,12013690932),(236,963852242866847796),(238,794715),(239,3837314620635906121735),(240,9334953287748799856712),(241,140204444295264),(243,30239925592079),(245,572013783363862567),(247,8389402697),(248,4685968447862754230310),(249,68723033874473),(250,1819512527265316896),(251,1135017065582633065),(252,127007888285736),(253,9371954913971972915296),(254,10134519862),(255,2007092),(260,16443416628),(261,123709353992340),(266,7932829615108083712054),(269,12550823988),(271,5704810549),(272,1139547059529613432),(273,8560329651539981877303),(280,120960574963764),(281,117112082825268),(283,8117526748222268145716),(285,81922609545268),(286,126457259958377),(287,120960709206068),(288,61026586763311),(297,572008284127944752),(298,47832917008403),(302,1044959371853865012),(303,105016045436981),(304,9372085527150213128245),(306,117111142899764),(307,1017926228882333748),(311,21104030009140724628202379155176013868),(314,123709286236244),(316,1148557009912299708),(317,33539064520742),(319,9335034403677772824780),(329,8389115949),(333,32038858757263131979063300),(334,8523472958),(345,56628540153892),(350,51130982113313),(355,69827377479733),(361,896276805966422114),(363,68723168157732),(364,1148557009039925461),(373,69827176153135),(374,468400752277233669),(375,1459212463857246212),(391,468430991934283783),(392,1823994136525709318),(399,572013784102264905),(423,9298258019017209512132),(424,4686036001855420047430),(425,15053020595190753755202),(431,69827243204646),(440,9224480049370997866674),(441,6510256181),(451,1139538264241840329),(452,1139547610023633044),(454,1139528367697477686),(456,572016533283668015),(459,69824827482185),(463,215421516399346320571583840296),(469,53331616145440),(473,53331481927712),(486,4575283464424686731308),(496,9298194951023394496617),(506,127008023060646),(507,4161085457),(509,69825498415159),(514,120960574849172),(530,468430990793498671),(549,140754200477897),(578,21103644531929143198834536181731049476),(582,9445746392767397470368),(590,56630956449865),(593,129757942939812),(613,262463237818372261827529834502),(638,4161142805),(651,138554371571884),(681,794697),(682,262463237818372264576912883718),(687,32039854985043497655394336),(688,1837535725022232626),(730,29140078370836),(759,100065222246449),(772,4464575966839121977352),(774,1769950938648330244),(775,9150598490336890331256),(776,1787965337157812228),(781,1842008532686258180),(793,16912310325),(797,17114431584),(798,3350823),(803,1819512527466643500),(805,14942340130748496445506),(806,243207025671061508),(810,3252549),(815,8389484597),(816,981897982156128310),(817,1135026966690889852),(818,14610298737421724516418),(820,3318097),(827,37480722203628425615786028),(831,1008886589873487968),(849,1144051209582936117),(861,37782953658532082238308398),(869,17614360195764021198591594200123359236),(876,900819989153259574),(893,1491011),(909,6510157841),(914,140200551743650),(917,8389304373),(920,468427692459982856),(961,6510313545),(967,56630687973449),(975,34088551882774),(976,1148557009912430812),(979,116558367064148),(986,1153058410315186389),(1002,30240126828564),(1005,262470492037476332793191841836),(1015,8523571262),(1017,1148557008301629628),(1020,10134519894),(1023,69827377766453),(1027,4026867744),(1028,69822679687200),(1031,69827377725500),(1035,69822679760934),(1036,572025878663045173),(1037,32989040255012),(1040,563000534983155732),(1042,6510157856),(1046,69825901027369),(1047,3557163040),(1048,34088551882790),(1053,123151745204264),(1054,108308070047826),(1060,8389607521),(1062,6510256160),(1065,69822679785510),(1070,140204444549345),(1072,68723033899040),(1077,30240126844950),(1078,8389607469),(1082,68726724927508),(1083,32989040254996),(1084,68723168157716),(1085,468427692459999300),(1089,3837386685926861103145),(1090,57179973738535),(1103,9298172442926566744188),(1105,69825498374185),(1108,314470321470415540720478142508),(1111,140204376522848),(1115,572010484829118496),(1118,468414497984487432),(1119,8389115945),(1120,97318457409577),(1123,1035944471051493460),(1135,68723637919785),(1138,69827377872958),(1139,138550679412790),(1141,7181500464),(1147,6510305312),(1153,136902620020790),(1156,16912310332),(1161,1040491),(1162,1040443),(1165,69827176308815),(1170,2109623162728739484342333489594372),(1171,59380607868976),(1173,981902380337037398),(1175,1024097),(1176,118211728097364),(1177,118210922790984),(1179,8388976672),(1189,56628540227631),(1191,9150566960191495512184),(1195,5838921747),(1196,794709),(1199,1139534415078654100),(1208,8523825231),(1211,68725987041312),(1219,3557179412),(1224,6510067772),(1225,8389402686),(1228,563000534513369133),(1229,5704687666),(1230,5704704053),(1238,121504558719036),(1240,1139534415078768788),(1242,1108003719927685270),(1243,110510986133649),(1247,1098995421161300116),(1249,8523849783),(1256,69827377815607),(1257,7859195749650737307698),(1261,9999671349),(1262,8523669595),(1269,69823015346224),(1270,1153060607123661005),(1271,69822679785494),(1273,60480119504937),(1275,81922005327925),(1276,6509994025),(1280,136354543009912),(1283,1747425245675167748),(1286,10256777048639016419346),(1289,6510190624),(1290,126457259827241),(1291,252559716987521837668862312452),(1293,29140078297108),(1295,1112523263144796361),(1297,163426221028544491710826299398),(1303,1819512527265275936),(1311,9076748448252361490582),(1314,119861063303365),(1317,117112150016197),(1321,9445881521099197178046),(1325,69823149563942),(1326,572014334193360937),(1331,68723637919792),(1332,572013783363952702),(1336,6510051376),(1339,123708480929864),(1340,69827377856572),(1342,572013781216305193),(1344,4161241129),(1345,572016533216559145),(1348,9187298273665976377398),(1349,2515291170608515828862765410648105),(1351,262474118076930293647676858374),(1353,1819524075560099884),(1354,136904230830134),(1365,67626878033993),(1370,38085258972461381534007340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x51c316804d073d 0x20ec11388790046 0xa3c3b4871f037e 0x1db4207818f0ede) (w 0x51e0868175011a 0x21e401181110371 0xa3c0508769044e 0x51c430810d02ea)) (q (w 0x2343b6818f0ede 0x286086883b081e 0x6c053410d8012 0x15044ab867f0a12) (w 0x294c1b8851907d2 0x220c16487670b22 0x86c4608033052a 0x181c3b481b30b7e))) (q (q (w 0x1cec02f86970426 0x7fc080874b001a 0x103c0c7876f0142 0x2343b6810d09ba) (w 0x38c3b886b70e4a 0x1e3c29587668037 0x158c2b483d90bee 0x11fc23b8a450466)) (q (w 0x1dc435b87250c0e 0x1d2c006873b01c6 0x103c0c780a10202 0x62c046876d021a) (w 0x99a00dc6b70036 0x11dc1d2863b148a 0xa5416482a30bee 0x84c2b2856b0ade)))) (q (q (q (w 0x1d2c06f87050036 0x181c050810d0202 0x63c3b780e30ee2 0xce046876d081e) (w 0x11dc253847f1489 0x76c44187670932 0x6c0a9803303aa 0x3439d80df0e0a)) (q (w 0x43408084dd0e96 0x1dc4050813b03fe 0x6e046876d01c6 0x5a019c00d0e8d) (w 0x5a02fc46508de 0xdcc380408d88da 0x1bfc05887828143 0x1d409c40a78e0a))) (q (q (w 0x72c053406b80d6 0x29e00d875880eb 0x2c61b985e11261 0x1d4058899d0e95) (w 0xeec38d80208163 0x1cdc3a687490043 0x2c4053823d06e6 0x1d6238800900ea)) (q (w 0x1cc400f801d0fa9 0xdcc382401d804a 0x2c6234899d0396 0x85c05a89b70d25) (w 0x89c092882f130e 0x1d2c0e5870101ce 0xa6a071c0b100ea 0x11a4071410d837e))))) (q (q (q (q (w 0x18c1b9875881c7 0x5ac0cb87788277 0x4ec26784d10ece 0xb9410f413b81c6) (w 0x1fc231809b0696 0x1d609d8075033a 0x4940fa8311130d 0x1c04113894b061e)) (q (w 0x1d3438b874f0396 0x1d407187490e96 0x4140d3407f88e2 0x1fa04dc027048a) (w 0x2403a874d09a2 0xa6c0218a2280eb 0x60c17d813c80ff 0xfd40bb83190352))) (q (q (w 0x4161b980a681c7 0x267406a40b18162 0x2c423484830396 0x741dd89248163) (w 0x2209dc24f0df6 0xebc24440b18162 0x4940ee8a130abe 0x72c0a3c701027b)) (q (w 0x2c43a587170e9e 0xc1c19b40b188e2 0xe1a0a9c3ad00b6 0x3da0bac49909ca) (w 0x1c407bc57d0a1e 0x5fe267819682ef 0x1d620c0c9270785 0x2c423e810112b2)))) (q (q (q (w 0x62e17681ae8307 0x1d2a0c1c4710305 0xa340588183023a 0x167405640b181be) (w 0x1d3c0588146815b 0x11c40c1874b0e2e 0x47646f80de8163 0x612026c04d140d)) (q (w 0x32c09c403f807e 0xf9406689be8197 0x12c00b41478412 0x61622087568307) (w 0x63e412884d0e6d 0x18941fe80250c19 0x1cc0218a0d026e 0x158200ac015044e))) (q (q (w 0x4ec0b680a30c7a 0x89c2d980b90a36 0x4940c74025910a 0x27cc55a88de8147) (w 0x342a987428173 0x63e220875302db 0x56401d851504bd 0x1c3d082790bf2)) (q (w 0x63a01dc5750b1a 0x6542504159830e 0x3e607c8172831f 0x5a0acc9f902b1) (w 0x1d2a0b9c3c9079e 0x2a5207cc46b01f2 0x65e3b3877114fa 0x11340e8803b0d45)))))) (q (q (q (q (q (w 0x10bc07c846b085e 0x11ac3b6403b82b2 0x9ba01dc1590076 0x221407940f98a46) (w 0x1d4a079c2b103ce 0x11d400b4159933a 0x6be0058214833b 0x25a0d9c00b046d)) (q (w 0x1cac3a9400b8016 0x49401d848a812f 0x7263a1876d0776 0x5620e6c28d07f5) (w 0x72c3864159801a 0x49440381c902b2 0x566235876d051a 0x89c05b80bb0009))) (q (q (w 0x7260c38158800b 0x11ac0038783032d 0x11f401d81590392 0x1d1c53e89028077) (w 0x24ca0cbc0070e7a 0x72401d81970bc2 0x42c383403b82b2 0x9ac0c380070ef6)) (q (w 0x143c01784a28217 0x11ec23a801705e6 0xb4c20d402f89da 0x5c1c3856d092a) (w 0x2a24073847b08ea 0x13b4135802f0e22 0x120c30184d50b1a 0x1c12017c58d0896)))) (q (q (q (w 0x744030877114fa 0x3c2017c26b005e 0x1634225802f0b86 0xec23e81870216) (w 0x160c0c7402f82b2 0x314065403b8932 0x3160c9811280c3 0x32e3ed85af1091)) (q (w 0x1d840b680190ea5 0x183c1ea40f1805e 0x1164249813313da 0x42c4e187888217) (w 0x3c43b6812b08ca 0x98453487768217 0x5bc3a9810b0c02 0x3c401787610e86))) (q (q (w 0x1e2c062878b0556 0x316386802f0ec2 0x31606280f1115d 0x11942498133129d) (w 0x44e0e580c48217 0x566078812b0ed9 0x3c43b0826101ad 0x28fa0b7c743005e)) (q (w 0x100c2cc817d0546 0x160c06b811d00c2 0x1e24300810b080a 0x1db4062811302de) (w 0x1d4c017815901e2 0x203c3c440d78e86 0x1db406b842f08b2 0x1d4c3c5828d01e2))))) (q (q (q (q (w 0x1db423880c501ca 0x118c0b940c581e2 0x6406240d78926 0x882062c02f0ec2) (w 0x1db4062802f006e 0xdc04b410b81e2 0x3c43b6810b0f12 0x27e40c34037818a)) (q (w 0xbc0b1801b006e 0x3160c38036812f 0x3c62ba8a1f0f69 0x42e33b82050721) (w 0x17a089c26b006d 0x17a08ec49308ae 0x2a0a0acc49313da 0x84c28d89dd1516))) (q (q (w 0x27b40b983d482df 0x3fc23284930266 0x1c0b584590712 0x4ce01b85ff005e) (w 0x11641c480ff02b1 0x11c406340ff8bfe 0x4cc07f838d14fa 0x120c01b81d1030e)) (q (w 0x6438040ff805e 0x6413a413393a2 0x11c43bd41338266 0x56600387070376) (w 0x4ac23281730239 0x201c090868d02f6 0x170c146848313a2 0xa3411381b6823b)))) (q (q (q (w 0x35c22b808c82e7 0x1a32046c5fd025a 0x1c44231808d00fa 0x23ac0ac811d02e6) (w 0x4cc3a6408d8426 0x61c50a8019011a 0x25c01b800701fe 0x66089802f02c6)) (q (w 0x17fc22c84ed01e1 0x29f40f180c6811b 0x314046838d02d6 0x120c0e88007005e) (w 0x30c00c8037012e 0xdc24181d10bfe 0x2172017c019012e 0x3400c408d89da))) (q (q (w 0x27444ce87568187 0x1c1c0dd877a81af 0x3c406b819881e3 0x30c01b8007011a) (w 0x31401780970032 0x21aa00cc03704d6 0x21ec020813b007e 0x3ca017c0b70e62)) (q (w 0x2a3a01bc2270482 0x5e43bc403f8086 0x23608587da8083 0x14dc25880470965) (w 0x153c04d8a67040e 0x1c1a023c2450a12 0x924282813f0076 0x239204bc28f10ea))))))) (q (q (q (q (q (q (w 0x59c45487db084a 0x135c04c849d06a2 0x9e00c80270612 0x1b4198864d082d) (w 0x2e40d381e50322 0x84c17688df03e6 0x28c3a5409b8032 0x1dec23e875a8187)) (q (w 0x1c0c23e8710818b 0x1d6423e877081af 0x1d7423e878481e3 0x3fe0aa870e81e7) (w 0xecc47b83ab0c95 0xa34029810b824a 0xa2c02889ea80a7 0x89c55580ae80a3))) (q (q (w 0x192c5498114815f 0xd4424e880f004e 0x6426b83090132 0x43c0134099851e) (w 0xf340c08544804f 0x20c40218a16821f 0xaac01f88528227 0x1ce40648736807f)) (q (w 0x4ce0ad875c823b 0x7c209dc0b1018d 0x1364293815f055a 0x5660f0873882ab) (w 0x1d5a0adc9330e71 0x124023415f8162 0x134432f828f10ea 0x144c340478032)))) (q (q (q (w 0xaac021822700e6 0x59e0e58702800b 0x143814173824e 0xc03f41798396) (w 0x8c01d8517037a 0x2d4105881b027e 0x1cc2e1828f10ee 0x2cc3b14003844e)) (q (w 0x2c40e587030006 0x1d743ad81790eca 0x35a01dc46b0032 0x14078407f933a) (w 0xee01d81cb0e0a 0x16434f82e51179 0x82c0818093069e 0x1d144ed812b01ba))) (q (q (w 0x17bc16840b383ee 0x1a320bcc11f025a 0x40c0498059117a 0x5e40fe80190b3a) (w 0x2d4105834f05ca 0x4d436c828f012e 0x15c24c819501fe 0x72c00c81f90b06)) (q (w 0xec207800d0036 0x15c3198002812f 0xec00d80970032 0x16740e580970166) (w 0x6402b8499032a 0x6c0fc8583001a 0x72c06a40038076 0xb1c07740978032))))) (q (q (q (q (w 0x2c43ab82ab04c2 0x6405e8003012e 0xe01d840f0036 0x16bc09081c1025d) (w 0xfa4203809f085e 0x24c0358699013a 0xbfc09580dd0206 0x21e44e98023016a)) (q (w 0x1c1c11382d7036a 0x167414785830396 0x594020877300e6 0x6c20780190006) (w 0x4a404940038076 0x26fc330403b8d1a 0x72c0d780610072 0x59c1f280e101d6))) (q (q (w 0x160c0fc8499032a 0xc49780fe8073 0x103c0e580190956 0x1cc09e40398072) (w 0x12ac00180390c66 0xba035c01900ae 0x8c25282e509b6 0x89c1218245027e)) (q (w 0x126400c84ab0006 0x56c01c828d032a 0xa017c06b0b06 0xbc01c84ab039a) (w 0x270c067402f801a 0xc01cc0190162 0x1ae0ca802f0956 0x136c00e804f0225)))) (q (q (q (w 0x64001807304aa 0xdc3ed401d8556 0xeec14e8025087a 0x74061801509b6) (w 0x27bc40b80430fde 0x4cc06382ab00a2 0x1cc03580ef023a 0xc24182270162)) (q (w 0x5600c802f0956 0x12401f81e90bd5 0x205c1118749026e 0x4cc06382ab00a2) (w 0x540d4803901de 0xbc05884ab0006 0x28a00ac019044e 0xc00a801d81c6))) (q (q (w 0x3ba00ac02f0956 0x31c3b2806302fe 0x9600c80b10eae 0x540e588190e01) (w 0x942558003005e 0x962558003005e 0x9401bc1cb01fd 0x67200ac019002a)) (q (w 0x7400a402588f6 0x562558003005e 0xf8402080210e89 0x6402b80150336) (w 0x6e40478114803b 0x135c057830f0d96 0xa3c113894b00e6 0x6416b88790046)))))) (q (q (q (q (q (w 0x15c319800314ee 0x24c34f40218032 0x96c16580d30242 0x64113824f0b3a) (w 0xe604786ca805f 0x1ec04482ff0109 0x1a7c23284090cc6 0x71c07a85830416)) (q (w 0x8c01780790072 0x4ac14682451036 0x1d144ed830f0612 0x1cc319802107c2) (w 0x6402b8227002a 0x7600e80a70006 0x206c011829b1321 0x1d74113828d048a))) (q (q (w 0x6fc5384021803a 0x86010828b1036 0x643b1800f02ed 0x1a52007c7590eca) (w 0x93c2ce80930156 0xb42017c12b0032 0x4c44cc81bf057a 0xbc069879f054a)) (q (w 0x21e440d8023016e 0x1d6400789f7051e 0x1d7411380730042 0x3400a801d018a) (w 0x760a8814c801f 0x7f2010c92f0005 0x1a3405a8093003a 0x642ce80ab008e)))) (q (q (q (w 0x29c0e5812b051e 0xdc0078021125e 0x1ffc007c019001e 0x26401381c2803b) (w 0x49c38486ff14f2 0x1cc00e8003051e 0xaac5344003801e 0xc02080ff0e8a)) (q (w 0x6402b800f002a 0x3a001c1cb001a 0x3a00ec00302e6 0x7401b8003000a) (w 0x49c06a40038032 0x1d5c08b877a801f 0x6400a800300ea 0xc00787ff003b))) (q (q (w 0x296a007c019003a 0x10407f82ab03d6 0x7400c8015001e 0xc0a5400f8396) (w 0x43a4401d801e 0x1d6c11380fd0eba 0x1d400787650556 0xdc00c80150006)) (q (w 0xb42000c019003a 0x1e140928991021a 0xa3440d88770046 0x420780d708fa) (w 0xc23580f08007 0x14001c001081e 0xea007c001081e 0x167450d820d016a))))) (q (q (q (q (w 0x14c09a40158032 0xa3409282d1002a 0x1cc489800f01ce 0x1c12007c0030002) (w 0x103c002401588d6 0x7600a80058002 0xe0018001001e 0x1600180050141)) (q (w 0x14007c07f0ead 0xc000847d081e 0x11f40078001003a 0x72c000840f0006) (w 0x405680188003 0x164fc80008007 0x3e07681070001 0x36c0ba81550ecd))) (q (q (w 0xa3410f876f0182 0x3c05a80490e56 0x941b2800d0e96 0xc127808b0656) (w 0x3e00280190002 0x761f2804b0291 0x86000820300cd 0x16c183891b066d)) (q (w 0x10e401085550fb6 0x1242da82e70a96 0x2fc10f899b0236 0x1cc146801d0e96) (w 0x4001824f0116 0x76002800f0e76 0xb9c21c89710fb5 0x3643a5821f0236)))) (q (q (q (w 0x842a58555007a 0x1242da828d130e 0x3c39d801d016a 0x22c0008073000a) (w 0x4a007c003049e 0x46a009c757030a 0x60a00ec757030a 0x166c1f28023936a)) (q (w 0x1dc4146801301da 0xc007847508fa 0x18401e84ca8027 0x93c045800100e6) (w 0xa3400e828d016a 0x1dc400980b5024a 0x3e001847d001e 0x3a009c1890001))) (q (q (w 0x6400084dd08d6 0x39c23a8022801f 0x165c1f280eb00c2 0x3c00280a6803b) (w 0x257c52589b0800b 0x18401e81448047 0x1cc2378023016a 0x1d243b1875d0002)) (q (w 0x960078005051a 0x76c00580f71255 0x1fcc2fd82d908c6 0x1422c80250eca) (w 0x3c3b180030e92 0x2e0078105000b 0x43c232836504fd 0x9600784830656)))))))) (q (q (q (q (q (q (w 0x54c1b684390119 0x9408e821f0236 0x514549846f0cd2 0x8a42da8a810042) (w 0x266c05f828d0026 0xfcc09d800b0426 0x40398763000a 0x16007875d0032)) (q (w 0x1240d8400b925e 0x1424088843b0c96 0xb4440781ab0a0e 0x1d74039876502d2) (w 0x1414c85c3001e 0x29a002c0010426 0x2c002800f08e2 0x15c4978122800b))) (q (q (w 0x48a005c019000a 0x9e00c800500ae 0x2e007800b014d 0x2dc30d82ef03bd) (w 0x19940d286550176 0x18cc1d983ab06a6 0x1cc0ee828d024a 0x29c02b800100c6)) (q (w 0x2c00c8005001e 0xa6403980548017 0xca017c00111be 0x9c005802f08e2) (w 0x227c2468016804f 0x47c237802b08ca 0x4c14688070d3e 0x1402b80010b3a)))) (q (q (q (w 0x26a005c00b0032 0xc12788210232 0x15c00082991212 0xbc0138019000a) (w 0x1b430840178016 0x8ac1d681e50cca 0x1244c380b9034e 0x113c0a081110286)) (q (w 0x201c01780170876 0x93c03988df0426 0x24240f980270006 0x15c000800b0532) (w 0x121a005c019000a 0x840b888b7033e 0x1d3c039828d024a 0x400780a7122a))) (q (q (w 0x18c00580b10eae 0x9200bc019000a 0x2d42da86470cd2 0xa9c07289b708de) (w 0xa3402280211502 0xc00781590026 0x1d543a780b10eae 0x6400280630016)) (q (w 0xe00b80010426 0xc7c0b7854f0051 0x9841cb8165118e 0x400780730006) (w 0x2c3aa80b10eae 0x120c00c800500c6 0x2c43ab802f002e 0x6400280630016))))) (q (q (q (q (w 0x6000801909ba 0x11ec04a40038012 0x160008077047e 0x1c32004c0010345) (w 0x562005c1251012 0x8a007c3f30aa6 0x3c009c0a708de 0x140068077019a)) (q (w 0x406f400f8002 0x6606f870c802f 0x4c00081a302d9 0x140078001019a) (w 0x270c002c00100ee 0x4e4978004801f 0x8bc43680910149 0xd42a5854f045a))) (q (q (w 0xacc304801f0256 0x8610984e101e6 0x31400e80710ec9 0x4c078820b0042) (w 0x1400680cd02b6 0x82c02f401d8002 0x74009801b019a 0x4e000800f0006)) (q (w 0x40b1814701a1 0x140f780a6803b 0x36207800d0e86 0x74006820b1401) (w 0x3c06680130f16 0x239c4d6400d8002 0x42e180d70462 0x4e00080fa801f)))) (q (q (q (w 0x4c1f2800f0009 0x29a007c00d002e 0x14007840f125e 0xc2403487068027) (w 0xb9438885a9066a 0x75c132880f0b96 0x6cc09c842f07d2 0x1402c806500de)) (q (w 0x55c0a6401d8002 0x4b400e810303fa 0x4c473807d0d1a 0x170c09a80cd09c2) (w 0x3c0068003000a 0x62002c0170002 0x240008005001a 0x4940858a2e800b))) (q (q (w 0x5c402682ce801b 0xacc304801f024a 0x68445180c50426 0x400280b1035a) (w 0x228c3b2400f8006 0x140588003001e 0x6840068736801f 0x3c37d8959000a)) (q (w 0x2564380400d8006 0x1d82006c005001a 0x34005878b08fa 0x404380400b8006) (w 0x228c0808756801b 0x2c40058003001a 0xebc065400d800a 0x264c08489370552)))))) (q (q (q (q (q (w 0xa540188977024a 0x1df438680c9024a 0x1bec002800d0ea6 0x2e00081a30016) (w 0x7fa006c0c901d1 0x412e400f8002 0x6600081d88027 0x94a000c0010475)) (q (w 0x20b4078401d8556 0x354004870c803f 0x1cec00f81fa8043 0x297200fc40f0016) (w 0x1544242402389be 0xa140c583f90022 0x2a0400e84fd0522 0xc109801f09be))) (q (q (w 0x143a585e10df6 0x4600582ab0ed2 0x46008800b014d 0x7e3a688c7010d) (w 0x27ca012c46b0021 0x9e26f83ad0a42 0xaac0ae835f05d5 0xae15588be8053)) (q (w 0x36077800d0441 0xf444db80810001 0x41fb814e8003 0x126427280130f4e) (w 0x167400882ab003e 0x1439b80250006 0x20400c89b68003 0x1fe41fb804507a2)))) (q (q (q (w 0x1407780130556 0x1d6c24c873909ca 0x2f400184dd14ba 0x4e01280110002) (w 0x1aec24f83dd1079 0xa1c07c85c70a0a 0x16ac47281ab0526 0x1d6c24c84e50026)) (q (w 0xaac52e80291502 0x405e875d0e72 0x4437d800f09ba 0x73a000c003004a) (w 0x32007c005105a 0x14001800f0056 0x20a000c0250002 0x84c0b084fd003a))) (q (q (w 0x292006c0270556 0x9ec02e822f038a 0x340c88817031a 0x84c01482ab1502) (w 0x1d74001800109be 0x3600280250e92 0xb4007c9c301dd 0x4012800b000a)) (q (w 0x94110800e8023 0x3600680050022 0x1c077802302d5 0x940008003001a) (w 0x1d4a000c9c3000a 0x2f43b8400382be 0x6c07840078162 0x2c000846b001b))))) (q (q (w 0x3c0548760801f 0x14000800b001a 0x1c238878a801f 0xc005800d001e) (w 0x600480050002 0x14010800b002a 0xb800b0002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h76 h78 h79 h92 h108 h111 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2161,(R (R Z3312 u96 96) u120 120)⟩,⟨Z286,Z1500,(R u111 Z2429 111),Z3866⟩,⟨(R u92 (R u76 Z605 76) 92),Z1760,(R u101 (R u85 Z2745 85) 101),Z4054⟩,⟨Z985,(R u101 Z1938 101),(R u121 Z2979 121),Z4158⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1233 u96 96) u120 120),(R (R Z2299 u47 47) u173 173),Z3352⟩,⟨(R u1 Z420 1),(R (R Z1550 u78 78) u96 96),(R u114 Z2589 114),Z3917⟩,⟨(R u32 (R u14 Z791 14) 32),Z1810,(R u56 Z2814 56),Z4086⟩,⟨(R u21 Z1046 21),(R u111 (R u101 Z1995 101) 111),(R u92 Z3091 92),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1288,(R u14 Z2342 14),Z3519⟩,⟨Z479,(R u79 Z1599 79),Z2636,Z4014⟩,⟨Z894,Z1854,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4109⟩,⟨(R u21 Z1078 21),(R u56 Z2031 56),Z3155,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u92 Z1368 92),(R u111 Z2409 111),Z3661⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1703 65) 101),Z2667,Z4034⟩,⟨Z944,(R u101 Z1901 101),(R u121 Z2936 121),Z4130⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),Z3211,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1193 32),(R Z2167 u108 108),Z3317⟩,⟨(R u79 Z335 79),Z1507,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3900⟩,⟨(R u79 Z657 79),Z1773,(R u56 Z2768 56),Z4059⟩,⟨Z995,Z1957,(R u121 Z3026 121),Z4165⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R u111 (R u101 Z2316 101) 111),Z3428⟩,⟨(R u65 Z441 65),(R u32 Z1558 32),(R u114 Z2593 114),Z3984⟩,⟨(R u79 (R u76 Z808 76) 79),Z1817,Z2849,Z4094⟩,⟨(R u85 Z1060 85),Z2011,Z3105,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2346,Z3525⟩,⟨(R u76 Z499 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2644,Z4020⟩,⟨(R Z908 u50 50),(R Z1869 u108 108),(R u57 Z2924 57),Z4114⟩,⟨(R u21 Z1085 21),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨Z174,(R u92 (R u76 Z1428 76) 92),(R u111 Z2414 111),Z3670⟩,⟨(R u76 Z546 76),Z1727,Z2681,Z4039⟩,⟨Z956,(R u37 Z1907 37),(R u121 Z2940 121),Z4135⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1199 32),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3321⟩,⟨(R Z379 u136 136),(R u32 (R u14 Z1514 14) 32),(R u111 Z2471 111),Z3905⟩,⟨(R u14 Z684 14),Z1788,(R u114 Z2797 114),Z4064⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),(R u121 Z3036 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),Z1256,Z2330,Z3495⟩,⟨(R u65 Z450 65),Z1571,(R (R Z2615 u59 59) u179 179),Z3994⟩,⟨(R u21 (R u1 Z842 1) 21),Z1825,(R Z2855 u120 120),Z4100⟩,⟨(R u85 Z1065 85),Z2020,(R u57 Z3117 57),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1352,Z2356,Z3613⟩,⟨(R Z510 u78 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u56 Z2652 56),Z4024⟩,⟨(R u114 Z925 114),(R u37 Z1879 37),(R u57 Z2928 57),Z4119⟩,⟨(R u85 Z1106 85),Z2055,Z3198,(R u85 Z1106 85)⟩⟩,⟨⟨Z179,(R u92 (R u76 Z1436 76) 92),(R u111 (R u79 Z2418 79) 111),Z3765⟩,⟨Z554,Z1749,(R Z2698 u120 120),Z4044⟩,⟨Z968,(R u37 Z1912 37),(R u121 Z2944 121),Z4140⟩,⟨(R u85 Z1156 85),Z2112,Z3242,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,(R u111 Z2207 111),Z3326⟩,⟨Z403,(R u14 Z1519 14),(R u121 (R u114 Z2516 114) 121),Z3911⟩,⟨(R (R u14 Z695 14) u142 142),Z1799,Z2806,Z4082⟩,⟨(R u92 Z1029 92),(R u101 Z1985 101),(R u121 Z3040 121),(R u92 Z1029 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1274 121),(R u14 Z2336 14),Z3501⟩,⟨Z469,(R u79 Z1595 79),Z2625,Z4004⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1844 u44 44) u164 164),(R u56 Z2869 56),Z4104⟩,⟨(R u85 Z1073 85),Z2026,(R u121 Z3137 121),(R u85 Z1073 85)⟩⟩,⟨⟨Z141,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2367,Z3641⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 (R u1 Z1677 1) 37),Z2656,Z4029⟩,⟨Z930,(R u101 Z1891 101),(R u121 Z2932 121),Z4124⟩,⟨(R u85 Z1110 85),Z2064,Z3207,(R u85 Z1110 85)⟩⟩,⟨⟨Z183,(R u21 Z1449 21),(R u111 Z2425 111),Z3817⟩,⟨Z558,Z1753,(R u37 (R u21 Z2719 21) 37),Z4049⟩,⟨Z980,(R u101 Z1934 101),(R u121 Z2975 121),Z4152⟩,⟨(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3291,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1187 32),(R Z2164 u108 108),(R (R Z3314 u96 96) u120 120)⟩,⟨Z289,(R u32 Z1501 32),Z2435,Z3868⟩,⟨(R (R u76 Z613 76) u108 108),Z1765,(R u101 (R u85 Z2746 85) 101),Z4055⟩,⟨Z989,(R u101 Z1939 101),(R u121 (R u114 Z2980 114) 121),Z4159⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1234 u96 96) u120 120),(R u111 (R u101 Z2304 101) 111),Z3359⟩,⟨(R u1 Z421 1),Z1553,(R u114 Z2590 114),Z3981⟩,⟨(R u14 Z792 14),Z1811,(R u56 Z2815 56),Z4089⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),(R u92 Z3093 92),(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2343,Z3521⟩,⟨(R u76 Z488 76),(R u32 Z1608 32),Z2641,Z4016⟩,⟨Z897,(R Z1865 u108 108),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4111⟩,⟨(R u21 Z1080 21),Z2033,Z3158,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z163 u12 12),Z1393,(R u111 Z2411 111),Z3663⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 (R u65 Z1704 65) 101),(R u114 Z2675 114),Z4036⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z4131⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),Z3226,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 Z1195 56),Z2168,Z3318⟩,⟨(R u79 Z343 79),(R u32 Z1511 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨(R (R Z669 u69 69) u78 78),Z1774,(R u56 Z2769 56),Z4060⟩,⟨Z1001,Z1958,(R u121 Z3027 121),Z4166⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),(R u111 (R u101 Z2317 101) 111),Z3445⟩,⟨(R u65 Z446 65),(R u32 Z1560 32),Z2594,Z3986⟩,⟨(R u79 (R u76 Z810 76) 79),Z1818,Z2850,Z4097⟩,⟨(R u85 Z1061 85),Z2016,(R u57 Z3106 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1325 92),(R u14 Z2347 14),Z3557⟩,⟨(R u76 Z500 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2645,Z4021⟩,⟨Z921,(R Z1870 u108 108),(R u57 Z2925 57),Z4115⟩,⟨(R u85 Z1103 85),Z2048,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u92 (R u76 Z1430 76) 92),(R u111 (R u79 Z2415 79) 111),Z3690⟩,⟨(R u76 Z547 76),Z1730,Z2683,Z4040⟩,⟨Z957,(R u37 Z1908 37),(R u121 Z2941 121),Z4136⟩,⟨(R u21 Z1143 21),(R u121 Z2102 121),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u32 Z1200 32) 56),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3322⟩,⟨Z400,(R u32 Z1515 32),(R Z2487 u108 108),Z3907⟩,⟨(R u14 Z687 14),Z1796,(R u114 Z2798 114),Z4079⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1971 37),(R u121 Z3037 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1265 121),Z2332,Z3496⟩,⟨Z455,(R Z1579 u15 15),(R (R Z2616 u59 59) u179 179),Z3996⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1839 u44 44) u164 164),(R Z2856 u120 120),Z4101⟩,⟨(R u85 Z1066 85),Z2022,(R u57 Z3118 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1353,Z2358,Z3632⟩,⟨Z512,Z1659,(R u56 Z2653 56),Z4025⟩,⟨(R u114 Z927 114),(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4121⟩,⟨(R u85 Z1107 85),(R Z2058 u120 120),Z3199,(R u85 Z1107 85)⟩⟩,⟨⟨Z180,(R u92 (R u76 Z1440 76) 92),(R u111 Z2420 111),Z3773⟩,⟨(R u79 Z555 79),(R u114 Z1750 114),Z2700,Z4045⟩,⟨Z969,(R u37 Z1913 37),(R u121 Z2945 121),Z4148⟩,⟨(R u85 Z1157 85),Z2117,(R u111 Z3245 111),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨Z35,Z1220,(R Z2220 u108 108),Z3327⟩,⟨Z404,Z1533,(R u114 Z2579 114),Z3913⟩,⟨(R u111 (R u79 Z765 79) 111),Z1800,(R u56 Z2811 56),Z4083⟩,⟨(R u92 Z1035 92),(R u111 (R u101 Z1986 101) 111),(R u121 Z3041 121),(R u92 Z1035 92)⟩⟩,⟨⟨Z87,(R u121 Z1277 121),(R u14 Z2339 14),Z3505⟩,⟨(R u14 Z476 14),(R u79 Z1596 79),Z2626,Z4008⟩,⟨(R u85 (R u65 Z873 65) 85),Z1845,(R u56 Z2872 56),Z4105⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 Z2028 56),(R u121 Z3138 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z151,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3642⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1678 1) 37),(R u56 Z2664 56),Z4031⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2933 121),Z4126⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),Z3208,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u21 Z1452 21),(R u111 (R u79 Z2426 79) 111),Z3823⟩,⟨(R u92 (R u76 Z594 76) 92),(R u114 Z1754 114),(R u37 (R u21 Z2720 21) 37),Z4051⟩,⟨Z981,(R u101 Z1935 101),(R u121 Z2976 121),Z4153⟩,⟨(R u85 Z1170 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1189 56),(R Z2165 u108 108),(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R Z298 u69 69) u78 78),(R u32 (R u14 Z1503 14) 32),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3871⟩,⟨(R (R Z644 u5 5) u15 15),Z1770,Z2753,Z4056⟩,⟨Z990,(R u101 Z1940 101),(R u121 (R u114 Z2981 114) 121),Z4160⟩⟩,⟨⟨(R u1 Z44 1),Z1235,(R u101 Z2310 101),Z3424⟩,⟨(R u65 Z434 65),(R u32 Z1554 32),(R u114 Z2591 114),Z3982⟩,⟨(R u32 (R u14 Z793 14) 32),Z1813,Z2823,Z4090⟩,⟨(R u21 Z1050 21),(R u111 (R u101 Z1998 101) 111),(R u92 Z3096 92),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3522⟩,⟨(R u76 Z489 76),(R u32 Z1620 32),Z2642,Z4017⟩,⟨Z900,(R Z1866 u108 108),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4112⟩,⟨(R u21 Z1081 21),Z2042,Z3168,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u92 Z1422 92),(R u111 (R u79 Z2412 79) 111),Z3665⟩,⟨(R u79 (R u76 Z544 76) 79),Z1712,(R u114 Z2676 114),Z4037⟩,⟨Z946,Z1905,(R u121 Z2938 121),Z4132⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1196 32),(R Z2169 u108 108),Z3319⟩,⟨(R u79 Z346 79),(R u32 (R u14 Z1512 14) 32),(R u111 Z2464 111),Z3902⟩,⟨(R u14 Z674 14),Z1782,(R Z2778 u50 50),Z4062⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1959 37),(R u121 Z3028 121),Z4167⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1248 57),(R u101 Z2320 101),Z3488⟩,⟨(R u65 Z447 65),(R u32 Z1562 32),Z2606,Z3991⟩,⟨(R u76 Z821 76),Z1819,Z2851,Z4098⟩,⟨(R u85 Z1062 85),(R u56 Z2017 56),(R u57 Z3111 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1339,(R u14 Z2348 14),Z3606⟩,⟨(R u76 Z501 76),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2646,Z4022⟩,⟨(R u114 Z922 114),(R u37 Z1873 37),(R u57 Z2926 57),Z4117⟩,⟨(R u85 Z1104 85),Z2050,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u92 (R u76 Z1434 76) 92),(R u111 Z2416 111),Z3694⟩,⟨(R u76 Z548 76),(R Z1735 u50 50),(R u114 Z2687 114),Z4041⟩,⟨Z959,(R u37 Z1910 37),(R u121 Z2942 121),Z4138⟩,⟨(R u21 Z1144 21),(R u121 Z2106 121),Z3239,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1201 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3323⟩,⟨Z401,(R u32 (R u14 Z1516 14) 32),Z2488,Z3908⟩,⟨(R u14 Z690 14),Z1797,Z2799,Z4080⟩,⟨(R u92 Z1020 92),(R u37 Z1974 37),(R u121 Z3038 121),(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),(R u14 Z2333 14),Z3498⟩,⟨Z459,(R u79 Z1591 79),(R (R Z2618 u59 59) u179 179),Z3998⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1842 u44 44) u164 164),(R u56 Z2862 56),Z4102⟩,⟨(R u85 Z1068 85),(R u56 Z2023 56),Z3129,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1355,Z2361,Z3635⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),(R u56 Z2654 56),Z4027⟩,⟨(R u114 Z928 114),(R u101 Z1889 101),(R u121 Z2930 121),Z4122⟩,⟨(R u85 Z1108 85),(R Z2060 u120 120),Z3205,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R u92 Z1442 92) u96 96),(R u111 (R u79 Z2421 79) 111),Z3774⟩,⟨(R u79 Z556 79),Z1751,(R u37 (R u21 Z2710 21) 37),Z4047⟩,⟨Z971,(R u101 Z1932 101),(R u121 Z2973 121),Z4149⟩,⟨(R u85 Z1166 85),Z2135,(R u111 Z3251 111),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1230 u96 96) u120 120),(R u37 Z2281 37),Z3328⟩,⟨Z406,Z1544,(R u114 Z2586 114),Z3915⟩,⟨(R u79 Z771 79),Z1801,(R u56 Z2812 56),Z4084⟩,⟨Z1038,(R u101 Z1987 101),Z3052,Z1038⟩⟩,⟨⟨Z88,(R u121 Z1280 121),Z2340,Z3506⟩,⟨(R u14 Z477 14),Z1597,Z2627,Z4011⟩,⟨(R u85 (R u65 Z875 65) 85),Z1848,(R u56 Z2875 56),Z4107⟩,⟨Z1076,Z2029,(R u121 Z3143 121),Z1076⟩⟩,⟨⟨Z157,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2372,Z3649⟩,⟨(R u79 (R u76 Z539 76) 79),(R u101 (R u65 Z1692 65) 101),(R u56 Z2665 56),Z4032⟩,⟨Z941,(R u101 Z1895 101),(R u121 Z2934 121),Z4127⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),Z3209,(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u85 Z1475 85),(R u111 (R u79 Z2427 79) 111),Z3854⟩,⟨(R u92 (R u76 Z599 76) 92),(R u114 Z1755 114),(R u101 (R u85 Z2736 85) 101),Z4052⟩,⟨Z982,(R u101 Z1936 101),(R u121 (R u114 Z2977 114) 121),Z4156⟩,⟨(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3296,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 (R u32 Z1191 32) 56),(R Z2166 u108 108),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u79 Z331 79),(R u32 Z1504 32),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3899⟩,⟨(R u79 Z656 79),Z1772,(R u56 Z2767 56),Z4058⟩,⟨Z992,(R u101 Z1941 101),(R u121 Z2982 121),Z4161⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1239 57),(R u111 (R u101 Z2313 101) 111),Z3427⟩,⟨(R u65 Z440 65),(R u32 Z1557 32),(R u114 Z2592 114),Z3983⟩,⟨(R u32 Z797 32),Z1814,Z2824,Z4092⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R Z3099 u108 108),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2345 14),Z3524⟩,⟨Z495,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2643,Z4018⟩,⟨(R Z906 u50 50),(R Z1868 u108 108),(R u57 Z2923 57),Z4113⟩,⟨(R u21 Z1083 21),Z2044,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1083 21)⟩⟩,⟨⟨Z173,(R u92 (R u76 Z1423 76) 92),(R u111 Z2413 111),Z3668⟩,⟨(R u79 (R u76 Z545 76) 79),Z1723,(R u114 Z2677 114),Z4038⟩,⟨Z954,(R u37 Z1906 37),(R u121 Z2939 121),Z4134⟩,⟨(R u21 Z1141 21),(R u121 Z2096 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1197 32) 56),Z2170,Z3320⟩,⟨Z371,(R u32 Z1513 32),(R u111 Z2469 111),Z3904⟩,⟨(R u14 Z683 14),Z1785,(R u114 Z2796 114),Z4063⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1961 37),(R u121 Z3029 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1251 57),Z2329,Z3491⟩,⟨(R u65 Z449 65),Z1566,Z2613,Z3992⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R Z2853 u120 120),Z4099⟩,⟨(R u85 Z1064 85),(R u56 Z2019 56),(R u57 Z3112 57),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1341,(R u14 Z2349 14),Z3610⟩,⟨Z505,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2647,Z4023⟩,⟨(R u114 Z924 114),(R u37 Z1875 37),(R u57 Z2927 57),Z4118⟩,⟨(R u85 Z1105 85),Z2052,Z3192,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u92 Z1435 92),(R u111 (R u79 Z2417 79) 111),Z3756⟩,⟨(R u79 Z550 79),(R Z1737 u50 50),(R u114 Z2689 114),Z4043⟩,⟨Z962,(R u37 Z1911 37),(R u121 Z2943 121),Z4139⟩,⟨(R Z1154 u151 151),(R u121 Z2109 121),(R u111 Z3240 111),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1202 32) 56),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3325⟩,⟨Z402,Z1518,(R Z2511 u50 50),Z3909⟩,⟨(R u14 Z691 14),Z1798,(R Z2803 u120 120),Z4081⟩,⟨(R u92 Z1023 92),(R (R Z1983 u47 47) u167 167),(R u121 Z3039 121),(R u92 Z1023 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),Z2335,Z3500⟩,⟨(R u14 Z465 14),Z1592,(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1843 u44 44) u164 164),(R u56 Z2863 56),Z4103⟩,⟨(R u85 Z1069 85),(R u56 Z2025 56),(R u121 Z3132 121),(R u85 Z1069 85)⟩⟩,⟨⟨Z139,Z1358,Z2366,Z3639⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2655,Z4028⟩,⟨(R u114 Z929 114),(R u101 Z1890 101),(R u121 Z2931 121),Z4123⟩,⟨(R u85 Z1109 85),(R Z2061 u120 120),Z3206,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1447,(R u111 (R u79 Z2424 79) 111),Z3816⟩,⟨(R u79 Z557 79),(R u114 Z1752 114),(R u37 (R u21 Z2716 21) 37),Z4048⟩,⟨Z972,(R u101 Z1933 101),(R u121 (R u114 Z2974 114) 121),Z4151⟩,⟨(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3259,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1232 u96 96) u120 120),(R u37 Z2284 37),Z3351⟩,⟨(R u1 Z408 1),(R (R Z1547 u78 78) u96 96),(R u114 Z2588 114),Z3916⟩,⟨Z777,Z1808,(R u56 Z2813 56),Z4085⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),(R u92 Z3087 92),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1282,Z2341,Z3517⟩,⟨(R u14 Z478 14),(R u79 Z1598 79),Z2630,Z4012⟩,⟨Z883,Z1850,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4108⟩,⟨(R u21 Z1077 21),(R u56 Z2030 56),(R u121 Z3144 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z160,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3651⟩,⟨(R u76 Z541 76),(R u101 (R u65 Z1698 65) 101),(R u56 Z2666 56),Z4033⟩,⟨Z943,(R u101 Z1898 101),(R u121 Z2935 121),Z4128⟩,⟨(R u21 Z1130 21),(R u57 Z2074 57),Z3210,(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z187 76),Z1496,(R u111 (R u79 Z2428 79) 111),Z3865⟩,⟨(R u92 (R u76 Z603 76) 92),(R u114 Z1758 114),(R u101 (R u85 Z2742 85) 101),Z4053⟩,⟨Z983,(R u101 Z1937 101),(R u121 Z2978 121),Z4157⟩,⟨Z1180,Z2150,Z3302,Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
