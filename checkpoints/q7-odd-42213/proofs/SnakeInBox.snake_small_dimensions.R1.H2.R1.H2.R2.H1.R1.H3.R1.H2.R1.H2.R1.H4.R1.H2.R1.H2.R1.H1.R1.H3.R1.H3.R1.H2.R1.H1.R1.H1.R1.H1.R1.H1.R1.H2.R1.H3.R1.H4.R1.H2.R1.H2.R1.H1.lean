import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255651) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 1486246157188972620) (lf 140203773452463)) (node (node (lf 2751537157) (lf 1597547) (lf 2751537157) (lf 2751537157)) (lf 15906349229) (lf 132505178579089) (lf 8389615707)) (node (lf 46730922074117) (lf 33538661834789) (lf 68725987057755) (lf 3227925)) (node (lf 14832328853) (lf 1564735) (lf 495453140528414758) (lf 3244381))) (node (node (node (lf 1089541) (lf 16107044899) (lf 1089541) (lf 1089541)) (lf 468396903785332744) (lf 7315497029) (lf 132507192107185)) (node (node (lf 1207006484530044932) (lf 15435874390) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040468655) (lf 51132995624981) (lf 68727664902204)) (node (lf 117108257235077) (lf 34638307581975) (lf 15101305037) (lf 3227941)) (node (lf 104463940632718) (lf 12819292335) (lf 62129454243881) (lf 3162479))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 876589) (lf 7449747535) (lf 2056439)) (node (node (lf 13892968591) (lf 131956831289446) (lf 13892968591) (lf 13892968591)) (lf 11216124826914795126800) (lf 52232641470535) (lf 17114800353)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 1843297) (lf 3178801)) (node (lf 1466531) (lf 14295867589) (lf 136905372803241) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 17047126068) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 1712209) (lf 16980549813)) (node (node (lf 5570207763) (lf 17047683192) (lf 5570207763) (lf 5570207763)) (lf 16174686353) (lf 1794139) (lf 3187075)) (node (lf 17593863946248) (lf 1423171021246464044) (lf 15906709701) (lf 3195205)) (node (lf 12148056197) (lf 127007486173319) (lf 16980517101) (lf 100065759117336)))) (node (node (node (node (lf 286739) (lf 14227767331) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 1925325) (lf 9372026984762365821102)) (node (node (lf 2751668233) (lf 16913031292) (lf 2751668233) (lf 2751668233)) (lf 3288719399) (lf 1080987069898653840) (lf 17114833147)) (node (lf 10182981044251920580612) (lf 32988906012708) (lf 68725987057741) (lf 3211543)) (node (lf 14832279693) (lf 12819325111) (lf 135805324288167) (lf 3277151))) (node (node (node (lf 1409392645) (lf 16912449571) (lf 1409392645) (lf 1409392645)) (lf 92919941079177) (lf 15906513101) (lf 1007715)) (node (node (lf 11610988677) (lf 16643981398) (lf 11610988677) (lf 11610988677)) (lf 12819226767) (lf 46734747664404) (lf 9335178535360133824700)) (node (lf 14295670933) (lf 34088551759894) (lf 9298167940976811344076) (lf 3162407)) (node (lf 122058542596238) (lf 1564861) (lf 8121098345) (lf 3285391))) (node (node (node (lf 1543577607) (lf 17047027752) (lf 1543577607) (lf 1543577607)) (lf 876603) (lf 6375989263) (lf 2056419)) (node (node (lf 2951623176328392572936) (lf 16107044971) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879702673) (lf 51682885648454) (lf 2089185)) (node (lf 12282175639) (lf 4228341787) (lf 53332555735073) (lf 3309875)) (node (lf 29139809902597) (lf 954875284410613892) (lf 909419) (lf 9664380944))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 6510223437) (lf 17114800375)) (node (lf 14161191059) (lf 3959857203) (lf 6376087635) (lf 3252619)) (node (lf 84122707067016) (lf 12685107381) (lf 1099008067021586628) (lf 3342661)) (node (lf 25841275035655) (lf 5436399625) (lf 16980484269) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 1794243) (lf 62129856946225)) (node (node (lf 92919001325703) (lf 126458065109076) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 5704933395) (lf 17114816699)) (node (lf 117108257235091) (lf 846776247694688404) (lf 12839492372788973043788) (lf 3326235)) (node (lf 120958896783508) (lf 1564855) (lf 9076870068535266394278) (lf 3195235))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 13758931085) (lf 811059)) (node (node (lf 1171471) (lf 15033262176) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 121510599237829) (lf 17114718399)) (node (lf 47830433718291) (lf 135801968320663) (lf 1576312652513886286) (lf 3309863)) (node (lf 158336117121040) (lf 1614019) (lf 16175145191) (lf 3187075))) (node (node (node (lf 4764917767) (lf 12080300084) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 14027448463) (lf 1859763)) (node (node (lf 792713258540826760) (lf 16912449643) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318390276241) (lf 136904298930389) (lf 2072817)) (node (lf 819738705199775878) (lf 12819325083) (lf 53332488618016) (lf 3162431)) (node (lf 99517413531813) (lf 5302181895) (lf 1958123) (lf 131951059927056))) (node (node (node (lf 22541666164743) (lf 131953610063926) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 7584096337) (lf 17114783927)) (node (lf 12013756563) (lf 92484965266054652776169490) (lf 16846135515) (lf 3326211)) (node (lf 118757524684936) (lf 1548469) (lf 1099008066618687652) (lf 3195211)) (node (lf 56627600613383) (lf 57179302821896) (lf 62129856897103) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 876579) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 5436448837) (lf 4169459615997977296944)) (node (node (lf 92919001391241) (lf 136353669906516) (lf 92919001391241) (lf 92919001391241)) (lf 4058562945784431820814) (lf 14698586323) (lf 68727732019261)) (node (lf 10268876933) (lf 9002857884217955877012) (lf 16980353243) (lf 3293473)) (node (lf 12819062935) (lf 2089151) (lf 9076870067985174806694) (lf 3178861))) (node (node (node (lf 10000375941) (lf 11274993704) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 2056437)) (node (node (lf 11745239183) (lf 138553498501216) (lf 11745239183) (lf 11745239183)) (lf 26941055115281) (lf 9003002018649834406036) (lf 17114833137)) (node (lf 47832446984211) (lf 1107986125593821334) (lf 17114603743) (lf 3244331)) (node (lf 417827) (lf 1613893) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 16040845519) (lf 16712114389)) (node (node (lf 936845489248239752) (lf 136355548954736) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030833297) (lf 136354476007636) (lf 2040033)) (node (lf 18143619768329) (lf 9224227824150620029082) (lf 1859683) (lf 3309887)) (node (lf 12148088997) (lf 56630687948871) (lf 68727060930637) (lf 10200834072))) (node (node (node (lf 22541129293829) (lf 14228676692) (lf 22541129293829) (lf 22541129293829)) (lf 12684992677) (lf 101553901350691461298487312) (lf 16712114393)) (node (lf 29138736029715) (lf 12550856883) (lf 14698569883) (lf 3293453)) (node (lf 1532059) (lf 12685058221) (lf 61029808365607) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 745549) (lf 140203907735783) (lf 11274616867))))) (node (node (node (node (node (lf 155653) (lf 12215148598) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 1695949) (lf 131407143362735)) (node (node (lf 22541666230281) (lf 1925315) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 1080987069898670284) (lf 8389615675)) (node (lf 46732801155093) (lf 33538661834773) (lf 68725718605909) (lf 3277077)) (node (lf 12684845197) (lf 174826577150006) (lf 468430992672604198) (lf 3277149))) (node (node (node (lf 1409359877) (lf 16107462768) (lf 1409359877) (lf 1409359877)) (lf 468400752277372936) (lf 7315628109) (lf 16175194345)) (node (node (lf 9731940485) (lf 876630) (lf 9731940485) (lf 9731940485)) (lf 12819226791) (lf 51132995510293) (lf 68727664771132)) (node (lf 117110136316053) (lf 34088551858214) (lf 14832804045) (lf 3260709)) (node (lf 122056126677134) (lf 140200551833775) (lf 8121032807) (lf 3211631))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 385059) (lf 6375989319) (lf 2023651)) (node (node (lf 927837190414786694) (lf 136354877866086) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 52232641470487) (lf 2089209)) (node (lf 10268893331) (lf 4094124083) (lf 53332690051153) (lf 3211569)) (node (lf 1859747) (lf 117111747289221) (lf 1117024664621465768) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 6510223439) (lf 2007253)) (node (node (lf 3422740499) (lf 17047715964) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 6376104027) (lf 3195139)) (node (lf 17593863929864) (lf 1423205656064114732) (lf 15906709669) (lf 3227973)) (node (lf 6641602578041397330052) (lf 113263053914246) (lf 16175177933) (lf 13087473688)))) (node (node (node (node (lf 1161947396767268868) (lf 14228414548) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127005338427527) (lf 1695939) (lf 9372022478413690945710)) (node (node (lf 79790579942186610048679940) (lf 2080963) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 1728595) (lf 16980599003)) (node (lf 10182981059645083369476) (lf 32988906012692) (lf 68725718556749) (lf 3277079)) (node (lf 14832607373) (lf 1564859) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 14027432077) (lf 1007699)) (node (node (lf 13758472325) (lf 16912449622) (lf 13758472325) (lf 13758472325)) (lf 16040583343) (lf 50583239688212) (lf 17114816735)) (node (lf 117110136283269) (lf 105015642841255) (lf 1826911) (lf 3211559)) (node (lf 53328528744465) (lf 1564849) (lf 66528037642281) (lf 3309935))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 14027448519) (lf 2056403)) (node (node (lf 2951695233922430500872) (lf 16108052592) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16174686383) (lf 51682885648406) (lf 16980582641)) (node (lf 100615582834823) (lf 8254906427) (lf 53332622934096) (lf 3178813)) (node (lf 29140078338053) (lf 1630279) (lf 876643) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 7583965261) (lf 16712130791)) (node (lf 10403111059) (lf 3557187603) (lf 8255168603) (lf 3260675)) (node (lf 972861642219094152) (lf 139100906021045) (lf 1099008067021586596) (lf 3227975)) (node (lf 56628003282983) (lf 5436383241) (lf 15906480301) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 1925339) (lf 62129722499121)) (node (node (lf 84122371432581) (lf 14227955796) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 6107619411) (lf 9372081034554964132026)) (node (lf 12147925139) (lf 1098981675319574692) (lf 123709890978005) (lf 3178785)) (node (lf 120958896783500) (lf 17114325175) (lf 8781695141208057757862) (lf 3228003))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957412) (lf 15906611405) (lf 679987)) (node (node (lf 1216014783430647814) (lf 15772418144) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26941189333009) (lf 119311307415701) (lf 140204578824383)) (node (lf 30238247673863) (lf 855784546461073558) (lf 1576312102422495310) (lf 3326247)) (node (lf 1335331) (lf 1630403) (lf 16712016103) (lf 3219847))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 14966972615) (lf 1728691)) (node (node (lf 936828446616682632) (lf 16913358972) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030833321) (lf 123709622493337) (lf 2072801)) (node (lf 1253401) (lf 16845889723) (lf 15101321433) (lf 3211583)) (node (lf 95119098552453) (lf 6912925767) (lf 1925347) (lf 136349106503696))) (node (node (node (lf 1677795335) (lf 136351656640566) (lf 1677795335) (lf 1677795335)) (lf 12685025453) (lf 6510223377) (lf 16577781943)) (node (lf 14161240211) (lf 12282405043) (lf 14832853147) (lf 3350935)) (node (lf 118757524668552) (lf 16980091061) (lf 1099008067021340836) (lf 3244363)) (node (lf 56628540203047) (lf 57179973926920) (lf 62129856897071) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 1925155) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 6241787981) (lf 508967238012370992)) (node (node (lf 684626317392527492) (lf 138552693194836) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702695) (lf 14295916691) (lf 68727731888189)) (node (lf 12147957909) (lf 1098981675319459988) (lf 123709890928845) (lf 3326241)) (node (lf 14966546583) (lf 12819325111) (lf 1908841) (lf 3244397))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 1695823) (lf 2007267)) (node (node (lf 13892722831) (lf 17047486560) (lf 13892722831) (lf 13892722831)) (lf 62125695672361) (lf 9002984002601856041108) (lf 17114833121)) (node (lf 47832446984199) (lf 1107989974220062870) (lf 17114587355) (lf 3260715)) (node (lf 811043) (lf 5704884293) (lf 16712081641) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 131953475846196) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 14966972559) (lf 16712114357)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 123159866671256) (lf 1974497)) (node (lf 18143619751945) (lf 1548349) (lf 1594332549051342882) (lf 3326271)) (node (lf 11342749829) (lf 47834057990151) (lf 68727060930605) (lf 10939990040))) (node (node (node (lf 1140924421) (lf 1597526) (lf 1140924421) (lf 1140924421)) (lf 11611185293) (lf 123709085573265) (lf 16712016089)) (node (lf 46730922074131) (lf 12282388627) (lf 9224371956933029675162) (lf 3211535)) (node (lf 1794203) (lf 139100905971885) (lf 56631493189671) (lf 3211601)) (node (lf 88859811120685952352403462) (lf 876621) (lf 132507192058063) (lf 11275624488))))) (node (node (node (node (node (lf 286725) (lf 1597475) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 1679555) (lf 140203773255855)) (node (node (lf 1677860873) (lf 16107724912) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 1008921229322190992) (lf 8255135803)) (node (lf 46732801122309) (lf 29140480991253) (lf 53332555767885) (lf 3326229)) (node (lf 14832328845) (lf 174826577149998) (lf 495453140528185382) (lf 3342685))) (node (node (node (lf 2483101701) (lf 16643981347) (lf 2483101701) (lf 2483101701)) (lf 468400752277356552) (lf 14027432133) (lf 16175145137)) (node (node (lf 11611021453) (lf 1925206) (lf 11611021453) (lf 11611021453)) (lf 11745419407) (lf 50583239802948) (lf 563017030879117372)) (node (lf 12147925125) (lf 34088551858198) (lf 16980353237) (lf 3309861)) (node (lf 122058542629014) (lf 17114325175) (lf 66527500754985) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 7449731143) (lf 2023635)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 47834326425623) (lf 17114734817)) (node (lf 100615582834835) (lf 8254890043) (lf 53332690051105) (lf 3244337)) (node (lf 1351717) (lf 13758931077) (lf 1925227) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 116560447045686) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 7583965263) (lf 2007221)) (node (lf 3025491222364862709779) (lf 1466419) (lf 6241869907) (lf 3219847)) (node (lf 84122774184073) (lf 12685107381) (lf 15637979301) (lf 3260741)) (node (lf 1368103) (lf 5436399685) (lf 16175177901) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 704547) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 1794255) (lf 1974385)) (node (node (lf 84122371432583) (lf 14227783764) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 5839167571) (lf 16980598971)) (node (lf 10268876947) (lf 29140413874196) (lf 12839366271999406669900) (lf 3293463)) (node (lf 103364428988556) (lf 17114325179) (lf 127008828350631) (lf 3342687))) (node (node (node (lf 4630683653) (lf 2080803) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 14832738501) (lf 1007667)) (node (node (lf 13758734477) (lf 2080854) (lf 13758734477) (lf 13758734477)) (lf 16040452239) (lf 119311307530389) (lf 17114816703)) (node (lf 1237015) (lf 100617327796375) (lf 53332690034775) (lf 3227943)) (node (lf 158331889188880) (lf 1548465) (lf 7584161833) (lf 3342703))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 14966989007) (lf 2056371)) (node (node (lf 97316511015053) (lf 16643981419) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849681) (lf 47834259308566) (lf 2072825)) (node (lf 12282159251) (lf 12819341499) (lf 53332622934048) (lf 3244349)) (node (lf 10773096719422698307588) (lf 5839118407) (lf 1007723) (lf 126453501706256))) (node (node (node (lf 22541129293831) (lf 12214689846) (lf 22541129293831) (lf 22541129293831)) (lf 7315234853) (lf 62128917192781) (lf 16712130743)) (node (lf 12013723795) (lf 3959873587) (lf 6376087579) (lf 3293443)) (node (lf 118757524684948) (lf 16980091067) (lf 1062977070576468132) (lf 3342663)) (node (lf 30239321546759) (lf 57179973926980) (lf 9298240007368015970476) (lf 10201423896)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1053962173398220994) (lf 508967238281003088)) (node (node (lf 92918464454789) (lf 15772319828) (lf 92918464454789) (lf 92918464454789)) (lf 4228243471) (lf 5839151123) (lf 2072701)) (node (lf 14295408787) (lf 1098981675319574676) (lf 15101305051) (lf 3211553)) (node (lf 120958896734348) (lf 1564847) (lf 9076843046387410583718) (lf 3309923))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 14832738445) (lf 67076786634802)) (node (node (lf 9731956871) (lf 131956428636256) (lf 9731956871) (lf 9731956871)) (lf 62125695688745) (lf 9003002018649834406084) (lf 9408965512754617893054)) (node (lf 47830433718279) (lf 1107989974220161190) (lf 15101321435) (lf 3162411)) (node (lf 303139) (lf 1728707) (lf 15638257833) (lf 3309947))) (node (node (node (lf 9597689991) (lf 126455917625396) (lf 9597689991) (lf 9597689991)) (lf 1433763) (lf 16040714439) (lf 9224480056518695862450)) (node (node (lf 936845489248256140) (lf 2080875) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879686289) (lf 136903762026649) (lf 16712081633)) (node (lf 18143619768341) (lf 12550824091) (lf 15101305049) (lf 3244351)) (node (lf 11611218085) (lf 5839052807) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 2751537159) (lf 138550679928886) (lf 2751537159) (lf 2751537159)) (lf 11879686285) (lf 7583965201) (lf 2039929)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 16846151899) (lf 3211529)) (node (lf 155037179789339) (lf 1548461) (lf 1892455) (lf 3260747)) (node (lf 56628540137479) (lf 57179973910536) (lf 13503521126143666798638) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 7315529805) (lf 508966138500743216)) (node (node (lf 756683911430455428) (lf 17047388244) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 981901281160872082) (lf 68726792364093)) (node (lf 14295441557) (lf 1499191) (lf 139103322218709) (lf 3178789)) (node (lf 12819062927) (lf 140200551866551) (lf 66528037642343) (lf 3309933))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 5436465223) (lf 2007251)) (node (node (lf 11745222791) (lf 15435915366) (lf 11745222791) (lf 11745222791)) (lf 62125695639569) (lf 9003002017000365523092) (lf 2089213)) (node (lf 10256632912558071889926) (lf 9076653868811560468630) (lf 17114587343) (lf 3309867)) (node (lf 1351843) (lf 5704818693) (lf 16175145129) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 136351522422836) (lf 10134610055) (lf 10134610055)) (lf 1925307) (lf 16040714383) (lf 2072821)) (node (node (lf 1543675923) (lf 17047617648) (lf 1543675923) (lf 1543675923)) (lf 16174686377) (lf 136354006204568) (lf 1144052860462170336)) (node (lf 17593863946260) (lf 68723570860085) (lf 1892579) (lf 3350935)) (node (lf 12148121765) (lf 56630687883271) (lf 13429734148749316948012) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 132505178595473) (lf 1121531563521933528)) (node (lf 46732801122323) (lf 6863008549520194945170) (lf 1810525) (lf 3293455)) (node (lf 14698111123) (lf 16980091061) (lf 61029808136231) (lf 3162451)) (node (lf 100617059377319) (lf 745551) (lf 132507192058031) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 1794253) (lf 8855513644349823500462)) (node (node (lf 2751602697) (lf 16644595832) (lf 2751602697) (lf 2751602697)) (lf 1433647) (lf 1080987069898670224) (lf 13946297033705294348346)) (node (lf 10182836929063844724740) (lf 33538661720085) (lf 68725987057749) (lf 3162391)) (node (lf 14832607387) (lf 174826577117230) (lf 131407277777063) (lf 3211615))) (node (node (node (lf 4630585349) (lf 16644333688) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 13758505101) (lf 16107044950) (lf 13758505101) (lf 13758505101)) (lf 16040452263) (lf 50583239802900) (lf 68726725247036)) (node (lf 14295408773) (lf 30239925518358) (lf 16980353229) (lf 3326245)) (node (lf 122058542629006) (lf 17114325167) (lf 7047274537) (lf 3260783))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 483363) (lf 7449862223) (lf 2023603)) (node (node (lf 26940249612297) (lf 17047535718) (lf 26940249612297) (lf 26940249612297)) (lf 132503030849705) (lf 52232641372183) (lf 2089201)) (node (lf 10268893319) (lf 4228341811) (lf 53332689952801) (lf 3277107)) (node (lf 29140078370853) (lf 14295801989) (lf 893035) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 12214517814) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 62128917192783) (lf 16443416757)) (node (lf 10134659219) (lf 3691421747) (lf 8255152219) (lf 3227907)) (node (lf 119307280507017) (lf 1548475) (lf 15906414757) (lf 3293509)) (node (lf 30239724216359) (lf 4765294601) (lf 16980484301) (lf 10201251864)))) (node (node (node (node (lf 1204357) (lf 1335382) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 1925327) (lf 62129856946257)) (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 6107603027) (lf 17114816731)) (node (lf 99516071190675) (lf 32988905898004) (lf 12839492374438441861196) (lf 3195163)) (node (lf 120956615032972) (lf 12819292335) (lf 9076870068535266394310) (lf 3162467))) (node (node (node (lf 4630814725) (lf 2080931) (lf 4630814725) (lf 4630814725)) (lf 128104984289445) (lf 15906480325) (lf 811091)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 117112149942421) (lf 17114718431)) (node (lf 30238247673875) (lf 105015642742935) (lf 53332690001999) (lf 3260711)) (node (lf 158336117121048) (lf 12752224432) (lf 8121032745) (lf 3252619))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 16040730831) (lf 1859795)) (node (node (lf 97316510998665) (lf 16644923512) (lf 97316510998665) (lf 97316510998665)) (lf 11879686313) (lf 51682885550102) (lf 16980517089)) (node (lf 12282159239) (lf 16845873339) (lf 53332622835744) (lf 3309885)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 1941739) (lf 15771762704))) (node (node (node (lf 1140924423) (lf 15772074038) (lf 1140924423) (lf 1140924423)) (lf 7315365933) (lf 53331750395921) (lf 17114783975)) (node (lf 14161207443) (lf 3691405331) (lf 14967087323) (lf 3318163)) (node (lf 972861642219094152) (lf 12685058221) (lf 1099005867595432100) (lf 3162443)) (node (lf 56628540153895) (lf 43985163288584) (lf 1957999) (lf 15771828248)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 1679437) (lf 508967238281003056)) (node (node (lf 92919001325701) (lf 131955623329876) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 12470404365078758055954) (lf 68727732019293)) (node (lf 117110136283283) (lf 1098977826827436180) (lf 14832853205) (lf 3244321)) (node (lf 10403111055) (lf 17114325167) (lf 9076870068535266164902) (lf 3342691))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 1044928033423917192) (lf 15906480269) (lf 2023669)) (node (node (lf 113809185431687) (lf 136354475212896) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 8117540287063797563540) (lf 17114833145)) (node (lf 47832447000599) (lf 1107989974220161174) (lf 15101321423) (lf 3195179)) (node (lf 319523) (lf 1859779) (lf 132506789404841) (lf 3342715))) (node (node (node (lf 10134560903) (lf 12080472116) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 13893165199) (lf 2040053)) (node (node (lf 936845489248256136) (lf 2081003) (lf 936845489248256136) (lf 936845489248256136)) (lf 16174686381) (lf 136904298930329) (lf 2040049)) (node (lf 13745439023113) (lf 16845856923) (lf 1013431976714764496) (lf 3277119)) (node (lf 99517145063557) (lf 6912794631) (lf 1941613) (lf 17046831120))) (node (node (node (lf 13745036271621) (lf 17047142454) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 62128917192721) (lf 16712130793)) (node (lf 1220629) (lf 12148170899) (lf 14967070875) (lf 3178765)) (node (lf 1269907) (lf 2072765) (lf 61029808365639) (lf 3293515)) (node (lf 88858040197222780681601030) (lf 647245) (lf 13503516619794991923246) (lf 17046896664)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277372964) (lf 6241755205) (lf 16175194349)) (node (node (lf 756688309476966532) (lf 15033172054) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 1744981) (lf 68727664902236)) (node (lf 99516071190661) (lf 30239992635415) (lf 15101305045) (lf 3195173)) (node (lf 14966513807) (lf 17114325179) (lf 7584161895) (lf 3342701))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 6376005711) (lf 2007219)) (node (node (lf 13892706439) (lf 15772467302) (lf 13892706439) (lf 13892706439)) (lf 11215841098488869093392) (lf 9003002018649834291348) (lf 17114800369)) (node (lf 10256777027746147745798) (lf 1531963) (lf 1144037465621479630) (lf 3326251)) (node (lf 1368227) (lf 1459212463857246212) (lf 16712016041) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 16980549845)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 132503030800529) (lf 136354476007576) (lf 3162371)) (node (lf 13745371906056) (lf 68723570810925) (lf 15638225061) (lf 3178821)) (node (lf 11611185285) (lf 12027736550504854511622) (lf 13429788191944845393964) (lf 98966247473176))) (node (node (node (lf 1677795333) (lf 15436636262) (lf 1677795333) (lf 1677795333)) (lf 12684992653) (lf 123709085556881) (lf 2056315)) (node (lf 29138736029701) (lf 1482805) (lf 53332555817045) (lf 3178773)) (node (lf 12684845205) (lf 16980091053) (lf 495453140528414790) (lf 3178845)) (node (lf 96218610196615) (lf 876635) (lf 140203773452495) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1322343c5cd0d0d 0x149435448e587a6 0xccc323833a91cf 0xc4431f831a8667) (w 0xc6e17983368623 0xcee09281d70621 0x632474c48d0995 0x1292475c27904f6)) (q (w 0x97a476c69f0c56 0x2ba1c6c38d072e 0x40c18548ef8862 0xdc418a48f185ce) (w 0x23d61e984ce91e7 0x15b62b6863b0ae5 0xeba2b9c1e70645 0xab4061422b8456))) (q (q (w 0x191c328859091ef 0x23ee09b815c91f3 0xc9247ec08502c1 0x18cc26548ff8c5a) (w 0x12fc31e84b69203 0x12fe32584b8896f 0x129a481c2e70649 0x47c00f4905891a)) (q (w 0x51c00f4907821e 0x18dc18a49098286 0x1cbe3d4872e9217 0x24361c5839504bd) (w 0x238a487c1d9046d 0x1dc2488c6c30d9a 0xe640d049138f66 0x245e24684c8922b)))) (q (q (q (w 0x238248cc59d0c35 0x244448dc8df0d7a 0x247e1d28332923b 0x19c4490c3a5066d) (w 0x1c3e3d9870e9247 0x4fa492c7090279 0xb3c12f413f8e12 0xa541488322924f)) (q (w 0x24a6173830c852b 0x1c32495c6691159 0x48c44e46ef8dde 0x1e2c3bb470d90c2) (w 0x24b612584010e7a 0x45c497c2f70629 0x24ce0e883109263 0x1cfe12586f30e7d))) (q (q (w 0xcca49ac671066d 0x24e61c889378406 0x213a49dc2fb066d 0x12e249ec11b023a) (w 0x97a49fc5250cbe 0x221c00f494184e2 0x12342544887904e 0x25161be83149287)) (q (w 0x97a4a3c1fd0665 0x194c25e4949873a 0x6f40df82369297 0x253e3388338929b) (w 0x242239ec73d0495 0x2512484c80f10f6 0x1a4a4a2c2f30cc2 0x96412b84f50d56))))) (q (q (q (q (w 0x1094214856889eb 0x195c33e46ab8906 0xa8c14d83ae92a3 0x2556361889c92a7) (w 0x14fa4abc11902e5 0x6a40d0845309ee 0x256e173832292b3 0x2c39c87af0dcd)) (q (w 0x1b843af83be92bb 0x17b24afc4010ede 0x25862b4856f04fa 0x17b413b827d0475) (w 0xdee1bd825e92c7 0xdea4b2c5d70c39 0x1b94492437b86d6 0x1ad2372c00b0dc6))) (q (q (w 0x79419349678c9a 0x25ae1e3896092d3 0xc5a4b6c2e70611 0x1b0c3fb496f85e6) (w 0x25ce0bd84fa92e3 0xc524bac5e70ad5 0xdfc12f497786b6 0x1bcc378436d86da)) (q (w 0xe6c13c825e86ff 0xbcc18d8317062a 0x1bce17c86548de3 0x24ba4bcc391066d) (w 0x44c4a2492f8226 0x25f617c825e92f7 0x14ac4bfc4710a95 0x260e238854e9303)))) (q (q (q (w 0xf8a4c2c67f0d45 0x262622989878766 0x97a4c5c4710aa1 0x11c41f9498d8d22) (w 0x2646044898f8b5a 0x4dc4c9c2e7064d 0x265e2d68222932b 0x1b9e37486e70015)) (q (w 0x1542374c6570ad1 0x5e40d249998356 0x26761ad86a29337 0x1a7a4cfc08302c1) (w 0x1e642ee49a18842 0x268e200876f0dc2 0x6fc104897d066d 0x269e1798312934b))) (q (q (w 0x269417c83530ca9 0x26a610481bf04be 0xc5419d82f7003d 0x26b6100825e9357) (w 0x24a24d7c1790325 0xb6c1d749b18206 0x25764ae824a9367 0x269a4dac08907e5)) (q (w 0x11c44cc49b783ba 0x26e6173830a9333 0x92a4ddc47107d9 0x18c419147398e72) (w 0x129c315869e937b 0x270604483f0937f 0x97a3b9c7730801 0x26ac4e1c37906ca)))))) (q (q (q (q (q (w 0x1a3c29d89729357 0x271601f831492e7 0xc524e3c035013d 0x40c18649c984f2) (w 0x3c607882fc9397 0x2a4e6c5e90ad5 0x69236fc6e10dbe 0xe441d746e182ee)) (q (w 0x274609b84cc939f 0xeba4e9c4db0cf9 0x275e15889d586b6 0x24124ecc6c31091) (w 0x277628389db8206 0x26324efc48d13a1 0x141c2a6498d8baa 0x278e29d86b493c3))) (q (q (w 0x26ae0df89ab041d 0x58a4f2c13302c1 0x13f425c49e781fe 0x4dc19349e981ee) (w 0x1334319832693d7 0x15ba4f7c13713db 0x18cc26649f1878e 0x19ac32b89d293e7)) (q (w 0x1ad24e9c58b0a82 0x27de29589f5874a 0x263a4fcc63f066d 0x5dc0c849fb8796) (w 0x27fe4b5801e93fb 0x1a8a500c0a501a9 0x21da501c30b0c5a 0x27bc4564a058d86)))) (q (q (q (w 0x1b0c4b881e50796 0xe444ac4a07940a 0x282407589fe9413 0x6fc2a08391034e) (w 0x103c201858d0b16 0xecc1f1845308ae 0x1b3436186d700ce 0x274e50389d30cb2)) (q (w 0x153a4ffc2d901a9 0xf1c25b4a0788e6 0x94435686929413 0x192c2ea89a9066e) (w 0xbec32a49a98c9a 0x5dc07a4a0b8936 0x126c17d8a0d822a 0x28461cf86b4941f))) (q (q (w 0x34406b80a70905 0x2856079849c9427 0x34a50bc14902d1 0x127432a4a198126) (w 0x287609681689437 0x287e26a86590cf9 0x642510c09901ad 0x3dc0b64a2382f6)) (q (w 0x5dc1958a1a944b 0x26a41d981a312b2 0x1a4c50a86549353 0x25640d1835101e2) (w 0xd5432a40f18766 0xd7c350435186ae 0x4b426643558bb6 0x133409680f086af))))) (q (q (q (q (w 0xbfc34a83cb037e 0x2274456848d11ae 0x5244d440f18a82 0x26a634a85410b1a) (w 0x4b450ac06b02d1 0x115c4d480f09437 0x287c1f1840d08a6 0x19c1d9866b0cae)) (q (w 0x24444e9858d0b16 0x1004489878681e3 0x28c50c458d8a66 0x26a63488a109227) (w 0x68a508c2a50185 0x1b0c0784a1982ee 0x289e283898a81e3 0xe94514c9671245))) (q (q (w 0x28b632d867c9457 0x3c4517c6c310c1 0xdc44a989aa81e3 0xecc03381bf120e) (w 0x270c18a49ab8cb6 0x26ac17982091463 0x103c32d81bf120e 0xecc4e980f107c6)) (q (w 0x78418b40f180ce 0x241e2eb86a687c7 0x265a4d5c2df1441 0x10bc2b549978112) (w 0x135c51649d38ade 0x28b61dc84b69443 0x28ce07886d91175 0x28ca51ac4750c39)))) (q (q (q (w 0x2240af4a338d86 0x28e60a48336946f 0x28ee4e189b704bd 0x133451ec62f0afd) (w 0x290623a83f2947f 0x35a521c0c1034d 0x15742ca4a458172 0x652523c66b0b66)) (q (w 0x180412f4a49814a 0xbcc4e289a69497 0xdcc46989c2938b 0xd9c1ba825e949b) (w 0x29461dc8570949f 0x28ea3b0c7b30ec1 0x28ee19a8389071e 0x294e03280670671))) (q (q (w 0x65252ac4550c11 0x18bc2c14a5784f6 0x296e2ae859094b3 0x5c252ec1ef0b09) (w 0x159425d4a5f80b2 0x298e1e5859894c3 0x5b2532c12d0671 0x12da533c1710066)) (q (w 0x16cc4a84a6989fa 0x11d41fa4a6b8cd6 0xcd2537c08714db 0x29642664a718412) (w 0x29d61c4825e94e7 0xcd253bc17906b1 0xc4253cc6710726 0x15c253dc033006a))))))) (q (q (q (q (q (q (w 0xf4c4534a7d8bae 0x250614e894094ff 0x12ea540c05b0b29 0x16642e14a838246) (w 0x18ec3288312950b 0x2a261dc83f4950f 0x2a2e31d8651062d 0x15c21bfc37f0015)) (q (w 0x21c1fa4a8d84ee 0x237415e87d6951f 0xf8e33283e29523 0x1612549c3d30999) (w 0x2e40d44a9587a6 0x25261d18948952f 0xce254cc2a70669 0xa8e179831b0546))) (q (q (w 0xc6a538c67314e1 0x272418b4a9b8ce6 0x2a762f786b49393 0xf8a54fc34f0ca9) (w 0xa940d44aa1823e 0xc6a551c3a10666 0xa8c3784aa59292 0x2a963388aa48de3)) (q (w 0x2a9e1c986710635 0x225a554c3d307e1 0x342555c7c7057a 0xcd2556c05900be) (w 0xe441994aaf80c6 0xbcc0a489229563 0x2ad632485709567 0x23ba47bc45d11ed)))) (q (q (q (w 0x17c50848ef807a 0xbf60e082fc9423 0x182a349c5d50d25 0x1744303460b8ba2) (w 0x12761da849c8c0f 0x83a1e4c3b10791 0x6fc109420f837e 0x8460df82108427)) (q (w 0x17b2304c5d10c11 0x6f40f145ed8b9e 0x2ade336831a83c7 0x25024b7c65b12dd) (w 0x174452a4941837a 0x2ae608d88f294ab 0x17722efc5c70bbd 0x191c48545dd8b8e))) (q (q (w 0x7de0db81f69217 0x7e20fdc1b703f5 0x6e417841f9836e 0x17d62e485f485e3) (w 0x156a2fbc5c90bed 0x6d40e6455b8b96 0x73e0da81ce839b 0x25d249cc14f1271)) (q (w 0x19744e649758cba 0x28e63368a38939b 0x27e24f8c66313e1 0x199c54149f98cda) (w 0x269633989a49507 0x25aa4b1c5cf12c5 0x1bb4005496b8cc6 0x1b8e371800a8ddb))))) (q (q (q (q (w 0x92a005c6eb0015 0x1cdc12546eb8e6a 0x92e39d824a8e6b 0xbc239bc74705e1) (w 0x1dbc20042f18e92 0x1d1e3b884008e77 0x10023a4c7750801 0x1de4200476f8eee)) (q (w 0x125e3be84968803 0x156a3b8c7930ab5 0x1e442ad47758f2e 0x1de63ca855a8eef) (w 0x1a1a2adc78f0ab5 0x1ed4343477d8f6e 0x1d463d887508d0f 0x1ca2383c7b10e0d))) (q (q (w 0x1ec43d047298f62 0x1bae3d886ea8f1f 0x125a39dc7b10e75 0x1ec42ad44978f62) (w 0x1c7e3d9871e8ab7 0x1cd2371c7b30dc5 0x1ecc3a347358f66 0x1dde3d987768e8f)) (q (w 0x1c82380c7af0e01 0x1ebc39647218f5e 0x1d8e3d787628e5b 0x1dc23b5c7af0ed5) (w 0x1ea439147718f5e 0x1e463d487a68e47 0x2a3b2c7a90ec9 0x1ea4125400b8f52)))) (q (q (q (w 0x1d263d487488497 0x1bf237cc78b0df1 0x1e2c38c46fd8f16 0x1d9e3c587668e33) (w 0x1dba376c78b0dd9 0x1d743ad476f8f16 0x1c9e3ae87268eb7 0x1cca388c75d0e21)) (q (w 0x1d7438247338eba 0x1c6e3ae871a8e0b 0x7a3aec883003d 0xed400f440b8816) (w 0xec61d8801e876b 0x7a3c5c805003d 0xecc00f47939102 0xede1db801e8767))) (q (q (w 0x7a202c405003d 0x20d400f44118822 0x1e5e43c801e8f2b 0x7a3d0c889003d) (w 0x221400f47a79116 0x1ebe43d801e8f53 0x7a3d8c863003d 0x1f8c00f47b390fe)) (q (w 0x1ede43e801e8f6b 0x7a3f1c84d003d 0x7420a401f8f8a 0x1f164038414803b) (w 0x1052009c0130829 0x207c3e240198032 0x1d7640f875c882b 0x1e4a3c5c1b30f15)))))) (q (q (q (q (q (w 0x70c1db4793903a 0x1f1632d89c4876f 0x1de23bac1bb0ee9 0x6ec2ad47798376) (w 0x1dde0dd87768ab7 0x1e523b8c1bb0ee1 0x202c3cb47958ff6 0x1e8641587a08f2f)) (q (w 0x1ea23d3c82f0f4d 0x203c3d747a99046 0x1ec640187b08f5f 0x1ed23d9c8170f65) (w 0x204c3db47b58fb6 0x1f8e3ff87e28f6f 0xcca00fc7bd003d 0x16b453747bd934a))) (q (q (w 0x201653e86a69007 0x72417582e912b9 0x221a403c30f0616 0x233c0098019003a) (w 0x52c0a283b0906b 0x218e3398594909b 0xbdc18b4879840a 0x252449a487b83b2)) (q (w 0x21fe1e9885490fb 0x133c24a83d50dcd 0x75c18b48818996 0x221624d83b09107) (w 0x22262fc85b711f1 0x222e0a581450fc5 0x16424aec5a91469 0x20c11249a5840a)))) (q (q (q (w 0xee425e49c5857a 0x29be01f8312946b 0x97a55dc47107e9 0x1b9a55ec2d50592) (w 0x11b42004abf825e 0x44c3cb4ac188ce 0x2b1617a8a769587 0x172430b4ac78d1a)) (q (w 0x6d410f4ac98b8e 0x2af43e94acb836e 0x177a566c827119e 0xc92567c76f0f3a) (w 0x2b4e0978ad185de 0xe0e1c18245070d 0xe1e1c8839910ed 0x6a256ac6330649))) (q (q (w 0x2c3814ad7816a 0x2b6e0f7858295b3 0x1e9a56ec1ed064d 0x2b7e46b80130032) (w 0x342570c5d70c29 0x2b9605a8ae3814a 0x2b9e2e385c90c29 0x234255fc133157d)) (q (w 0x2ba62e385cd0d42 0x1bac575c74b06c1 0xe4c36e4aed868a 0x1a045604aef875e) (w 0x2bce39d8aea95e3 0xd041c2824b0ead 0x1a7c2e68aec95eb 0x173434f4aed8d4e))))) (q (q (q (q (w 0x2be6176863495ef 0x1c9257dc6830d45 0x1d0257ec1cf0dda 0xc5257fc2c10dd6) (w 0xa241944b0185e6 0xa2c1914b038516 0x2bde2e38af6960b 0x2c1e0db81b50441)) (q (w 0x42a584c2650d4d 0x1442c1410b95b2 0xd2c1c24ad9809e 0x2c3604482209617) (w 0x2c3e3308373134d 0x2c465878aa711c5 0x1b9c3c180fb0a21 0x125a589c7730e92))) (q (q (w 0x125e25084e501c2 0x234458ac6bd11a9 0x1af436888dc962f 0x236c36388e29633) (w 0x118c1f94b1b9632 0x2c7e02183b0963b 0xcf2590c08902c5 0xac1104b238412)) (q (w 0x2c261338b08964b 0x2932593c219064d 0x2c7a526c3731056 0xb8446e4b1f837a) (w 0x11f406a4b298fae 0x1a043514b2b8176 0x17f41048590965b 0x4c00c87ae965f)))) (q (q (q (w 0x1ad2598c8a5003a 0x123c2524b338c92 0xdc40948b00966b 0x28c06a4b378cce) (w 0x109e21380d49673 0x2b7e46b801d15bd 0x1ad259dc5f70c2d 0x11bc2a84b3d88aa)) (q (w 0xb5c165825e88df 0x7040de8312967f 0x2d0e32683169683 0x2d025a2c3710621) (w 0x1a0434f4b4786e2 0x163c153820e9693 0x29bc18a4b4b8b2a 0x13c6278869294df))) (q (q (w 0x28c25a6c0a70329 0x2d40684a318252 0x2d460f785f6969f 0xf7a5a9c44f0c11) (w 0x1d9c3ce476d8eda 0x2afc0fa832696ab 0x2d5e39e87390dda 0x1106220843d0afd)) (q (w 0x28ce2c78a330b21 0x1944c44b598cd2 0x1ab41a986929313 0x2d6e077849c8d5b) (w 0xc525aec1ab140d 0x196425d4b5f8236 0x50c0a3879496c3 0x2a0602c8a8096c7)))))))) (q (q (q (q (q (q (q (w 0x6822b0c5610969 0xf343b94b658172 0x2da623b861c96cf 0x29f25b5c6651571) (w 0xf3c2bf4b6d8772 0xa841714b6f8be2 0x241e1ad890696e3 0x2dce0b6805702e5)) (q (w 0x1ad25baca8b0add 0x126425e4b7791ee 0x2dee16a83ae96f3 0xeba5bbc64d16ed) (w 0x29644724b7d86ea 0x2dfe0ee831094b3 0x2e062f281dd0ad5 0x12f25c1c5a91085))) (q (q (w 0x193432986a90ace 0x3c42c84b85862a 0x15742b540f18b1e 0x2e2624688e4970f) (w 0x4645c5c09302d1 0x16cc2ae86e8971b 0x2a625c8c5d7171f 0x53c3ca4a998556)) (q (w 0x44c3ca4b93829a 0x2e5e1068a46972b 0xbcc3368aaf156d 0x2e660318210955f) (w 0x19ac2d9855d01e1 0x2e7609b84ca9737 0xdfa5cfc103094d 0x10044408131026a)))) (q (q (q (w 0xf4c1f94ba18ee6 0x2e9609283e29747 0x3425d3cabd075d 0x29025d4c0350076) (w 0xde44db4bab810a 0x2e560928b94975b 0x262a0cdc19b031d 0x13a42534baf8a12)) (q (w 0x6e41914bb189c6 0x25c4ab4bb3836e 0xc5417b8b1e92af 0x17bc5cd4b1f8622) (w 0x2ede0ec8310976b 0x16425dcc34515f1 0x199443d4bbb844e 0x2efe2d783f0977b))) (q (q (w 0x5b25e0c27d03c5 0x16625e1c4cd025a 0x19945374bc58bfe 0x239e32f88e6978f) (w 0x5a25e4c7210399 0x17bc2bf4bcb8132 0x25d41e4856e979b 0x2f3e2f581e292eb)) (q (w 0xc2a5e8c1d9062d 0x24341d74bd381ee 0x2f5e0a3816897ab 0x3dc5ecc371176d) (w 0x2f761b8819097b7 0x17b25efc49b0971 0x15742b74be18506 0x2f9614085ec97c7))))) (q (q (q (q (w 0x19f227dc51509f5 0x29c06c45158b72 0x3dc4dc4be78902 0x2fae08d8bb697d3) (w 0x141c2524bed86e2 0x2fc633184b497df 0x193c2b78bc10ad1 0x81411b4bf38c7a)) (q (w 0x27d633889f497eb 0x160a5fbc61f0ad1 0x197c25a4bf983ca 0x81419c451d8a3a) (w 0x48c333831697f7 0x2ffe3368a1e97fb 0xc2a600c11d02d9 0x199418b4c0385ca))) (q (q (w 0x43c18b4c0585e6 0x7ea603c66503b2 0x9ec0f14c098e5a 0x30362d1857e9817) (w 0x253a607c1d91809 0x15fc0f285ef12ce 0x240419349678b06 0x4c00e87969823)) (q (w 0x2b12609c8950032 0x4643cb4ac5873e 0xa843044c15821a 0x76417a8312982f) (w 0x249e16189269833 0x133260dc6730669 0x19bc2c74c1d891a 0x108c2718400983f)))) (q (q (q (w 0x1bce33986f29843 0x78a611c13711d1 0x3dc5e84c258086 0x160c14981f697a3) (w 0x157443c4c278afe 0x1a7c20f83ec9853 0x153a615c5d908d6 0x2dba616c3f302b2)) (q (w 0x4141bf4b6f8b3e 0x743da4c2f81fa 0x30c63f780130032 0x30ce2d185a91181) (w 0x30d609b89010649 0x308261bc34d04bd 0xc2c350802b06fe 0xcca61cc3090d46))) (q (q (w 0x30f65088c3b8292 0xc601d80310461 0x1a8a61fc14702d5 0x13640b64c4186be) (w 0xbac01786e49887 0x128c185830f05ce 0x31162f585708dcb 0x732614c5b51851)) (q (w 0x1bb4390813b15ba 0x1df2623c73d0e72 0x9b43534c4989d6 0xab422e86069897) (w 0xd7c6258308989b 0xc9c02984cc9897 0xf4c2c14c4f8276 0x314e246863498a3)))))) (q (q (q (q (q (w 0x1e2a62ac6c31059 0x21ee048809710f6 0x1f1418a80e70f15 0x514550878a98af) (w 0x29d262cc2f30296 0x4943c54a7583ba 0x31760a7878a98b7 0x315a62fc089160d)) (q (w 0x196c179806306e2 0xbcc40d81b31476 0x270a51dc66d0cb6 0xa8c62bc81b0366) (w 0x29d2630ca3b0cda 0x3184189881b0366 0x19b4151865b05e6 0x314251dca3b156e))) (q (q (w 0x18d253ac1bb036e 0x13545414c518d02 0x199c095888298c3 0x318e62f87d89107) (w 0x16d440a8a751019 0x2eb45524c658b36 0x317c3ec866518b2 0x206c0d98c650ff2)) (q (w 0x2c3a552c82d0b36 0xbcc55c4b0f83b2 0x9cc5e34c658cc2 0xcc11d839b04be) (w 0x80c089878b03ae 0x6cc19c82a30636 0x9ce55282f31036 0xa8e0eb8033046d)))) (q (q (q (w 0x39c552832f18ba 0xcd40318c5a865f 0xbcc13980e7065e 0x1e2c02b890e84e7) (w 0x2a9407383310546 0x315c18942a384e6 0x9ce17982730c6e 0x7f4199829d0465)) (q (w 0x7641518aa504e6 0x1b244084273981e 0x1ad429584ca853b 0xcbe1048a5a8547) (w 0x209413985af0ff1 0x46c0b443319476 0x6d40db822100d6 0x316413987f90662))) (q (q (w 0xcc413987f918c6 0xcc6041816284e7 0x1e2a487c653062d 0x28ee0098019003a) (w 0x273252dc1e10791 0x6dc4f54aa583ba 0x9cc4008bc78372 0x31661c08bb298af)) (q (w 0x6cc1d78ac7124d 0xeba563c3731036 0x1fe45658c5b8562 0x2ecc1c08ac718bb) (w 0x2b1e139880106e6 0x1b3441085a91049 0xf22563cac70da2 0x6e46294c63885e))))) (q (q (q (q (w 0x1ac1104c538376 0x20045e3880c98cf 0x141c4824c6984e6 0xc9c50d8b0698d7) (w 0x9cc40081b9036e 0x48c5ec4a1b8236 0x270c60c825e97b3 0x15ac10085e518db)) (q (w 0x19942ae81d90466 0x16bc41087f905ba 0x206c0d9859b0b52 0x31b2637cc55104a) (w 0xb742f282330402 0x7642b5881b0366 0x31b62da855d0cca 0x31bc62b8a1b0fb1))) (q (q (w 0x31b43fc8c6f901a 0x31c6217896298db 0x46c2b5856f10f6 0x1fe43ec85b503b2) (w 0x19942ae8c6f18ae 0x21ee4068ac718da 0x2b1e2b58c710add 0x315e33283651831)) (q (w 0x152a636c371075d 0x31646364c6f87ca 0x315c49382731002 0x286a139c81b0366) (w 0x205413987f90b4a 0x9ce62a882510f6 0x9ce1398c690fb1 0x164443dc455130d)))) (q (q (q (w 0x52c04881689437 0x25c17d878a98b3 0x81462c81690672 0x16dc11c478b8ce6) (w 0x168c53a4c6985ba 0x31ce1c28bb298e3 0x88263ac2470486 0x1e2c03587f90b5e)) (q (w 0x5240da81b702d2 0x20923c5cc71102a 0x20043c58c7798aa 0x42437f875118ea) (w 0x140a9811d061a 0x1ff440481b50012 0x185263ac1b904e6 0x145c51d4c798bde))) (q (q (w 0x12f251dc81b0a46 0x2a044c34c7b8cc6 0xb742c882390bf6 0x1fe42ae82051852) (w 0x16a42d788151042 0xcca63ec59b0b46 0x1ac03282390756 0xee422a83f1130e)) (q (w 0x30a425e85910796 0x31fe10286630aba 0x31fa640ca1b10f1 0x164263fc82518fa) (w 0x28ec2ae8c2908aa 0x205410285b518fe 0x31f462f8a750ff2 0x3dc0dd86350916))))))) (q (q (q (q (q (q (w 0x202462a8825061a 0x31d43ec81b50372 0x2052404c2730ffa 0x2094404867318e2) (w 0x27ac400480998aa 0x6dc63a87d91012 0x1b1c41048098372 0x1b0c41249eb8b52)) (q (w 0x20024f5c82d13d6 0x91c121878b18e6 0x1f6408486ff0ea2 0xc3407b8009000a) (w 0x9cc3fe81b9036a 0x3172002cc55104a 0x17bc2c088151852 0x6dc26682a30796))) (q (q (w 0x261c986710376 0xbe43fc8927075d 0x4b40ab8935160e 0x2f1c40083930012) (w 0xc34184835b000a 0x6d440d81b30372 0x18ac33f82730ffa 0x1640489eb105a)) (q (w 0xa72004c3cb06ad 0x1d241e684c90a5e 0xe1425287570776 0xc24340869b105a) (w 0x6d40dc8bb318a6 0x1ff440c82470486 0x6de002848d04e6 0x8140ddc2f90669)))) (q (q (q (w 0x16743fc8815124e 0x6ce40d81b30b56 0x1fe423b82db0f75 0x20840d98acb0c3a) (w 0x1b2436382b11022 0xe4441683af0ce2 0xc241ad8c530d32 0x9cc3fe81b50372)) (q (w 0x31dc00281b71002 0x6ce1e98990800b 0x29120dac64b0979 0x19cc19741b7858a) (w 0x90e17c8a768373 0x1441486bd1059 0x25c0b94005901a 0x9ce1cc83ae848f))) (q (q (w 0x3c214ec43717c1 0x19945d640f18cd6 0xd5e2e38c20865f 0x2b3a3a8c6651831) (w 0x199c518478b8b8e 0x122420184868f77 0x164c3218596890f 0x164e17b8c068913)) (q (w 0x165e27f85050801 0x8823ecc7750c69 0xc9a3fcc1f100e2 0x45c5de47fd83de) (w 0x202609b8a369003 0x203624a81310999 0xd0c191481187a6 0x26f42c048158682))))) (q (q (q (q (w 0x15fa40cc28d0516 0x122c51a481b87a6 0x57a410c4c907da 0x19c432a4825826e) (w 0x18bc25348298d12 0x21d455988e2905b 0x132a4dec85f0fea 0x80c11b49eb8262)) (q (w 0x1e1c2984a318122 0x28ee46a8a358e8e 0x29d609c82ef064d 0x2b2e28589a10949) (w 0x41a567c2930bed 0x2c1e00286df0dfe 0x11e25d6c263039d 0x2bf25d9c2bb0572))) (q (q (w 0x98c080810301f6 0x224111822102be 0x134c0b94afd800a 0x2f1e30086b4977b) (w 0x19bc2cc85d11495 0x4c00e801e9497 0x152a5f0c7cf0032 0x4ec5834c078a0e)) (q (w 0x152a60cc1370272 0x186a274c4e509d2 0x1e2a610c2890526 0x314e30a861b04ce) (w 0x30da521c3a71485 0x63c0c882a904fe 0x12f20d1c1a50346 0x153213fc63b0c9e)))) (q (q (q (w 0x201a154c54f0836 0x1436f464f800a 0x2e002800a8dbf 0xdfa371c0050dc5) (w 0x14373437f800a 0x1bb600286ec8dcf 0x1cfa39ec0050e79 0x1439c473f800a)) (q (w 0x1bae00286ea8e73 0x92a39ac0050e69 0x14440424b800a 0x22060028aec900f) (w 0x2bfa496c0051259 0x145894aed800a 0x42e002810a95ff 0x2afa57ac00515e9))) (q (q (w 0x145ab4abf800a 0x2d5e0028ba09627 0x30e2372c0050dc9 0x146174ba1800a) (w 0x160028c46985f 0x30de45484d50fcd 0x30e60868119110d 0x311e376873103f1)) (q (w 0x1cf262ac7490f05 0x23e419c4c5d8dda 0x8142da859098bf 0x7941184c718aba) (w 0x31d623987d498e7 0x31de13e82710c4d 0x31f60e686ed0e49 0x7de39c872d03ed)))))) (q (q (q (q (q (w 0x231a63fc4710c35 0x1eda334c6690cd6 0x22cc00e80130032 0x32161bf84009907) (w 0x146629385191861 0x149e23183cd07d9 0x7bc19386310b01 0x194431f8a7c990f)) (q (w 0xa0c14081949913 0x26b60df89ac9917 0x323639d877f0a19 0xc24185802b18f9) (w 0x323e0ef856c98fb 0xf4c1ea8c2f0ee9 0x249637189249923 0x1dca649c0dd160d))) (q (q (w 0x25f264ac52f0a5a 0xccc19b897d83fa 0x25f443e4c978cda 0x252435a487d8666) (w 0x32661dd8c8492fb 0xf2401b804102e5 0x2fee3398bfa9937 0x3276324865106b1)) (q (w 0xc92531c1e514c5 0x166264fc2e7026e 0xb744204ca1840a 0x1944c34ca39196) (w 0x329e1ae892c994b 0x32a62d785a91945 0x232a638c67318e1 0x11cc23887cf05c2)))) (q (q (q (w 0x32b602d89869957 0x16424d2c6731349 0x194c5414caf8b62 0x48c5b98315163e) (w 0x8bc5dd4b1f8cce 0x163a117c5d30ba2 0x174c2e8859100ce 0x32c63b887729777)) (q (w 0x29ba659c9870b31 0x2ae265ac6370c8e 0x7bc1914cb78c8e 0x39c0b94cb985ce) (w 0x52c3ae4cbb82e2 0x16946514cbd828a 0x327c4524ca38b3a 0x33060f78996997f))) (q (q (w 0xfd4528c1c514a1 0x330e2e985cf044a 0xee41f883d31661 0x102411281c50ae2) (w 0x174c2e78413081e 0x2f8442082b1010e 0x1024209840f05c2 0x331636b88cf1946)) (q (w 0x21ba663c10302bd 0x88c0f281ef066a 0x331431b863f010e 0x2f8436b88cf1946) (w 0x103c20482b105c2 0x331642083ab0826 0x1b7428389810d69 0x1b2446b4cc99906))))) (q (q (q (q (w 0x17442ea8cc91997 0x232c209840f0812 0x195c32e889511a6 0x33141d586370cc6) (w 0x15d433a85c2999b 0x32f417e8654999f 0x326c0918121095e 0x1fbc0b98cbb02e2)) (q (w 0x233c4cb867b0cee 0x1ac2b58571199e 0x175410f8223038a 0x174c2e7840904ba) (w 0xbf642088cb0b42 0x5cc64d81211979 0x170c044867b0fde 0x19de03588410812))) (q (q (w 0x10c65e80891861 0x103c20486770ad6 0x15d42e985cf0826 0x21040f7886f0666) (w 0xfc65e467783ca 0x22433d87ef02e6 0x19dc2b485710b86 0x15d42e985cf00d6)) (q (w 0x21040f7886f0666 0x1b0c46b467783ca 0x15ac2ba85c31937 0xbf433b8225038a) (w 0x174c2e782b1199a 0x331446585a10756 0xac463f42fd9082 0x32ee2ed892c8cef)))) (q (q (q (w 0x4dc662c1ef1325 0x333e0f78222999b 0x2e6619a8b99066d 0x15aa5dec1211779) (w 0x1af44694cd18c6e 0xbb463e885899a7 0x1a7444a892d17b2 0x4e409d85070a02)) (q (w 0x8542e288f50a96 0x104c204840f1906 0x335e1ae89b899ab 0x5a45af80f710b2) (w 0x9640d480c30122 0xd741844b5f881e 0x8465a81cd10b2 0x2d7c0a181470eba))) (q (q (w 0x1c8431b864705da 0x14b464a86b5125a 0x17cc2f88cd50a56 0x187448c85d90bb6) (w 0x1b0c46782150b8a 0x320c23b85d50ba2 0x104c2078be10d92 0x4740b44b5f8812)) (q (w 0x2ac444a822b196b 0x14ac2a581490a0e 0x2d7c43786710d6a 0x11dc2ea85d1114a) (w 0x103c5f086c91906 0x23f25afc4090826 0x22944378cd5826e 0x153c29586b50ce2))))))))) (q (q (q (q (q (q (q (q (w 0x11dc5af8c310356 0xac41d686c91906 0x104c20782db17c2 0xbf416e88cb0812) (w 0xeac36188cf1946 0xbf666985d50ba2 0x235a5afc3d307d9 0x16cc45f42fd85fa)) (q (w 0x2eec4c34ca385fa 0x103c2e88ca30b1e 0xbf445f866b0ba6 0x17c03181a899b3) (w 0x337609b8c1099b7 0x210404282db0f9d 0x233c65489b507e6 0x2245444cdf99b2))) (q (q (w 0xbf42d888be9513 0x330e0448cc299c3 0xb6c5f0847519bd 0x338e209840f0812) (w 0x2241128a5107e1 0x21042cd85d30b9e 0xf2c31f8ce319cb 0x174415885991836)) (q (w 0xeac31288cb0ba6 0x102420784131862 0x338e17e88bf0ce6 0x79411689971081) (w 0x189446582b119c6 0x102420784131862 0x339e02083c899c7 0x102433283110ae2)))) (q (q (q (w 0x2cc2674c5d30b9e 0x33a442c8103104a 0x338c43783ad112a 0x30c40448225038a) (w 0xac4204840f0826 0x235a671c59b1082 0x198c67283cb1496 0x21044cb81e519c6)) (q (w 0x97440f82530562 0x22fc31288cb0ba6 0x103c2098c3105fa 0xbf445f85b50812) (w 0x22944ca88588c4b 0x18dc323886f0626 0x163c43c81e5044e 0x11d466f83cb0912))) (q (q (w 0xb6c16e8be11196 0x18941d685d30ba2 0x104c61882fd117e 0x16424cac409081e) (w 0x8940f281c519a2 0x21040448cdf8446 0x17441588ca9132a 0x336446785d30b9e)) (q (w 0x102420784131862 0x189631282fd117e 0x2656193863313a1 0x30c636c80f11905) (w 0x15b42b48637045d 0x337a117c5d30b9e 0x173c1588ca9010e 0xb7442082e117c2))))) (q (q (q (q (w 0xbf445f8c31119e 0x102420784130ba6 0x30942b44cd98ba2 0x173c1298cdf8ad6) (w 0x338e2c886370ba6 0x22fc6188ca9119d 0x103c20985d305fa 0x3342618c5d10812)) (q (w 0xf2c244858f044e 0x8bc1dc847507da 0x22fc2e985cf0ba2 0x103c16d8be105fa) (w 0x232c61884090826 0x3074452422f99b2 0xf2c1078337025a 0x198c2c78bbb112a))) (q (q (w 0x7142b586370c7e 0x173c12c81e5043e 0x338c2e885d31082 0x17441588c31045e) (w 0xbf445f83ab0ba6 0x125431a422f85fe 0x1a745f481689777 0x263c30e854b00d6)) (q (w 0x234c64189891956 0x1af4364852b0796 0x235c33786b51496 0x94c1588ce11196) (w 0x97440f85d10baa 0x174c209840f0812 0x189417e88bf0756 0x2626420822f0b36)))) (q (q (q (w 0xeac4c48c3b10dd 0x4640b449898c4a 0x24ea5f4c14917c3 0x189249dc75d197a) (w 0x166c111806b17d2 0x24ec15881e51082 0x22fc4c48589041a 0xeac312822f05fa)) (q (w 0x332408e889497d3 0x235c35e86c911a6 0x10242e885d502d2 0x1644658413081e) (w 0x2fa41078ce100c6 0x9644c485891946 0x189417e88bf0756 0x4e42654413845e))) (q (q (w 0x8bc2da84128b13 0x32f2117c2fd117e 0xbcc339831b1542 0xeac312822f10b2) (w 0x6a2209c2fd117e 0x261a030c06500c2 0x14ac0304989881e 0x22941e583ab122e)) (q (w 0x48c0b44aa19312 0x16c312822f10b2 0x2a8444a898900ca 0x2a8631b8cb69313) (w 0x1894117811b10b1 0x83c031805902d2 0x2a842cc858f045a 0x1744117841310b2)))))) (q (q (q (q (q (w 0x22fc31285d304b2 0x297a117c98905fa 0x17544fb425980c6 0x17444d242fd8ba2) (w 0x2b544e844138ba6 0x19cc6504625826e 0x18724c4c5d30ba2 0xe40c849a58a86)) (q (w 0x1b8c09f40398326 0x27de1e98a58827f 0x29661ee813b14e5 0x1d7252fc1ef13ed) (w 0x140c34f475d821a 0x14e435a4aa18d02 0x30c6044822497d3 0xc22650c73f0f59))) (q (q (w 0x17cc4964ca3838a 0x167c61684ce9953 0x1cc2655c47107a6 0x206a613cc270dda) (w 0x24b265bc8e50c5e 0x4745b04cc98d02 0x3366046817099a3 0x15c2670c1031405)) (q (w 0x14042a54ce3838a 0x33a636388d699cb 0xba41844ceb9196 0x2cd62818b3499db) (w 0x28323ccc6eb0f31 0x283624d82fb029a 0x11a41fa841f0aa1 0x330e3318cc299df)))) (q (q (q (w 0x33c639e87190361 0xfd2679c1ef1619 0x7b43734cf58112 0xddc4734cf78e72) (w 0x33ee34a86dc99f3 0x22fa5f4c3a517d1 0x22ca67ec32903de 0x138c34f4ccb9996)) (q (w 0x4dc67e4cff8d02 0x235a67ec86f0cde 0x5544824d018d7a 0x27844528d0391d2) (w 0x11c46614d058a0e 0x34044698d05112a 0x33ac42085ab1996 0x330e64d88cf0fde))) (q (q (w 0x15342a785011581 0x7bc52588be9a03 0x133c60883cb03ca 0x97440f8253026e) (w 0x334c46b4d078ba6 0x4c409a837e9a13 0xa5c136873c9a17 0xbb456085810c3a)) (q (w 0xc9c376837f0c62 0x1f4038821f14ea 0x14b409b8ccf03de 0x19bc452886f117e) (w 0x17541c086b50ce2 0x1fbc46b85c50ba2 0x233c66588410b56 0x330c2958ceb1936))))) (q (q (q (q (w 0x1ad43388cfc9a1b 0x14ac2e885d50732 0x343e1cc86b499fb 0x330c6868cfd1149) (w 0x330e42087ef11ae 0x3e437383db099d 0xc2418581c902aa 0x10042a78b3710b2)) (q (w 0x1a8c2ec86130a02 0x1cd41a583470d42 0xe0c3a987550eb6 0x234c682889515ea) (w 0x1714683886f0d7a 0xad466587ef11ae 0x33ac4208cc30576 0x137c25c4347914a))) (q (q (w 0x1a74185866301ee 0x13f464d8ccb0a82 0x1a842228ca687b7 0x122c1ed85c50c2a) (w 0x132c26789010c56 0x341444a82bb056a 0x1fbc2a585090a02 0x342464d88cf0b56)) (q (w 0x332c67588411986 0x7ec0e4822087b7 0x24b439586e70be2 0xd7430a87350e72) (w 0x5640aa864f0d3a 0x14241ed8131026a 0xad42e2854b0a02 0x225459b88590576)))) (q (q (q (w 0x21bc6618d091a0a 0x16ac3f78347186a 0x326c4678ccb1082 0x1a0c66443db99d6) (w 0x119c30985490d3e 0x332c2e283db08da 0x330c68482bb056a 0x21621edcceb1082)) (q (w 0x1a0c59b86a106ba 0x14042338613125a 0xf6c2a6854f0552 0x30d44378d05112a) (w 0xad466587ef0b8a 0x330c1a38d090576 0x1a821a3cceb1082 0x24b41edc68306ba))) (q (q (w 0xd1e1a388a48c9f 0xbb435185091259 0x4dc0f783270c5a 0x19c4337886f117e) (w 0x33f457a83810d6a 0x17442ea852f0a5a 0x229429588d70b8a 0xad415d83471a12)) (q (w 0x1fbc4208ccb1986 0x104c45f434799d6 0x326c467859b0b3a 0x2fa2209c34719d6) (w 0x235c33885d10baa 0x23d445f48959166 0x7941e588d71496 0x22ce09b8c11099e))))))) (q (q (q (q (q (q (w 0x207c129889510de 0x22943f785d304ba 0x133c2388c2c912b 0x104c1a389890796) (w 0x104e67588950fde 0x99e30d82670c29 0x27824c4ccab117d 0x26224f0c5071a06)) (q (w 0x22543f788a50826 0x94c459441399d6 0x1fbc2e9825d103e 0x104e452841310de) (w 0x1d263a487830a1d 0xfca3c1c3d50dcd 0x107c3a4489587aa 0x235c33882fc9167))) (q (q (w 0x134025899485fb 0xd240ba4989826e 0x2fa639a872a8693 0x1852616c41b0c39) (w 0x329e2ec869f0836 0x330e21f844307d9 0x300a5f4cbe903f1 0x26741d74cc986b6)) (q (w 0x2f440ae499d8a8a 0x18dc3f7822f133a 0x235c2ea86b50c8e 0x332c2e884130a56) (w 0x18521a3c3471a12 0x1d6c3a38ac10bb2 0xa3c2be83850ea6 0x18ac341832713a2)))) (q (q (q (w 0x19bc45f83470c5a 0x17442ea83810d6a 0x33ac684852b0b8a 0x4dc296852f11ae) (w 0x104c66582fd10de 0xe641a3499d8fde 0x21bc09b899d11fe 0x235c3f7841305fa)) (q (w 0x3e45d042fd914a 0x17141aa8af51372 0xc9c0fa828f0a5e 0x21bc452813705ce) (w 0x1ad433788bf0ce2 0x1754209852b0702 0xbf442c88d70ba2 0x332c6758d090fde))) (q (q (w 0x1cd42848c4a868f 0x1a0c1c287530e8e 0x14b4193828f068e 0x229417381370a5e) (w 0x235c35a867110de 0x17142e885d50702 0x1fbc66584130a56 0xd1e17e88591a12)) (q (w 0x26762e885d513e9 0x235c4ce8cbf10dd 0x1fbc17e8859068e 0x33ac2d484130a56) (w 0x2b2a17ecc9b119e 0xf4c45f4347891a 0x11d4610441387e6 0x26760938a088fdf))))) (q (q (q (q (w 0x233a565c08d187d 0x310a61fcc9b0b5e 0x23a40968cbf8236 0x1bac3a5836299d7) (w 0x34160f78a7499fb 0x5a402c80371275 0xc2407b81c50ae2 0xbf42e985cf0616)) (q (w 0x25c5f0493b8666 0xebc1ad893a97c3 0x248c42c82e50c7e 0x19c41c981491566) (w 0x24ee46b82fd045e 0x11ba683c4fd0321 0xa5c30d446f8a12 0x8bc1cc8c6c9a13))) (q (q (w 0x344642c8d0d91ae 0x1b9a689c52d0801 0x31fc6654d158276 0x54c28381089a2f) (w 0x1a8a68ccccb05fa 0x1bfc68c854b15e2 0x304409d86df06fe 0x2bc666585c514ea)) (q (w 0x22fc33789fb0b31 0x2bc40f281ef0432 0x17444dc83090392 0x21bc17388d70ba6) (w 0x27ee6658d111276 0x2bd415a82971a2d 0x1e41124d178b8a 0x1bb40d681c9057a)))) (q (q (q (w 0x79c39a873d0e2a 0xc94191813b0272 0x27ec1ae835f1a2e 0xb9c17e81530b8a) (w 0x346649d886f1a22 0xa5c68dcaf51741 0x131c2c185850c52 0x7bc52c8a75064e)) (q (w 0x312c33788bf1972 0x14ac29785450d6a 0x17142e885d51a32 0x24ec4378d1105ce) (w 0x1cfa68ccccb11ae 0xd741af8d170ae6 0x27ec28084670802 0x17142a6854f0552))) (q (q (w 0x344449d886f05ce 0xd5468d45739996 0x160c2c28629052e 0x296453a8327098e) (w 0x19bc45f8cb903de 0x15cc295852f0d6a 0xe6435e88d31a32 0x17142e885d51196)) (q (w 0x332c688884105ce 0x33a446b893b10de 0x27ee26c81708ae7 0x104a578caf119a5) (w 0x32b43e78a4b08ee 0x794118806b0132 0x97440f825315e2 0x235c11785d3081e)))))) (q (q (q (q (q (w 0xac0e2857305fa 0xb9c665830b0612 0x2754688893b10de 0x8bc1cc86c71196) (w 0x2f2439c425391ae 0x2962209c5c504bb 0x1c9c1ab45c583ea 0x174e35086a3039a)) (q (w 0x1f3e14782970b01 0x174c31486830826 0x1af4469852f042a 0x14ac35a866f117e) (w 0xc2401585d10baa 0x94c1d7835b0616 0x15cc46b8399045e 0x24ec43782e71996))) (q (q (w 0x2694625481f9a22 0x104a4d2c26d04c6 0x207c341832303e6 0xc2401589a50ba6) (w 0x232c46988bf0616 0x1b1c35e866f06b6 0x14bc1cc86b5075e 0x15cc10a82530a56)) (q (w 0x24ec4378d1105ce 0x8bc2e885d511ae 0x141c35142539996 0x15ce04b81688827) (w 0x1d722e9c26f0c39 0x256a2eac2fd0232 0xebc118838103ca 0xc2c494835b038a)))) (q (q (q (w 0x24449c886f05ce 0xbf411780f70baa 0x94e12988a48bab 0x233c12985af1081) (w 0x414373475d9936 0x16a431388ca903f 0x94a452c099090a 0x121431348bf987e)) (q (w 0x16a40b488cb0132 0x174468688590baa 0x8bc2e7840f0812 0x332c2a08c9b119e) (w 0x22fc42082530b36 0x76c65e448585fa 0x264c43745d585fa 0x79468688590baa))) (q (q (w 0x166c11782390476 0x1d74242812d04a6 0x10242e8875d114a 0x233c11785cf081e) (w 0x332c2a082fd1936 0x186a117c2530b36 0x4d40af4253888a 0x14c11142fd80e2)) (q (w 0x111c21f861a8813 0x12160288c92881f 0x173e24688e90992 0xdfa2e8c4430999) (w 0xf7426645d58276 0x30723aecd0b06fe 0x7c41ee82230092 0x92439b86349083))))) (q (q (q (q (w 0x139c31a48598b9a 0x22961fe850e90df 0xdfc26680710811 0x172c42c44099a16) (w 0x22fe2818b2c90b3 0x1af44638a9b10ed 0xe4418d48cb870e 0xa240fd48cf8ce6)) (q (w 0x21a2469c221044a 0xdc448548d78da6 0x342c2cb493b866a 0x129c2a2852f02ba) (w 0x4b446549a5891a 0x882465c443099a 0x1c426689d580a6 0x1af443b4af1826a))) (q (q (w 0x73c11f82f0965b 0x139c46986351793 0xf345ab872b0e4a 0x1b8c37687750112) (w 0x4d409881371a16 0x2c42c841f0992 0x30fe09a8131026e 0x7ea64dc6830d41)) (q (w 0x2eb40e78223047a 0xef461f4cbd91a6 0x12a447482ff1712 0x30fa665c48d094e) (w 0x31b261fc4c907a6 0x1ccc4694c6d870e 0x33a60e2831099a7 0xdc46748c5b0449)))) (q (q (q (w 0xf4c65e4ce9870e 0x1b8c376872b0e4a 0x332c686c10102ae 0x132409b8131026a) (w 0x332e17f848d11d2 0x21644da843f0801 0x4c409b8d0b0016 0xac46364859898e)) (q (w 0x2164013802f044a 0x332c5d882ff026e 0x129c254841f05fa 0x18544644859891a) (w 0x216642c8a3698db 0x55c07b813719d1 0x2eb45784ce990b2 0x1026393840906fe))) (q (q (w 0x32f2343c6870c69 0x1b8c376872b0e4a 0x2bc663c86b48e4f 0x92412083610d41) (w 0x1e14200850f0b9a 0x33d4376841b0e9e 0x128c271835707aa 0x3ec20484cd0886)) (q (w 0x90624682ff0202 0xae4112826b0195 0x13ac31a82ed0e7a 0x79c059853107fe) (w 0x1cac39281b1197a 0x1bb457e86fb0e2a 0xf540b087750dc6 0x129404483d307ca)))))))) (q (q (q (q (q (q (q (w 0x1e3426684430482 0xbfc08080fb0812 0x2cb443a4241891a 0x1bee2ab88b084d7) (w 0x2bf61108bad0445 0x187415a8b091101 0x34462838b1698f3 0x1b1c4644d178b2e)) (q (w 0x235457b8c531a33 0xeec1f284010b92 0x9042968d17094a 0x33a426684430812) (w 0x332c42c810101f6 0x57a120c2ff091a 0x58a42cc4cd07ce 0x129c4d28545004e))) (q (q (w 0x6824d2c48d0952 0x17c12f8ccb82f2 0xccc1978b950536 0x20cc5808391139e) (w 0x19943fd812d026e 0x12a2197c22f06e2 0xcbc42cc48d10b2 0x9041974b958482)) (q (w 0x20ec3648848865f 0x325268bc24119d3 0x8f41c24d1d8f06 0x1bb43a9874f06c2) (w 0x1a0c47f8c4f0dc6 0x211c1a386a70c5a 0x141425284210d7a 0x20cc68b88491a3a)))) (q (q (q (w 0x23a426683711602 0x3dc08080fb065e 0x90441f8665172a 0x231a120c48d05fe) (w 0xcbe19c86730ce2 0x217c42986bb10c1 0x88c14880ca868f 0x18d4174873d0566)) (q (w 0x2840d883ff09ce 0x1de446981c70a1e 0xf9c0b183d307ca 0x1e143768137187e) (w 0x1b8c39587151a16 0x132409886df0dee 0x12a420f88e9026a 0x2352065c48d094e))) (q (q (w 0x2d5c148c8b10d92 0x107c0658503079a 0x123426484a70952 0xd861e684008197) (w 0x1bde42986c910c1 0x32e065874f8206 0x12a25cac387075d 0x32c61fc101077a)) (q (w 0x1002065c241091a 0x1374230843f0df6 0x54c2638d0b136a 0x2ec424f88590a56) (w 0x129c254841f09fa 0x32e0658675091a 0x32a178c6ed05e1 0x30fa065c2410e9e))))) (q (q (q (q (w 0x234a065c0cb091a 0x1cd4223872b0afe 0x8841128289125a 0x1bee35e886089bb) (w 0x30fe283874f90be 0x4dc686848d094e 0x132447481350262 0x346446a4d0d891a)) (q (w 0x171c2e486151a2f 0xd8668583609a33 0xba4132828919f9 0x272c1878221044a) (w 0x152468c8361005e 0x141428383e702c6 0x40c25384a909fe 0x123447484c91a1a))) (q (q (w 0x272e363885a86c3 0x108435e885f18f2 0x10042cb84a50832 0x269408080fb0812) (w 0x14bc246885710c2 0x32c12083610a5a 0x129c68889a48813 0x32c1b084090206)) (q (w 0x33a4065c241091a 0x102635e884886c3 0x129c1b08507108e 0x90406588310206) (w 0x1b4c3fa4241891a 0x15dc31a43618fd2 0x1c743968cbc8aef 0x2bf2674c73b0ee6)))) (q (q (q (w 0x32f2686c635063e 0x156c3ba871d0e66 0x18d42738ce89a23 0x33a639380e31a22) (w 0x1dd439284e71a19 0xef41e68c849a1b 0xef41e68ce89a33 0xf9c028841f091a)) (q (w 0x23a424684c91712 0xdfc3768d0c9713 0xf9c24683bd1a32 0x107c028813907a6) (w 0x23a424684c91712 0x22ec36988e29713 0x9ae1358aa719d3 0x9ac430891f1095))) (q (q (w 0x1b4c36488e284d7 0x22e435e88ba9a1b 0x12a2686cd0d1a3b 0x2e2624684a71712) (w 0x18d433282e51571 0x17342e587ed10ae 0x12341208b891a3f 0xf640f5892c9713)) (q (w 0x302660487389a43 0x21c2691cc6510ed 0xd1431a4d259566 0xe3c0df825e9a4f) (w 0x8bc19b83390712 0x2c960118b248713 0x34a6011802b0449 0x34ae2e685cb0c69)))))) (q (q (q (q (q (w 0x1fc2696cd230fed 0x2492697c7f70d72 0x2bf2698c4c900a2 0xeec2004d338e4a) (w 0x23a42468d309a6b 0x34de15987389a63 0x1294264802d0909 0x904242c48d11d2)) (q (w 0x9941874d399712 0xb43934d3b838e 0xf9c1e988d28e4f 0x3f40828d309a7b) (w 0x348439688d29a63 0x1862690c2210e72 0x186615a82230526 0x16c42fc855d183d))) (q (q (w 0x1ce430c8b1a9a7f 0x140c31a85df05d2 0x34641f2877909ce 0x1bb41f3879f07a6) (w 0x7240e3837f0dce 0x34f26a0c41f091a 0x14425486e30e56 0x350e474848d0992)) (q (w 0x34843a5850306c5 0x89469d82890dd6 0xba46a180270442 0x107c6a0830d061e) (w 0x132402884a70952 0x1cea69dc8e9091a 0x107c287877f079a 0x1d2c1e9855a9a83)))) (q (q (q (w 0x139c281863506c6 0xf4c658474b891a 0x1a6c31a8d43879a 0x88a6a2c41f1a82) (w 0x7ec06486150582 0x2cc0d785df0bee 0x1e6c3d287330142 0x1be437e87190e8a)) (q (w 0xf943bc87710eea 0x18d412283d307ce 0xff427385030e96 0x28620f848d1a8a) (w 0xf346a1876f0d0d 0xc2c0e380a08167 0x34ec00182eb061a 0x132402884a70952))) (q (q (w 0x2482050c8e9091a 0x2354695867105ca 0x23a409680a110da 0x286120848d1712) (w 0x6be15d82b50e71 0x91628585030ee5 0x33b215cc2b91a6d 0xf9c39342c186ba)) (q (w 0xfdc45243e587a6 0x2841208d308bbf 0x1be606e89248d0f 0x23a424684c900a2) (w 0x100439981fa8dfb 0x140c393c3cd07a6 0x794144826b0a16 0x34a41488221094a))))) (q (q (q (q (w 0x1bf4011802d0056 0x14409680a10482 0x1a1c474848d0992 0x34643bc886e8143) (w 0x34ac25384a9083e 0x1a1e1e9848d05ce 0x1bf64ad821907e9 0x139c399c3450ef9)) (q (w 0x20540d7821e8e97 0x21be0f3821e8f37 0x229608281c91251 0x1a1e45286ed0d0d) (w 0x1df420d834b0df9 0x1e1425184e70a1e 0x256c14582228dfb 0x1004342800503ce))) (q (q (w 0x1bf425283e70776 0xf34173848d038e 0x9941f382248d0b 0xd143a58363094a) (w 0xb9c24686850612 0x1a0469a84a4868b 0x324431a8345048a 0x1d3424682e71a56)) (q (w 0x2294373837f079a 0xd1609c813b0d0e 0x18d21b1c4210d4d 0x173c5c446858696) (w 0x90424684c9068a 0x1a7a343c0a111d2 0x2ecc39f46fd8c5a 0x1d1c31a877b0d06)))) (q (q (q (w 0x91428187710802 0xf341fa841b1a1a 0x79c01684a51a52 0x88418f8d2b03de) (w 0x2e24343802b0046 0x28447484c9068a 0x31bc25240a1891a 0x2cc693830a863f)) (q (w 0x12346a18d1905d6 0x19bc490886c868b 0x34ac45e82e505ce 0xd14254468791aa) (w 0x13fc2828597185e 0xc7c3a5c3cd091a 0x1324028812d0d0e 0x1a1e24688e511d2))) (q (q (w 0x13243438507063d 0x216a343c0a1091a 0x1d36430885f0d72 0x173c0118abb1635) (w 0x1a1c5c484a30482 0x34e2050c0a10a0e 0x22d2050c0a10d0e 0xd122e7c6bb0d72)) (q (w 0x17c108434587aa 0xc343248ce280bf 0x4f41ad82eb0d52 0x19741dc84fd0dca) (w 0x248602483f28d0f 0x3462343c4c70d0e 0x1ad25c4c3bb07aa 0x27525d9c1a908ba))))))) (q (q (q (q (q (q (w 0x2b40ca49d5809a 0x13c024822098df 0x18724eac9d5099a 0x108c6164ce38842) (w 0xec6054c2d8e92 0x103c2718c2c9817 0x2b046718400985b 0x33b6180863499c7)) (q (w 0xcd2693c6d31175 0x22e2698c1c1037e 0x34e64718d378d92 0x1e2a69dc6bd1a4d) (w 0xac410f861d038e 0xddc19983af03ca 0x1fdc43b83870292 0x5245144d478d7a))) (q (q (w 0x1fd443a83930ce2 0x314c2f78d4711c6 0x28a629585050a86 0xac40f2806b0445) (w 0xddc1d7833302d2 0x1fdc43b83870292 0x5246214d478d7a 0x351c3fa88751a93)) (q (w 0x14b451484a701ee 0x19d468685410a5e 0x284120848d093e 0x1d41f94a299636) (w 0x352e36987e89a8f 0x1b7a6a6c9250999 0x35043bf84cd0272 0x392287c41f0a1e)))) (q (q (q (w 0x4e42664d418272 0x325437383451a9f 0x12a45d8841f0a1e 0x313c69588a5094e) (w 0x17d21a2c48d05ce 0x7bc65c8585052e 0x13ac31a8c910ef2 0x1eb424682e707fa)) (q (w 0x18d41a5877c87fb 0xb9c4ad85850eea 0xc2439986348a1f 0x143c0f782190eea) (w 0x110c21f844707e6 0x143e3c682e70a62 0x71469c865d0add 0x17cc1c288150612))) (q (q (w 0x7bc65c85c30b0a 0x32442ac87790aea 0x13ac1fe86350c1a 0x1d5c3768c2f0a1e) (w 0xb9c1dc80fd0016 0x12342874733891a 0x1ccc25284e3185e 0x229405083450cea)) (q (w 0x28a424682e7189e 0x165c1dd84a48a1f 0x1b9c287852f192a 0x2841a280fd185e) (w 0xb9c6278d2b114a 0x17721a2ca29091a 0x34646a6450f881e 0x1cce24682eb0522))))) (q (q (q (q (w 0x1dd42c2821907e5 0x87410c82988ef3 0x1d6c39f838307e6 0x10fc22484470ef2) (w 0x1a6c6a28635146a 0xc3418581c706ba 0x142c28387331a56 0x12342548bb1094e)) (q (w 0xad415984788707 0x1dec0f483f30446 0x1d1c49683d500ea 0x112634a8ae883d3) (w 0x11e621f89210999 0x11240f487338886 0x27540e382e90602 0x351423c81e88603))) (q (q (w 0xc04695830b06ba 0x141c1c189d5038e 0x12a45d884a70a16 0x348426e41e9891a) (w 0xba41af82890522 0xc3c11082250c62 0x40e48027061a 0x2ec4283850b03d2)) (q (w 0x7a624684a70952 0x1cac4928d3d0999 0x123418289d50dc6 0x1742180c0fd020a) (w 0x27543738245124a 0x2ba407e8105091a 0xc141818301094a 0xc060f4848d0d2a)))) (q (q (q (w 0x2e2464884eb0c69 0x3f40828925099a 0x32ba181c48d1a56 0xc16337855d0bf2) (w 0xc0e0f483010605 0x123469587331469 0x275418388bf06c6 0x123418084a30606)) (q (w 0x904050834503d2 0x1e744c785dc86c7 0x10843b783d500ea 0xd8c297852d0d4e) (w 0xc0c4ea81c7060e 0xc0469581e90946 0x123412080a1068a 0x110c09e84cc8607))) (q (q (w 0x2c200870b06c7 0x3f4082848d185e 0xf5403a83f08017 0x138c285800b0707) (w 0xc046958303094a 0xd14050824103d2 0xdfc3bc400b891a 0x28d409c843f088e)) (q (w 0x1a6c6a28635099a 0x2ec418585070a16 0x229425384a91252 0x12341738c4f1a56) (w 0x128c661824483d3 0x7a407e86e71a56 0x229424682e7189e 0x7bc183879a8603)))))) (q (q (q (q (q (w 0xff431a8775117e 0x3f437386ed09d6 0x313c0f48c2f114a 0xc0e24682e71a56) (w 0xd7415c886f0e79 0x312c35381ad060e 0x14c420c84210aa2 0xae63c682e70802)) (q (w 0x71c10e850f0d4d 0xff61fb82e70612 0x79c4ad828b043d 0xff4183835f0e7a) (w 0x29743ba86350d06 0x110c21f844707e6 0xc0425283030572 0x1bb4373879f0e26))) (q (q (w 0x7a407e8c2f0dbe 0x22941a280a10482 0x12341738c4f1a56 0xf9c65e400b8016) (w 0x38c0f4c4cd1526 0x1c9439883bd06fe 0x107c5d8876f0802 0xae624684a70952)) (q (w 0xbc013872f11a5 0x38c09e89250e16 0x110c22384cd0afe 0x123425486310572) (w 0x4f63928bc881c7 0x1dbc221843f1a8d 0x1c00089d5027a 0x12a45d8841f01c6)))) (q (q (q (w 0x3472071c48d094e 0x904071413d8a5e 0x21b2071c00b0142 0x215c3f688d118ca) (w 0x38e071800b0482 0x1d457e804f0999 0x1dbc39283d50573 0x22ca180c0010e66)) (q (w 0x12a45d884a71a56 0x38e05080e3091a 0x232c2c281e504d5 0x13341a389bd025a) (w 0x12340718443088e 0x38e00580a10482 0x19c462983a51539 0x2184425874d0d12))) (q (q (w 0x9ac35e8d2c84d7 0x123425385430a0a 0x26f4296852f0a56 0x2c050824101c6) (w 0x1c9439881e881c7 0xf9426641e981ba 0x9ae016848d124a 0xeec180876f03d2)) (q (w 0x27520f4c48d005a 0x37c1788c05038a 0x92607b82491a56 0x2cb2178cd250fe1) (w 0x26f407b86fb128a 0x38e005824101c6 0x2b42181c5b10ad1 0x9c11043458272))))) (q (q (q (q (w 0xd1e53a837f005e 0xe32181c55d0605 0x8bc12f438d845e 0xf96117890c84bf) (w 0x1ef21fec22f12d5 0x8bc3784449845e 0xdb6117836c89bb 0x2582287c22f1385)) (q (w 0x8bc52746f1845e 0x1d3611789408e17 0xdea3bcc22f1291 0x8bc009437b845e) (w 0x1dee1178abc8027 0x7200cc22f0031 0x8bc3dd401d845e 0x1e6e1178b3e8efb))) (q (q (w 0x249a3ddc22f174d 0x8bc0d147bd845e 0x21be1178bd48347 0x25f2459c22f192d) (w 0x8bc4d648cb845e 0x8be117887c921b 0x296443ecb25160d 0x17da490c1ef14ea)) (q (w 0x249e30a861d051a 0x32c005802d160d 0x2e242664941842a 0x38c24689410276) (w 0x28469d852d0d2a 0x18d24a0cb15042a 0x1a1405949459616 0x133469583bb1a86)))) (w 0x250409c80df068a 0x14b434a80e3091a 0x2ce10a80a11a76 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322143307737144580259844),(4,109411541114962),(5,50779349004302458756177961),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,792726454290980997),(28,120958896783493),(47,1035923583082487951),(48,122059146903687),(80,50779349004306307181355049),(89,626434233721760388864534716437),(101,50779349004302458756079641),(113,415985334364876313903940157481),(120,9187550532977523703905),(133,3099287203109908037636),(158,1008874492627968079),(159,3172948079714691497988),(205,1004423673317326988),(209,8191345249715840270484),(215,14610330271413866733609),(217,4169428084752130580505),(218,9261364524271848161428),(219,936844941103079560),(220,1071984270166646959),(221,1107989974488637606),(230,1315075283132653572),(231,1315079681447600132),(241,810742502202318980),(244,9683608115389810435192077194721289294073408192533),(251,262460819745340580137078677510),(252,10847144907794660253702),(253,10847144912193109417990),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(277,855787294636171401),(279,77076031587433920668647574),(288,6198651001501764984857),(289,1126004373065261239),(290,14610384314611744284750),(291,972870438513442949),(292,249116768540006934392876841603570927312900),(293,1806001728584532012),(297,4169432579005372489776),(300,118758464233607),(302,32038674249289998237212676),(303,102266259734690),(307,508967238012370989),(309,141571921717740230119112244948788486225926),(313,17114300592),(319,1022438075987951764),(328,876640),(330,30239925592079),(334,138554573168781),(337,631424986976139899957829845014),(340,53332622811168),(348,5922721122091621280816613279457284),(352,68723436593188),(376,9408920441015759192088),(382,391835709247488007),(384,17614380549984726594965921229951016967),(385,1099010816069132484),(386,140203907670182),(392,103366241058964),(397,1107989974220185750),(399,3579091739247865643079),(407,824256599484973158),(408,184665178586120209),(409,104465886920854),(413,103366241099909),(418,47832917008403),(419,1012666387416795292665098059782),(420,155037179830299),(424,9076897086833086128283),(426,563017031214342189),(427,1837528577726980174),(432,83571205996568),(433,5638745104719790798569898594418694),(438,139100905914530),(445,1139514621721690274),(447,224851335888900),(449,468422194566078471),(451,1564726),(452,1107986125593870486),(454,140200551743650),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(484,116561924366468),(493,68726724976693),(497,99517748904069),(498,12819202210),(510,76171182117836391251017861),(512,1837526928123871308),(514,923326993851793540),(516,16979918888),(517,932334193106534532),(519,508963938873499696),(520,986377388634980484),(521,563017030140862524),(522,119860593524899),(531,8154384215269987958924),(544,468430992672694351),(548,1040435979809554582),(567,563003284902903825),(572,31435576583212616217313287),(578,28413151353713248478363669),(579,131956429430928),(580,1071984270166769830),(587,1751951388109856789),(590,119860996235410),(603,990910679573102740),(607,9261364524272049627284),(622,74357940741665912989597844),(628,53332421533776),(632,1144052860663341242),(634,138555311251631),(637,9224385468831423414426),(647,103915996954786),(650,9187586568371612352681),(652,1139532215585275928),(654,9335065929974743187652),(659,468427693399597124),(685,26106183779),(688,73753219802642991938183378),(694,129757942939812),(697,761192459732680837),(699,4501505510174121058354),(708,423386199232012307),(710,3911137635074820390988),(713,99517144965267),(715,15053020599040051159118),(738,468430991934283783),(743,140204712001632),(744,427889798859579414),(745,4169432579004164341805),(746,15089828495700107870212),(750,1639371844329504812),(751,1567320846489067599),(758,1135039063399170220),(762,1648379043718479918),(763,1648378493358686254),(771,1080995317645164718),(772,1144046262788145326),(773,1144045712428351662),(780,34156139369251540314693640),(786,391851654649405465),(807,2535568627544799430176281404489772),(820,16712130662),(827,797199263834374241),(835,1704324380077270625038789432805070957077609619034720100372),(841,1144052860663316666),(853,73753330478607133639844046),(854,138555311210687),(879,213856219611140),(880,122058542596243),(881,216055242866692),(882,230282539526668469289428901894),(883,218254266122244),(884,1121526065158439108),(885,1751958533056086060),(886,222652312633348),(887,3318039),(888,76171329727821077353693380),(889,75566866777478066511241399),(891,12080382004),(892,1992356458997481521156),(893,16980017204),(894,68726725247027),(896,3252501),(898,3350805),(899,3186967),(901,12685000866),(902,1143998427991539764),(903,3219739),(904,3350811),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(913,3285285),(915,2150158273491089234890542324965382),(916,3186983),(918,3252519),(919,3285287),(921,3837350657130446315527),(922,1769972931565568044),(923,14757656497436332810258),(924,1783483730447679532),(925,1751958535203831884),(926,1819512527466643500),(927,1842030525603495980),(931,1769972933713313868),(932,37480611550193828399530060),(933,2515281263461018245100106827603974),(934,105015844151461),(935,12080611380),(936,103366643851433),(941,3350847),(942,123616465476733266517180420),(944,3219781),(945,3252549),(946,3285317),(947,3318085),(949,3252551),(950,15053002578593220976646),(951,1824016129241759820),(952,26643054691),(953,1783483732595425356),(954,27381252195),(955,26374619235),(956,1148522920622260386),(957,102266460979345),(958,959366238379032738),(961,1787976885586771972),(965,4575283472122610548780),(967,3187055),(968,3285359),(969,80273342496875),(970,756685010740740136),(971,954843394345042004),(972,1643872141999194156),(973,132503634845858),(976,1134987379439861884),(979,139647775719556),(980,1080944183911415920),(983,80273342496854),(984,819735405523927094),(985,1035908187637710950),(986,684627416702812184),(987,1008886589873487968),(989,855787295776981137),(990,102266461036706),(994,1121499673590669445),(999,468430992672546863),(1004,1837535725022232626),(1009,810728206269186100),(1015,508963935651946513),(1020,3837386660635610390535),(1022,463901001544704022),(1024,117110136447123),(1025,62126970707985),(1026,73752813807609391681863740),(1027,1787980734951243780),(1028,391843406902665236),(1030,47833453633555),(1032,56630687506451),(1034,33539064520742),(1036,3837386668333064380454),(1037,495453140528414807),(1039,14647097629632178044934),(1040,4949452701289053749914950640992326),(1042,391843405828882440),(1044,77078356151936474907336882),(1046,54432000286740),(1050,1117012568181407864),(1056,31435871731119442756968455),(1062,7268841412844082880644),(1068,391859898503315476),(1073,8560329705973257527462),(1079,103365905580194),(1084,8560329705973257527465),(1085,16040648838),(1086,257507245719818251383861297158),(1087,1035926876180766772),(1088,4612172457768168833068),(1089,959366238378991749),(1090,7859263343234412232836),(1091,1116972980930379896),(1092,9408924972107674493094),(1093,6752319063033396625460),(1098,468422195371114503),(1106,382836208453361669),(1113,75262642858011976906588310),(1119,68725584339004),(1125,631424986976139917556459077794),(1127,127005875413142),(1129,727940178934492589958258294790),(1131,139100435513398),(1138,56631157776466),(1139,1139548160517644476),(1140,51682885672982),(1141,95118830026900),(1142,563009333223923780),(1143,108313439240333),(1144,382838957366747161),(1145,134152566751380),(1146,56631157776406),(1147,131401304367238),(1148,1071984270166614182),(1149,391843406298685460),(1150,17593863946257),(1151,67624126308374),(1152,51682885394454),(1153,34088551882774),(1154,50583374045204),(1155,130304812490844),(1156,84122774044758),(1157,135802303979668),(1158,1040433780048076967),(1159,1098994319703179412),(1160,2039932),(1161,936832844864536709),(1162,140198068535438),(1163,51682885673030),(1164,4464621033075656753200),(1165,16644014200),(1166,1015928),(1167,140200014823574),(1168,257522661221195369275287863317),(1169,140200014921878),(1170,1992356458997280194564),(1171,110620881945345169050697806),(1172,30240126828564),(1173,16712130646),(1174,32039854985043497118449708),(1175,134153036538003),(1176,1098995419684708499),(1177,846776247359185044),(1178,1148522370866495638),(1179,855784545856962695),(1180,12282306695),(1181,7010587006259187466388),(1182,84122639433780),(1183,1139529467276443796),(1185,47834460618772),(1186,11732570628726962143278),(1187,855784546259771542),(1189,9003002016999425859732),(1190,127554691555464),(1191,1148518522240155798),(1192,136905708339416),(1193,12617900199),(1194,16711843924),(1195,118758598451333),(1196,9371954905175142088846),(1197,34088551882790),(1198,544997684566949905),(1199,32039855012066195602448388),(1201,76171182140357687318487176),(1202,1067415241073754160),(1203,42374132388109499931057606114581168198),(1204,91812912316438),(1206,32989040255012),(1207,1121496924677243028),(1208,16711352344),(1209,140202498285778),(1210,76473561146692638153670788),(1211,1098977826827305021),(1212,135252212596886),(1213,139100503318675),(1215,62128917299292),(1216,122603130593372),(1217,62128917299232),(1218,137997098647612),(1219,13826056326),(1220,391843405828792327),(1221,62128917282848),(1222,1148555905367113890),(1223,508960088904769544),(1224,508960088904769561),(1225,30240126844950),(1226,3210048751038498021398),(1227,508933148923707417),(1228,508960090381033489),(1229,122058542899350),(1230,120960776315013),(1231,184665178586136593),(1232,563017029805252677),(1233,33853944816848729333661740),(1234,32040113316027771843190804),(1235,1098981675453816996),(1236,1148553160883421371),(1237,8892267485169498333326),(1239,120958897053836),(1240,382836208453320729),(1241,104466222489745),(1242,468418346409599001),(1243,1098981675453817005),(1244,32989040254996),(1245,508963939007643716),(1246,1134975279442591768),(1247,563009333223923732),(1248,468412848717242393),(1250,4169432557562009690129),(1251,756695457309204614),(1252,1098977826827509908),(1253,140199813054516),(1254,1139538264241578148),(1255,12617965744),(1256,391858252256043033),(1257,1099005867595505828),(1258,3837314625581896466439),(1259,12751183921),(1260,16711483432),(1261,414379000178581529),(1262,4612122915425703338009),(1263,391859901523484697),(1264,4612122919274128515097),(1265,9408965512754617868478),(1266,247715573369208839),(1267,238708374114467845),(1268,9002984002601855197205),(1269,423386199231766547),(1270,391851654179504150),(1271,391851654179504153),(1272,1044959372659425413),(1273,47833453846550),(1274,1148555359906676919),(1275,468430992404308006),(1276,1121531010141839510),(1277,9150593983434970022024),(1278,120958896734355),(1279,8892267487367984693388),(1280,936845491127328910),(1281,563000534983155732),(1282,16711598134),(1283,53332622442513),(1284,990910679572709509),(1285,75566940623001156706558099),(1286,14295687315),(1287,117110270509203),(1288,113260906021007),(1289,72543814246061062355009672),(1290,84122707066889),(1291,100615582810248),(1292,122055858217102),(1293,74357498236005667568926854),(1294,84122572750871),(1295,1121531562716471449),(1296,9187586561774139646105),(1297,120960977436820),(1298,118757524684821),(1299,563012082338537504),(1301,9408947493956987838614),(1302,990910679572709445),(1303,16711581748),(1304,8560113501852780404871),(1305,9187586565073144701154),(1306,3911142141423495266380),(1307,22541666271252),(1308,1121500773102272665),(1309,9371378387241522544716),(1310,495453140528291910),(1311,4058752127208035762198),(1312,508963937195270152),(1313,1148539964663128218),(1314,936845491261546632),(1315,136904701427878),(1316,990895283725566097),(1317,631419243840446821342454792354),(1318,103915996954748),(1320,1099008066617647141),(1321,1107994922022486151),(1322,1144046262788087982),(1323,990895283725705364),(1324,3837386685925653004295),(1325,954875284410507429),(1326,4058752127206894788649),(1327,3837386689776091324457),(1328,73753072152125359902728340),(1329,9076870067985173766183),(1330,1107986125593821207),(1331,118757524684933),(1332,972894630654935133),(1333,16711999704),(1334,508963937061052424),(1335,1098981675319574661),(1336,1040435979809603759),(1337,3837386685926659637270),(1338,47832447107091),(1339,1126004373065261234),(1340,140200014921894),(1341,103366240837765),(1342,1099002567047020653),(1343,131948912369735),(1344,9076843046387410083975),(1345,7969952822025031950489),(1346,5030646720749273548753976197185702),(1347,124807187701924),(1348,887266306565677081),(1349,124806717800596),(1350,9003029029250066129060),(1351,468418346275381265),(1352,1144046256411516969),(1353,56630687973398),(1354,495453140528324646),(1355,999903582626168977),(1356,1108016912255041711),(1357,1040435979809628310),(1358,9408965512753543889007),(1359,74357940935336641697374386),(1360,68726725238869),(1361,122058073038998),(1362,1139538264241643693),(1363,140200014946454),(1364,468430991934390280),(1365,8855391997672062066729),(1366,792725353370058887),(1367,1121500773102297223),(1368,12282282134),(1369,140200014946457),(1370,1130537662727880868),(1371,1121500773102297238),(1372,134152566751385),(1373,508963939007627272),(1375,1787959290313760772),(1376,15053052129185513554001),(1377,7822234720708013883476),(1378,1148555356550946997),(1379,623995533130310265679107096712),(1380,62129588469808),(1381,972861642084851847),(1382,1116994974048518160),(1383,1648378493358686247),(1385,34088551653395),(1386,45633893752854),(1387,999903580948406407),(1388,468430992672219143),(1389,3837386691973973729321),(1390,247725470047715335),(1391,139652608147660),(1392,1067415241476603984),(1393,792728651904958600),(1394,792728651904909447),(1395,62129588469840),(1396,16912310332),(1397,1747430194417139756),(1398,33853833920188962826453008),(1399,76171477301769266433286320),(1400,5172633493307947764658478781366352),(1401,262470492037476330044412821548),(1402,477416199211565100),(1403,8389484636),(1404,549493036112371767),(1405,68725651243067),(1406,88255421988844984502124548),(1407,20605184100368234123130370946324545540),(1408,1098981675453816980),(1409,30239858483222),(1410,247725470584791078),(1411,1918569481602930360324),(1412,68725651152941),(1414,468396903785332761),(1415,139100503318697),(1416,824258248618197116),(1417,17614360175956980570034520299795529732),(1419,1015915),(1420,2072688),(1421,1015920),(1422,468427692862652424),(1423,972894630118334617),(1424,22542136057876),(1425,74357461157846294518423702),(1426,468396903785209861),(1427,2029367050631890780169),(1428,139649855914000),(1429,1085481321462112396),(1430,16980033590),(1431,74357830281905344559374511),(1432,119860593524822),(1433,9408947493957323702462),(1434,68725584339012),(1435,14295687349),(1436,936845489248256133),(1437,906206264896267624863181963310),(1438,77078245480477032680317118),(1440,134153036538019),(1441,1130537659036631188),(1442,12148048020),(1443,16376045731),(1444,68726725247067),(1445,609136625549358428175966994566),(1446,990904630581035153),(1447,792713258406576263),(1448,110620808023233943598080039),(1449,1144046262788169902),(1450,2990405),(1451,262471701406067351385574416388),(1452,9408961004756541432034),(1453,119860996235415),(1454,53332622385169),(1455,468430991934488644),(1456,9187451443338951557268),(1457,756688860172288040),(1458,855780146803818641),(1459,14610298737422328496199),(1460,4169450606599229276177),(1461,12148162713),(1462,1099002564899086405),(1463,62129319985231),(1464,8855513613009849483408),(1465,118757524668551),(1466,9003056050848098713748),(1467,631423777164660390964994629766),(1468,9003002020299101733012),(1469,104466222522513),(1470,12752126125),(1471,103366241132692),(1472,9003096603038974386349),(1473,1080956277666684968),(1474,626471412470925673997687627924),(1475,1099008067021627556),(1476,32039855025580842439712786),(1477,689133216293068933),(1478,84122707042437),(1479,136905037242564),(1480,136904701411437),(1481,824251100920053800),(1482,12617908278),(1483,1121523314097315975),(1484,74357424264358147099312296),(1485,136905171460193),(1486,423386199232012313),(1487,414377900465627161),(1488,20771662150582959212592493219796893702),(1489,468430991934488584),(1490,12148162693),(1492,792724253858447493),(1493,508963937195335697),(1494,1315079681783144452),(1495,563012082338471968),(1496,52232909922324),(1497,77078245480477032680243350),(1498,136904700715105),(1499,103366241099924),(1500,441397847553171511),(1501,549493036447842323),(1502,1013427024415490181),(1503,544974042382540808),(1504,1067452079008948356),(1505,7969682571955213582406),(1506,77078097838972647616594086),(1507,77078245480481981489201327),(1509,761192459732680849),(1510,1076417492459208774),(1511,8744680027829260558468),(1512,1098977826827477013),(1513,81917643235378),(1515,84122572750983),(1516,117110136447129),(1517,12148088853),(1518,120958427021460),(1519,9003002018649833898131),(1520,92919001432197),(1521,1099005867930976420),(1522,1135039063399170237),(1523,1085480221950484616),(1524,262474118076930293647676858374),(1525,103366241099929),(1526,12148088985),(1527,563003285440184388),(1528,990910679573217476),(1529,8560239617486827618436),(1530,8560329682331811217544),(1531,9003096606887668105412),(1532,752158319288533062),(1533,1040432131183288470),(1534,959366238378950809),(1535,1121523864859762841),(1536,118761551241366),(1537,98410317651988),(1538,100617461989524),(1539,563003286044188752),(1540,262474118076966323544475885574),(1541,98967322140813),(1542,544996034964373574),(1543,100617462030484),(1544,423386197419933718),(1545,981901280825409620),(1546,954847243642388564),(1547,1144046262788145329),(1548,3209981195393813356548),(1549,1040435979809603750),(1550,47834460635158),(1551,9408911461862038323398),(1552,508963937866604583),(1553,423386199433338905),(1554,887308094182588581),(1555,2109625644049131880372248789434372),(1556,127006882062505),(1557,4612235519711314026566),(1558,307043285808356592219773968432),(1559,1842018980395655174),(1560,468400752277356569),(1561,131956831363177),(1562,423386197889835033),(1563,977398225181523992),(1564,1116976830227726456),(1565,104465886920857),(1566,7600914342913118437519),(1567,810701265482457140),(1568,563017029805056045),(1569,9150593983434970022036),(1570,9003029034199143522468),(1571,30829305680793252013326340),(1572,1837536825943253050),(1573,563000534513369133),(1574,131957436235919),(1575,391858251249369095),(1576,563003835598651442),(1577,307043285955930541509908742220),(1578,1571814550109012044),(1579,12550840489),(1580,824251650810216583),(1581,12752224305),(1582,32038674249289996760563716),(1583,74357719601440899416244374),(1584,9187437930889862357145),(1585,130306356584580),(1586,139100503318681),(1587,617050326306177060),(1588,1085494515132055688),(1589,563003285574426644),(1590,8854932610720404930640),(1591,990904630581239956),(1592,130857387352233),(1593,792726454156722215),(1594,1134986279256858705),(1595,8892402627796626940069),(1596,309519165960714326864380198953),(1597,990909030104334484),(1598,18135842874295424141901830),(1599,508967238012510256),(1600,609136625549358419928757354630),(1601,1008926177124515936),(1602,32039854985043494433767428),(1603,4058752127205888040982),(1604,107764153352301),(1605,130306893258900),(1606,32040076413534074370113612),(1607,1062977068563013765),(1608,3652847186496081797141),(1609,1918569482702643314692),(1610,14610298741271156154444),(1612,262470492295739758670963064836),(1613,68726724984891),(1614,1022421581635739802),(1615,391847256133115929),(1616,1652879341253935148),(1617,90713736257586),(1618,13826056343),(1619,4612235519711716900941),(1620,2292187139941694766760776815820844),(1621,4169428084752600719385),(1622,13826056329),(1624,3911169165220282744908),(1625,74357719596934552553308294),(1626,117108257243272),(1627,495453140528382039),(1628,463904850171043881),(1629,2535581007852476998544657566089262),(1631,9150593983436849094806),(1632,4169428061659769151513),(1633,57180980633668),(1634,463901001746030614),(1635,382835107062530056),(1636,103915861745684),(1637,104466155225230),(1638,3800421122591875735577),(1639,3837386668332997222408),(1640,9187451443338951557273),(1641,1012666387970130053185056866310),(1642,391843406298685457),(1643,562982392705753108),(1644,972861642219069575),(1645,122058542735495),(1646,423386197419933721),(1647,73753182904654541010337960),(1648,4612100396326377136153),(1649,8275502924779131608366257556463664),(1650,563003286044237904),(1651,116561924366485),(1652,17046667360),(1653,614085967153681758488101576789),(1654,4501446951832683716645),(1655,468427692728123400),(1656,32040076255883895471611920),(1657,3837386668332527419417),(1658,468418346275381273),(1659,2150079035656061487387155575750660),(1660,139105000063189),(1661,1144050660901912701),(1662,4575269945379467411500),(1663,68726725271643),(1664,123315045795675641727402016),(1665,3468402264857574121497),(1666,463918594066292755),(1667,103364428988509),(1668,4169432579004298559535),(1669,1842020078028251140),(1670,1015904),(1671,1148555360443678942),(1672,2109623168470694459698347409195012),(1673,123314344747337198741340236),(1674,14647106637931078631428),(1675,917611),(1677,1393962650317419330516323409272998214664077318),(1679,58829375438872),(1681,1144053405720977462),(1683,17047724128),(1684,468400752277233669),(1685,7181320242),(1687,139098422378520),(1688,135252682399907),(1689,122105344938054601393897476),(1690,15053020595191223533637),(1691,140204644991072),(1692,16912449632),(1693,2072672),(1695,140203907670214),(1696,26297162090371741957390355),(1697,3911155649473396965447),(1698,17614218285756137224461005804706177074),(1700,9150593983436983312532),(1701,139098422247448),(1703,391858252256043027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a54342cc531635 0x29d459281069283 0x7bc56789409293 0x1eac37f89491283) (w 0x141458b876f0e76 0x123405984a50a86 0x1a5407180cb0016 0x28469d852d0a5e)) (q (w 0x25041a340b3842a 0x1dbc18085970f56 0x12a42a18505162e 0x2c24680b3094e) (w 0x14b4297869501c6 0x2ce10a80a11a76 0x79c06f89450689 0x1d6c016834706fe))) (q (q (w 0x100464a87710602 0x23424a0c52d0a5e 0xeec4a0494595ee 0x85400580a1091a) (w 0x7a405984a3128a 0x2cc00580cb128a 0x854050852d0a5e 0x285c43b49418946)) (q (w 0x1b1c17849458fee 0x73e13681ce85e3 0x252446d8acf18a5 0x1dbc38286c70f56) (w 0x12942a185050b2e 0x2fbc07188d111c6 0x1234297852d1282 0x85405080cb0016)))) (q (q (q (w 0xd0c39b49418166 0x1c74391855b0c6a 0x13ac67f88bf039e 0x38c0658af703d2) (w 0x2754003802d0946 0x854050800b0e66 0xf9c68841cf891a 0x37406f84cd0c6a)) (q (w 0x2c065848d04d6 0x7a4275802d042a 0x854065800b0142 0x92443641e9839e) (w 0x1be42e8424990ae 0x92405081cf03d2 0x854065800b005a 0xc1440b41cf891a))) (q (q (w 0x7a60df882f1046 0x1cec39184430571 0x41c12486ff0e06 0x28d2124c0070002) (w 0x9ae37c84cd0886 0x1cc43a386ef06c5 0x8c01588d30e56 0x926124826b0006)) (q (w 0x19940a4867309b9 0x1fb442b886d117a 0x92607b8249103a 0x18542fb82b50c39) (w 0x138c285824884d7 0x123407181cf094a 0x85405080cb0016 0xf5426641cf9282))))) (q (q (q (q (w 0xae624682498276 0x1d6c1c283410d45 0x28d427586350eea 0x37c53a834503ce) (w 0x133422182b9160e 0x2c050848d1832 0x73c4a082150196 0x128c57b802d0946)) (q (w 0xeec4a080b31a72 0xb94332897681bf 0x173442b8d2b0d4a 0x142c69c41cf8b8e) (w 0x85405084e3146a 0x37c25289410166 0x37c1f642b9891a 0x28415c8443087e))) (q (q (w 0x1a0c57c40df842a 0x123468f80de8573 0x37e10a800b0196 0x1c1454980dd020d) (w 0x21821b1c02d0802 0x1c8c5d643e79396 0x2c1c38189d51082 0x32c005848d020e)) (q (w 0xac410f4107842a 0x137618883af038a 0x21dc0f282f31275 0xf9c1c382f109ba) (w 0x1a9c1ad81071a0a 0xd8c20c842118f2 0x141c5f781cf005a 0x3dc00580cb091a)))) (q (q (q (w 0x284296852f01be 0x24840714107842a 0x854065800b020e 0xdc4580410781be) (w 0x21a2178c877039f 0x199417886c9039e 0x3dc10a800b0dee 0x32c43e4107820e)) (q (w 0x29d452c82150016 0x37e08380df03de 0x46c0b4806b07e5 0x110c21f84cd025a) (w 0x142c0508bb1146a 0x85424684a718d6 0x37c635829101be 0x1fa436487f6820f))) (q (q (w 0x8540658107039f 0x1f8a065c0df18d6 0x32c37b41078026 0x37c10a800b18d6) (w 0x7bc56786848197 0xc043b783470f56 0x12a42a185050b2e 0x3434297852d094e)) (q (w 0x123406580e311a2 0x2cc10a800b0142 0x53c199400b81be 0x2ce53c87b08143) (w 0x2baa065c0490445 0x743d840df8dd6 0x743d040e38026 0x2c12087dc8523)))))) (q (q (q (q (q (w 0xc0636487e88483 0xd1e36486c71169 0xd8e4308b9f0fed 0x40c26ec6c910a5) (w 0x1a96364883a8d0b 0x30bc377c2e7189d 0x1c8e00586a48e0b 0x3ec0ad8b8907e5)) (q (w 0xc5c64486a68e67 0x2edc0ec866506b6 0x16f43328b748e6f 0x1a0c06f475b83b2) (w 0x24145ed82409083 0x1ef44c6824290fb 0xe6457782c3059e 0x1a0c2108cba9243))) (q (q (w 0x1c2c35186a7050e 0x1c14671493b86b6 0xebc49082b10fc2 0x1f6c2a082410cea) (w 0x1fd41cc848d17de 0x1b1c3f8893b0fe2 0x1f6c3fa87df17de 0x151c3994921891a)) (q (w 0x2fbc363885b1316 0x14b4490810310be 0xd8a399c48d0a5e 0xd8c399848d0602) (w 0x41a180c87d091a 0x24ea083c01d0032 0xc0245fc35b117e 0x21f41b187330d0a)))) (q (q (q (w 0x29ea180c905091a 0x2dcc0a1879506e2 0x150426c816d02e6 0x3dc33a849f0e46) (w 0x1a16246800b094e 0x6b4037c06f07e5 0x338c38d8c2f1712 0x151c62d872381fa)) (q (w 0x14b445f898b0732 0x129c25287fb0a5e 0x210c352800b091a 0x211c34288310d8e) (w 0xc040a9800b1092 0x51c04b87a88d0b 0x1b241538c430462 0x191c326838d0d6a))) (q (q (w 0x1ef418b836f0a1e 0x315c0ec8665176e 0x1cce29588230b26 0x191c32685d715e1) (w 0x2a2c18b85710752 0x151c0ec8665176e 0x123425283b91316 0x20121d4c0f70a56)) (q (w 0x2a2c1ad84a50772 0x22e40ec8665176e 0x3dc364848d0752 0xea436387328753) (w 0xea607b8675093e 0x51c32388f70545 0x6940d38359025a 0xb3c3de898d02f2))))) (q (q (q (q (w 0xe641d782c305b6 0x2e2426c8bc28e67 0x127c2a0852d17de 0xd1c46d8675091a) (w 0x1b1c07b885b01fa 0x201618086850752 0x2dcc0a180970fc5 0x127c26c816d02e6)) (q (w 0x1234399487d81ee 0xade15b81ac917f 0x1084200892d0e36 0x1a8c3538b090d06) (w 0x1234252898b0e46 0x24ee0a4822e9243 0x30bc63e826319c5 0x123417386ef0612))) (q (q (w 0x21d24a0c0fd0016 0xdd44a083991276 0x54c45f835b1242 0x275a45fc48d094a) (w 0x1e8439189210732 0x22fc00d8011002e 0x12944c5854710fa 0x12342a0852f0a5a)) (q (w 0xea40a9852b0cea 0xea640283010d0a 0x4b40b686c909b1 0x108451a8443099a) (w 0x129435186a709d6 0x1ccc1ad8675093e 0xea469b848d0a56 0x1c8e180868501ee)))) (q (q (q (w 0x1c8c402c6c91025 0x17942b643a98752 0x24b2391c5bd03aa 0x18b434184211896) (w 0x1c2c35186a7050e 0x2184391886f06b6 0x14b45f783b90eb6 0x20bc07b848d0a5e)) (q (w 0x1b6c45d472385ba 0x1c8e46e87230eb7 0x19d443ec5410db9 0x1a1447187230c1a) (w 0x7cc46348bf8752 0xd7411987390b6a 0x256c3738c7d03ca 0x9840ea82e70dde))) (q (q (w 0xebc4378381070e 0x15544ab4261905e 0x6440c68521015e 0xb6c16787bd02f2) (w 0x1b9a130c82f04c2 0x1ce451a8b8908f2 0xa1c27586830bb6 0xd6c38586a30d4e)) (q (w 0x1cdc43080fd04c2 0xb445f88bb0776 0x20bc39184a50772 0x123407b83a911c6) (w 0x98618086850016 0x4400b81bf0165 0x2412059c01b0382 0xe94117426184c2))))))) (q (q (q (q (q (q (w 0x1c5c15b87388603 0x2f2c5bb81a8856f 0x31640a483a51246 0x1ef41d743a98ce2) (w 0x1af4130447987ca 0xd8c5ed84a689d7 0x1486246824109d6 0x1556009801d0f29)) (q (w 0x1e9a342c0f71209 0xc4417b814703ae 0x1a14391c3151886 0x19d424f866106e6) (w 0x1a162a0800b1092 0xe1c4a2822b1875 0x8ea115c15310ee 0x34d239bc86f03aa))) (q (q (w 0x129411586ef185e 0x212424680f706ee 0x2184296852f0016 0x13ac69d89050d0a) (w 0x1f82115c2610a42 0x1c12130c84b0206 0x18b418444eb891a 0x1a162da8be28a43)) (q (w 0xa4600980190521 0x22fe3f4810310a5 0xcea290c5210d45 0x5340fe87a10a1e) (w 0x248c6988335029e 0x24861798671074a 0x24ee0e081bd062d 0x2f1a4a0cc4d0351)))) (q (q (q (w 0x35224a4c66f074e 0x262457f49618a82 0x4dc4b5c10102c2 0x2aea4bbc8750fea) (w 0x1af44bb497d8046 0x14142a2850709c6 0xcea4bbc22b0a5e 0x50c0a387a106e2)) (q (w 0x3dc33a88471886 0x2c24f89770d7a 0x25de11585070a82 0x141c35e89a50fe9) (w 0x284401849ad8456 0xe9c52181a7053e 0x11428781830146 0x4404b81d70676))) (q (q (w 0x310c0a181470f42 0x26b435e88470236 0x127c4bb84a90772 0x14ac0058675091a) (w 0xc611585070a82 0x248214fc1d9134d 0x141c1208977961e 0x31944de49ad8456)) (q (w 0xc418e89ad02a6 0x21a2018c22b0a0e 0x73c4ef89ad8d92 0x142c2718a350886) (w 0x235c4decd370456 0x3ec3ae85f69387 0x12a43c8828d0202 0x1e243c68615185a))))) (q (q (q (q (w 0x1d24298841b083e 0x173c4ef85d70886 0x12341be83610d52 0xc411584e309fa) (w 0x270c33086890d2a 0x1cca1b0c031137a 0x1b2441d881306e2 0xc4295800b091a)) (q (w 0x764342436186c2 0x161445745cf8cca 0x111c19a81e5040a 0x19c451a83a50886) (w 0x8ac271850b0d0b 0x2c41d836105e6 0x2c3c45c47898062 0x2c41d83610f12))) (q (q (w 0x110c60e47898062 0x138c491812d146a 0x1e46179822b0a16 0xe8c3bc850f1265) (w 0xd840188790937b 0x2c35d88468063 0x1e4609689228d77 0x1e2401889770d75)) (q (w 0x142c51a403186c2 0x8ac1b0c4e30a0e 0x1e264ef84430d77 0x1514282896b1349) (w 0x277c221813709c6 0x8ac28384dc92d7 0x2e406849778062 0x25dc35e885e9387)))) (q (q (q (w 0x81462640318062 0x1a1434e8c0292ef 0x111c27183470c2a 0x1e244348361087e) (w 0xc417f87e9117e 0x141c005883b0a16 0x52c49b46858456 0x43408c87b6926f)) (q (w 0x2f42b987b693af 0x6a4385817702fe 0x1ccc0968399034a 0x123435d8443099a) (w 0x204c005883b0a56 0x15ce11585070d0a 0x97a342cc29115d 0x1f8235dc2c705a6))) (q (q (w 0x1cce17f8261134a 0x1b9c1a283491a81 0x13ac18684a9005e 0x1c4424686ef05ce) (w 0x1fc42f78c528693 0xe9434486b90d6a 0x14ac08184eb8fea 0xd2439986710a86)) (q (w 0x141464a852f0b2e 0x1c46018822b09c6 0x14bc29589a509d5 0xd2439987110ce2) (w 0x150c2828c950b2e 0xc411584e30a5e 0x1c4609b885889d7 0x107c271813d0e91)))))) (q (q (q (q (q (w 0x13ac45f848d0952 0x15cc01882ff0456 0x1af41d48846827b 0x13ae0bc825e8753) (w 0xdb40ca8191014a 0x1d2635e88748e67 0x14143b983490ae6 0x8ac271852f0b2e)) (q (w 0x24e43d048598062 0x43408c86bd108e 0x25dc35a43a98752 0xe9435c891f0352) (w 0xea442c46b98292 0x14ac2b9813d0016 0x19c434486b88753 0x20ec09e852b10d2))) (q (q (w 0x15cc1d488b90016 0x1e3461784a8827b 0x138c51a8531083e 0x1e141a487808d73) (w 0x1bbc27186b90bbe 0xea409e8785891a 0xc6018822b0ae6 0xc209ec71d0399)) (q (w 0x13435c40318d92 0xea666183f507da 0x24a436f835f0279 0xea425183bd0dca) (w 0x142c2718a35087e 0xa7e332829e827b 0xe6c12f457386e2 0x1614463439b8742)))) (q (q (q (w 0x4b419981e5040a 0x110c22384cd070e 0x21dc115848d06c2 0xd8600580311092) (w 0x4f21d0cc29118d 0x28d422184cd0272 0x12345f688610dde 0x142c005884909c6)) (q (w 0x1e243fb822b0a0e 0x1e9a09ec03106c2 0xdcc537893912f6 0x238c430866105e6) (w 0x269469d436190ee 0x2c42483610206 0xc43fb813d11c6 0x1e9c04889fa86c3))) (q (q (w 0x258435cc119021a 0x19d424f85410292 0x2c424836110ee 0x348c47146e58062) (w 0x1e260188361027a 0x28ec20d841f0751 0x2184372848d09c6 0x1e3611580310f12)) (q (w 0x1b3c3438ae111b9 0x1dfc1d487070946 0x1b9445d81530bbe 0x110c2668447087e) (w 0xd843c488610f1a 0x8ac018813d11c6 0x25ac6934361891a 0x4f4471822b0fee))))) (q (q (q (q (w 0x1c8a1d4c3610062 0x2184330837d0236 0x14142cb8c950692 0x19d424f85410a5e) (w 0x2c424822b09c6 0xd84018813d11c6 0xdf45f543498752 0x212409e88e30752)) (q (w 0x21821d4c0310016 0xd841a483a90f0a 0xc61158031027a 0x249209ec92110e9) (w 0x153401680511a06 0x241406e84a50992 0x4f2028c48d11d2 0x1d3c28382410d7a))) (q (q (w 0x14601880510a0e 0xe4c11782cf16f9 0x40c130812d0fb6 0xbfc1208c6b11d2) (w 0x2e7c35e87f4827b 0x2df209ec48d027a 0x34c417c822f0f7a 0x1d243388387126a)) (q (w 0x904115c8e9025a 0xc4028813d0a0e 0x4f6246831e80a3 0x8be2468485094d) (w 0x906251897d1925 0x34bc1208b891285 0x8bc27f85070fea 0x308c474813b0272)))) (q (q (q (w 0xc424680510992 0x4f4283874a845f 0x23a409d84c9045e 0x146018848d00a2) (w 0x310a09ec12d154d 0x8be24f890501ee 0x23a409685410cea 0x8ac35e88468483)) (q (w 0x8ae12085070016 0x132465f874b10bd 0x23a4096813b0d7a 0x150433a848d093e) (w 0x14411582410a0e 0xc447440518062 0x26b409e84dc8457 0x73a09ec0510456))) (q (q (w 0x144018813d1846 0x73e09688e8827b 0x19d424f86c919d5 0x9060bb81a28457) (w 0x1374018822b0279 0x5dc3f1413d80a2 0x5a40d180970122 0x14f464141a38ffe)) (q (w 0xf4c342422b8a76 0x308c43484c90796 0x20ec018848d0fd2 0x310a130c0510016) (w 0x127c1c9893713ae 0x73c005883b0cea 0x13242818d44863f 0x3dc18584a70952)))))))) (q (q (q (q (q (q (q (w 0xb9c35e8c431172 0x127c0e7831f10d2 0xc41308675091a 0xc2a028c13d00a2) (w 0x1b24028413d9a8a 0x2e246488c5080a3 0x73e1e68245094a 0x292a130c2fb17f5)) (q (w 0x97c48689490c92 0xd2600c8554863f 0x2c42071c01901c5 0x23a409689e103b2) (w 0x2c4248c2310ee 0x12a45c484c886c3 0x13fc08188e90262 0x22ec1b0836310c2))) (q (q (w 0x14401887f7091a 0xc4c11389ce86c3 0xc6c0fe86370a1e 0x23a409683871562) (w 0x21dc417886105e6 0x2c42487f71846 0x8b4113856e86c7 0xebc31b8643045b)) (q (w 0x4f4172870b066e 0x13242a0882f0a06 0x40c25483b9070e 0x2ac40fe848d173e) (w 0xd841b188e9025a 0xc43fb8c2310ee 0x33a4028800b1092 0x4f602883610a82)))) (q (q (q (w 0x25c04885930f4d 0x23a4096811b02d2 0x212409e803110c2 0x310a1b0c0510016) (w 0xc4474812d0d72 0x4f4028800b1092 0xe8209ec49f0cea 0x2c42483cb07a6)) (q (w 0xd8e24688770992 0xb9c08286e7039d 0xd8c26481390dde 0xc41b088e9091a) (w 0x140c5c441cf80a2 0x13240e784a9094e 0x23a424683630272 0x150467480510062))) (q (q (w 0x186a018c051027a 0x194443c40518be6 0xa3c0fc413d97f6 0xd8653a8345039f) (w 0x11e21b1c2051835 0x11e60c883a982f2 0x2ba242c3af059e 0x6341d7843505b6)) (q (w 0x10d61d483e508f2 0x2f5a23cc35904bd 0x50c12044a38122 0x13fe1de8c988483) (w 0x140e07d810106fd 0xfc2120c01b0481 0x14161ea84cd0092 0x155610385b5046d))))) (q (q (q (q (w 0xc222cbc1bf1561 0x266c12f45df84da 0x1b9c12246858736 0x12a425280fd020a) (w 0x7045fd88168d0f 0x4f62db813c8d73 0x732367c72d0ee5 0xc3418586e584d2)) (q (w 0x106e20d83ec8e0f 0x22f2391cc291179 0x17240f282050b02 0x206c39147498b96) (w 0xc441f85cb0b92 0x173c45e47238016 0x20fc2e585c91036 0x1d2e1dc800b0062))) (q (q (w 0x1d2c3328bd10951 0x172c2e6863505ca 0x215c246800b107e 0x2419744a98062) (w 0xb942e4881b0e46 0x18d4173886d0e92 0x12a42e5848d0b9a 0x26018800b107e)) (q (w 0x6f43ff896f104d 0x53c0a688868017 0x12a650d85948063 0x29542c847238b72) (w 0x97c07583588e93 0xcec31c81d1110e 0x80c2878b010622 0x26f418d833503fa)))) (q (q (q (w 0xc6e17988e10ce2 0x15b43a5c29d0089 0x8c0168aba8e9f 0x37e13780de8eff) (w 0x23ca18dc0f70635 0x3dc179831b0cb6 0x1e16517885c8637 0x2407b800b0636)) (q (w 0xc6e2958a9c8017 0x251a3c4c48d1525 0x31340d3478d8736 0x23a6656823890b3) (w 0x295422a825f05a6 0x16e447c88790556 0xce417c86510666 0x141c25348f38cda))) (q (q (w 0x2414366885e920b 0x217424686d910a6 0x2e004800b0ae6 0x221a2b9c1d51399) (w 0x10d2490c143028e 0xcee1b8833b1266 0x2b12499c5fd0b21 0x8ea49bc25f131a)) (q (w 0xb0c49b4939858e 0xdc41cc83af059e 0x258629d88349287 0x23824b5c08f15c9) (w 0x250c470496f8d92 0x15aa4a1c009104e 0x97a4bbc5e10b7a 0x10b41e4497b939a)))))) (q (q (q (q (q (w 0x1d44543897a92fb 0x8dc11d829b06f6 0x155654085548ea3 0x24e24bdc1430f61) (w 0x2443d349398b82 0x1afc35d823b134b 0x10bc2f645c18b82 0x24e24d6c56f0ad6)) (q (w 0x26b22e0c5c1012e 0xde417b85c10b7e 0x2a2c18b850f06d2 0x196c08d893b0622) (w 0x15aa1b4c94303b2 0x143c18845c198c6 0x1b9c64a49398236 0x7644a687509277))) (q (q (w 0x2441db89748ea3 0x7642c98751012e 0x250c32d849f0b7e 0x19ac28a436986d2) (w 0x15ac0208c628a2b 0x191c18b80418ade 0x1b6426d45938c86 0x7642c9867d0ea3)) (q (w 0x250c32d849f0b7e 0xb444b5436986d2 0x25ae36188c69287 0x1f5a4bac5d91975) (w 0x50c3f149ad8356 0x273624684a4937b 0x32542a549cf8a0e 0x1e2409c813b0dce)))) (q (q (q (w 0x2b824efc50710aa 0x2e6c5c789e18bde 0xee41dd83bd13be 0x1afc42d8471139e) (w 0x212c36c885310c2 0xda442e885f0016 0x4dc3c4400b8012 0x24366885c8d7f)) (q (w 0x311a005c3690016 0x181435a43699842 0x273e1e486f08c0b 0xfca4b0c53d12c1) (w 0x1aec47449df810a 0x4f417c88f908aa 0x230a09ec20517f6 0x261a35dc48d1526))) (q (q (w 0x313435a48e98bfe 0x81439149fb8352 0x286e1cd88b28e47 0x206a514c3d3147d) (w 0x51c4bd4a3b8c52 0x51c0a187a692f7 0x296607b8a02949f 0x2fec19986b111f1)) (q (w 0x258a358c5b9040a 0x15ac1d8842f012e 0x28c432882fb0ade 0x8dc14d821294f7) (w 0x1c2c1d742138476 0x286c4a382cf0537 0x6640c84a9d8722 0x25bc45b4199890a))))) (q (q (q (q (w 0x2b1a562c009157b 0x13fc3434ac78aba 0x2b4636188ba8d0f 0x2b165628ae18db2) (w 0x2542572c5b517e9 0x255c49049518b7e 0x242a0849f09b2 0x255e0048ac50fe6)) (q (w 0xc9c575c28f15e9 0x255a57ccc9f15e3 0x237c283848d173e 0x255e004800b158a) (w 0x237c2838541045d 0x243f98957158a 0x141c005848d173e 0x8be562800911be))) (q (q (w 0x84a3ccc7990bb9 0x84e32b81db158e 0x1234297852d0d0d 0x255e2388c068d0f) (w 0x29ea563c1490fed 0xb3c1d782790b7e 0x165c4fc88b3066e 0x8bc33686d70722)) (q (w 0x8bc3618ac70fee 0x25c2df82128b2f 0x1fdc0a381430f4e 0x8bc36186d70b2e) (w 0x23dc50c87a68427 0x5a45e584a3012e 0x25ac5cd84a701ee 0x1e26283848d0f12)))) (q (q (q (w 0x1e2409c813b0d0d 0x1b0c005852b10ee 0x2b14283822f12fe 0x165c46e82130fee) (w 0x247411786d70d86 0x277448e42138012 0x2b1400580090426 0x1ef41d581ba8427)) (q (w 0x8be08c89208377 0x1c8a1cfc39f1335 0x63a2cbc14f0cda 0x74c1cd468782f6) (w 0x1e261af8aea8e47 0x8ca459c72d1929 0x2bd24cdc1bd037e 0xf6464249f986be))) (q (q (w 0x7d462e43dd87ba 0x29ee34a891c9433 0x652109c0090426 0x24cc12f4ac586b6) (w 0xe6c19e865105f2 0x9a467e4ac78ce6 0xfca583c34115ff 0x29545cd4b0b88e6)) (q (w 0x14ec29e80e2961f 0x6f44bb882281c7 0x2c462398a8e92ef 0x2d2a58ac087131d) (w 0x6ac4cf487b90f6 0xcc60d58330933f 0x234c112872d035d 0x2cfe1538332962f))))))) (q (q (q (q (q (q (w 0x78a5bac17711d5 0x1ef411c4b7784f2 0x16ac46e4b7d929a 0x18042c84b899092) (w 0x216c2d58830973f 0x1ef44868232974f 0x157462b81d90ae6 0x2f0e2d18008975b)) (q (w 0x34a3a4c7490b29 0xb744cd4bc78176 0x26c437288f09337 0x2f461c88d309793) (w 0x2c6a388c1030e21 0x1a5453d80090b52 0x97c4868b9e97ab 0x17ec56f4b9f8cde))) (q (q (w 0xb345224bd78bf2 0x2f6e3398c5e948b 0x97a121c24304bd 0x2f8e324868d165e) (w 0x2f1a5f5c5b1170d 0x2d4c12f8609014a 0x2f1e1cd844896a7 0x90a5f6c14902e1)) (q (w 0x90e35485e90736 0x263a038c07102c1 0x16b463f45e980ea 0x2fd630081b897df) (w 0x27d25fdc39f04bd 0x17c46544c038bfe 0x5244a089f4980f 0x29c21c4941874a)))) (q (q (q (w 0x30760e383089833 0x12720c8c22f0321 0x88a079c0f309f2 0xab465944f980ea) (w 0x3052156c0c1017a 0xbcc4414c15823a 0x25ee0a4897a9847 0x25da521c53d1485)) (q (w 0x19cc59749778386 0x30b62d28cce965f 0x3502465c6711195 0x143c49b4c3b85de) (w 0x164e31b8592926f 0x2eb24bac5c712e9 0x17246034bad8b6a 0xab615282ac980f))) (q (q (w 0xd8240cc1f31031 0x16dc09e4007800e 0xd861ea8726827b 0x2e12121c65d0485) (w 0x4a418886610a4a 0x19744bb437d86fa 0x1c9e24a8c3a8cc3 0x9024bbc5cb1a85)) (q (w 0xdb41214241821a 0x2b265648ce28487 0x32125c2c1dd0735 0x230261dc46b0102) (w 0x29aa628c5ad0b4e 0x15cc12f4c5989b6 0x317e12186490d1a 0x318e320864d0679))))) (q (q (q (q (w 0x30a409e84551949 0x2a5c3424c6598e2 0x8341da46858736 0xfb461d83f0952f) (w 0x32842fb4c3b8b5a 0x321627f8c3a98f3 0xc32644c17b0349 0xe9c3024c918392)) (q (w 0x17fc5ac46058a7a 0x6525acc55d0b66 0x16ac45a4c9391de 0x16944634c979076) (w 0x16bc5c14c999092 0x32862d788489707 0x32a63218651066d 0x168c42a4cad8292))) (q (q (w 0x32ce0a787a6995f 0x2e7a65dc5a310d5 0x1de460d865105f2 0x2fd462f4b9f840a) (w 0x11543ed85190fee 0x21c228ccc2918e2 0x16a442d4bf58b52 0x26f60a389bc98bf)) (q (w 0x7ea638c2eb0619 0x11ec2ab4cbd8096 0x32fe4ea8b168aaf 0x12da667c6bd0fed) (w 0xf1c4f88ce3807e 0x7040df833899d3 0x340e590840899d7 0x34165ea85251139)))) (q (q (q (w 0x343635e8bd51139 0x2c5e58b82e90619 0x194c35485610b29 0x2d419e8c6312b2) (w 0x15744ce87a9041a 0x1f44507865f0ce6 0xcf40df8a968ac3 0x12dc25a81270ca6)) (q (w 0x137c2b08abb0772 0x343432f8a0f0b5e 0x150409681591a0a 0x1af436886730356) (w 0x340c1bb83910cea 0x2cb42048a3714f6 0x283e104825e8ac3 0x234a2b0c561199d))) (q (q (w 0x1b8c3948a978392 0x2f1a681c7150e26 0x652675c67319d6 0x6a2682c0a3024e) (w 0x1b4c4474d0d8176 0x2c8441d4d1197aa 0x325c68181b09a33 0x214c41d85750da2)) (q (w 0x7ec14382429a07 0x1b8c0f2872b18c6 0x2c5c15e81c90446 0x149436888b5192e) (w 0xe4468c81591a06 0x22c4688812d0262 0x15d441d82fd1026 0x28dc53d856110a6)))))) (q (q (q (q (q (w 0x18720fdc5611076 0x7ea121c26d04c6 0x352c2b088d70da6 0x1ae447941fb8ac2) (w 0x158610285750d62 0x320211acc170469 0x1852358c2050ce6 0x76c4f846b988d6)) (q (w 0x115411a483b8aba 0x23e41868879038a 0x8d610282e50ca2 0x194411a8a810d61) (w 0xecc43c42358ce6 0x29940af46b1876e 0x6ec11c806b046a 0x81433986d10d7a))) (q (q (w 0x2f442da86bd10c2 0x8d659681fb0ce6 0x5d6276870f02e9 0x1462387c2e90615) (w 0x8d43f081fb0b6a 0x1cac0ba84ca83f7 0x311c0fc84950e4e 0xa3c039807f0682)) (q (w 0x327c19388251372 0x1bec0bac13705ce 0x7e610a81fb0aea 0xb9c4948b2702e9) (w 0x20244184235826e 0x15d40fc8825046a 0x4544fe41f983f6 0xabc27581a683f7)))) (q (q (q (w 0x8d6241844f089a 0x4ec1938053099d 0x7e60fc8cce89d7 0x164422a8019130d) (w 0x12f448683c10b2a 0x1904325868d0d16 0x14662da855d0cbe 0x105400c801d0761)) (q (w 0xcca345c3c70782 0x1cc0b0468d80ca 0x21e624584ca8e4f 0x16b455d84df1459) (w 0x10641f848d78112 0x1c609a807091e7 0x12393c1350e4d 0x16b467a4005838e))) (q (q (w 0x161738004921b 0x262c3d18357124d 0x56c371837f0996 0x2aec293850502ae) (w 0x24fc25b848b0772 0x3dc2d4847109be 0x14942a080f901fe 0x7e42ba88e111ba)) (q (w 0x25a20fcc6bd1a76 0x1af444e450585ce 0x7e63688bd503f2 0x1bec0fc86951221) (w 0x1be23a806e83f3 0x422293c4930995 0x27f636f89278dfe 0x28b64fe802b0611))))) (q (q (q (q (w 0x1fda2c4c4950b11 0x125426541f983f2 0x27f251bc9fd0df2 0x79c4ad4a6581ba) (w 0x7e635e81f894f7 0x1eda130c14504c1 0x221a58bc1110242 0x4ec56e4b27878e)) (q (w 0xb9c51689b895bb 0x154e2a981a8945b 0x2cb632286530669 0x267a5e8c62f0991) (w 0x2143e94c17826e 0x105424c86549903 0x239220ac1c10386 0x2145854c978c66))) (q (q (w 0x340e32584b49617 0x231a688c1230629 0x7bc4f74d1987a6 0x7bc1e989ee9a3b) (w 0x82c1f0859893df 0xd6c5e94d1f8c06 0x348e07b815e9a43 0x97a692c13702c1)) (q (w 0x32f410f42cd859a 0x349e1e98820997b 0x33340f78a7513f9 0x26e459282e715ba) (w 0x16244fe4d2d83de 0x2a445b487d69a5f 0x11cc3e84d3191ba 0x34de1068c1a9a6b)))) (q (q (q (w 0x12f25a0cb410ffd 0x17fc41e4d398246 0x144662a85109a7b 0x342a62ac08d02d1) (w 0x16242ea4d4180fa 0x175448084ea8bab 0x279a6a1c58906fe 0x2041df4d4580fa)) (q (w 0x351e238898f07da 0x9ac2fb823d0f15 0x1d7c3d18d4707a6 0x314c2e4873b0e8e) (w 0x260c58d423d88e2 0x8f458d478b8d2a 0x1a543c5852f0a5a 0x1eea3c5c40917aa))) (q (q (w 0x20bc698838706ee 0x1b8c19f8a750d7a 0xf4c13587a30e6a 0xfb41c180810436) (w 0x18341fd83f719de 0x187415d82b5083e 0x2c6c23685510846 0x11b6204878b0d2a)) (q (w 0x11b43c5c6d11705 0x20440387a488db 0xee42118abb04d6 0x124c26284bd047a) (w 0x20841e983cd0916 0x351e238854b09fa 0x6b431a87770e29 0x2f1c43b4d4985ce))))))))) (q (q (q (q (q (q (q (q (w 0x54c06280a51a92 0x352609688c7105e 0x2a3c2eb8a510449 0x2a443eb8d31010e) (w 0xc346a186f894a3 0x2aec3d6821d0102 0x175c20f826b0c3a 0x19fc27386a9047a)) (q (w 0x132c5288d490c5a 0xf4c463855d1a8e 0x208443083cd07aa 0xddc08e837d032a) (w 0x54c32f8bd50d2a 0x8f6238854b09fa 0x15c42b6855d0b85 0x8941dc85d7038a))) (q (q (w 0xaf40438a8f0c3a 0x11b411e8b1889cf 0x8f636886bd0812 0x1e8c10d858304d5) (w 0x1d421086e30c3a 0x13044c783ed0102 0x1be6297862f092a 0x51c0308cdb00d1)) (q (w 0x1e9c1ca80b9011a 0x47468282410e66 0x139c3eb852506ee 0x14ac2a38b1b105e) (w 0x1a5435e86d1047a 0x102423686750cbe 0x1a636f875e80c3 0x235c463812903f1)))) (q (q (q (w 0x13f42a087f71956 0x1af442484710a96 0x348c46b423d8cea 0x2244c88525098e) (w 0x2c64424823d0fee 0x150433a80610d7a 0x4843f140618f16 0x10263bf89fc847b)) (q (w 0x26ac0db80bb0c15 0x1ea20dbc6270132 0x66425181fb17c2 0x1984292811d06ee) (w 0x128c5f087a688db 0x20bc08e819903f6 0x152c4dc84fd06b6 0x1af423684710812))) (q (q (w 0x1b442c4815317aa 0x11b617384eb00c2 0x6640fd8be10fc5 0x2edc5a084a30a4a) (w 0x2f54236893d06ee 0x231a236c0610cbe 0x21da09ec877027a 0xf4c35e83a18742)) (q (w 0x13f408e88210796 0x197c58c84710a96 0xe6a236c06108da 0xb7c0db460b83aa) (w 0xb7e09c8d14836f 0x31b2330cbd90df5 0xefa399c5c70b92 0x1dfe1f983ed004e))))) (q (q (q (q (w 0x131c1e98acf064d 0x1d8c3d18c530efe 0x14b42978c950e8e 0x6640b4478b88e2) (w 0x1ac27e811d06ee 0x1e2c2388cef0aa2 0x1af446a88dd105e 0xb9c3688bd50d2a)) (q (w 0x184330846d00c2 0x1dfc3b18c948333 0x15441f6841f0cc3 0x11cc0db87d691af) (w 0x4f41e988d708c2 0x2f542de85e118ca 0x21dc0a4882f11aa 0xf2c1e983a0827b))) (q (q (w 0x235c23888dc836f 0x6dc46a8bd5027a 0x11b403081990d7a 0x1b8c24a8d4e827b) (w 0xfcc013808b0dea 0x22e1e985c507da 0xfcc063842112b9 0x6661e9808b07da)) (q (w 0x20ec08e83770869 0x231c2ae85b50ae6 0x1a5458d878b0332 0x54c030821517aa) (w 0x20bc46a813d0a8e 0x666173846d0d7a 0x1af40cc837d10c1 0xebc1dc822c8333)))) (q (q (q (w 0x2ac41b683ed195a 0x151c32f81b7070e 0x14ac0a48aa3105e 0x66423686bd10ee) (w 0x73209ec13d00c2 0x3e41bf41998056 0xf4c46b41b781fe 0x4f609e8cce845b)) (q (w 0xe1411f834118f9 0xc9c371828f0ea6 0x21841738c9f01f2 0x2624011882f0676) (w 0x4dc0ae816101ee 0x1af40308215027a 0x2184094833a86db 0x10ac11a433b905e))) (q (q (w 0x79406b80d10da2 0xe040478943016a 0xb9c64f87a7064e 0x14940fd82db1a0a) (w 0x20bc3eb833b06ee 0xdb409e81370356 0x8d635e80610a82 0xcee31784c10afd)) (q (w 0x1f5c16d8377075d 0x11dc1d0c38706db 0x8d4030854f1632 0x14bc288446d8d7a) (w 0xddc62d46f58a5a 0x154437a84230c3a 0xe1c46a8bd50d2a 0x1bd423b836c8deb)))))) (q (q (q (q (q (w 0x18435e83871632 0x32ca1b6c46d046a 0xe1c4d9446d829a 0x1af41d046f58fae) (w 0xdb40d5823500c2 0x16a446e413d827a 0xdb6619813c846b 0x30cc2d488231759)) (q (w 0xdb6368836c8743 0x26416d894d0e6d 0x65447385e7015e 0x149408e83770a32) (w 0x157441d81f90ae6 0x166c030836d0742 0x2702030c6d1027a 0x12644b9413d87a6))) (q (q (w 0xe8656a8a9286db 0x27aa28cc1111349 0x204461345e7892a 0x18469d473787a6) (w 0x28fc190858480c3 0x1d4e2b383188643 0xf8a3c5c3c70ae1 0x1e2a46bc3c71296)) (q (w 0x13cc294478b83c2 0x252e2d488c891cf 0x1cce46484710e65 0x15fa4a6c4710c29) (w 0x115c0d449738b4a 0x172c2e48c0c88af 0x252e4a587328b97 0x33da4d2c9750d41)))) (q (q (q (w 0x9144fe49ab83ce 0x14dc2ab42458dce 0x270621085dc8aaf 0x10fe220843f17a1) (w 0x3fc4d58abf064d 0x8e2220c2e701f2 0x15406149eb8cf6 0x59c0d281a108b6)) (q (w 0x163c033820e8187 0x191c53b420f8b22 0x70c32a46418c82 0x2c8c12f4a518382) (w 0x2f544284a8f8736 0x2f543cb4acf909e 0x17bc5424ad580c2 0x6fc5074a858796))) (q (q (w 0x304a507c55d0b32 0xdb258ccb3117aa 0x167c5af436d8a2e 0x2d062ed8c7c9647) (w 0x2d7e0b0802302b9 0x215c428800b1279 0x94412b82e2975b 0x34fc033830497a3)) (q (w 0x30361af8c1c80cf 0x27c251bcd2f146d 0x241a609c1e11516 0x2a2c188857109fa) (w 0x199c0f083c711ae 0x241e280840091af 0x210635388410d3d 0x30764338bd510c9))))) (q (q (q (q (w 0x15ba273c47509cd 0x1c2c0ca4c278b66 0x11241558bda98a7 0x25d262dc24d0412) (w 0x27da632c6830d02 0x301c30a4c6d8a56 0x258e01b8962995b 0x8dc51880970d61)) (q (w 0x223a130c261040a 0x2b3a358cbd500c2 0x1ba2518c85100c2 0x16ec32b856f1782) (w 0x6fc5878a46959f 0x5c254425584aa 0x1322254c1c3037e 0x106a587c49309c6))) (q (q (w 0x1a3c20a441b883e 0x15c434583c1082b 0x147c0ca4bc18bae 0x333e1e783ec9967) (w 0x129a40fc0fd103d 0xfca67bc0fd0922 0x6c3d74d158b46 0x3452691c0170022)) (q (w 0x5a400f806b08e6 0x5c008801b1796 0x34be00b8c149797 0x12dc03583b91551) (w 0x5ae269851f02d6 0x2aa63ed83d31795 0xf4c52e829715e9 0x1e5465c8c0d1a5a)))) (q (q (q (w 0x34bc0b588131552 0x6c03085a31056 0xb9c40e80170022 0x1fea0b5c49f0fb6) (w 0x13546004aa98b7e 0x5ae3ed816b104e 0xb9c19381ef1551 0x12544fc8ba09553)) (q (w 0xf4c54984cf0c56 0xc9419385c503e6 0x2aa444380611056 0x207400b80110036) (w 0x348c0b5812d05ce 0x290400f49f98b36 0xf4c16d806b1046 0x1fec1198b7d1336))) (q (q (w 0x6c2d1832703de 0x6fc0de80170022 0x1b0c417425b84b6 0x27e412d899b904e) (w 0x348c173816b025a 0x202c5e1899a82d7 0xcca0b5cd2302d6 0x5ac3d8839112f6)) (q (w 0x6fc00b80110036 0x2f0c3d7416b8fb6 0x1ffc3ed8bfd1016 0x440e081bd02d6) (w 0x2d1a12dc0170036 0x1ffc12d88270cb6 0x17c448c416b82d6 0x8c415882dd1046))))))) (q (q (q (q (q (q (w 0x1ea212dc1bf037a 0x1e5452e85f10d8e 0x168c68a806b04b6 0x4400d86c3110e) (w 0x5ac1e78463002e 0x20bc402882f0166 0x70c0de89d28167 0x1eca0b5c56b0bda)) (q (w 0x29e4417425b9526 0x133a402c1bf0382 0x20143d84919879a 0x201600b80110036) (w 0x9545238b59130d 0x1eca12ac1bf002e 0x6c306825511ea 0x5aa4bdc0170022))) (q (q (w 0x5ae0e181bd049e 0x2041fa8b6d04d5 0x1eac0b585b50f2a 0x14243b9876f100e) (w 0x124c267854b079a 0x1a5447a84cb102e 0x20740e181bd0c1a 0x243cb866308e2)) (q (w 0x444bd88870b52 0x20aa127c0170036 0x25ec443824f15aa 0x93e00b80110036) (w 0x6c56a8255104d 0x205a403c0170022 0x93c09b80b304aa 0x18d24bdc60d100a)))) (q (q (q (w 0x25dc4dc82e70d36 0x2dac41087e3098a 0x14042048c150cc6 0x1e5c2a584fd0a12) (w 0x25ec44385a90012 0x2cc40b88071056 0x4dc09d81390fb6 0x70400d860d049e)) (q (w 0x201423880170022 0x5c00d80110f5e 0x5c22b89868383 0x1a2c2b8424f8a56) (w 0x7c2eb80bb0813 0x15140d581a90d3e 0x6f400b80110036 0x115e331852b0386))) (q (q (w 0x115c2a889e911f5 0x198c528867f0d1e 0x17fc2eb84088fb7 0x17bc40b84098c2a) (w 0x122c24c86b51526 0x54409b87db0c96 0x4400d87b509be 0x15040e181bd002e)) (q (w 0x166c295831d08e2 0xe64306866302d6 0x201469186750382 0x2f0430a47db9056) (w 0x6a42cc845d0bde 0x70c0df81bd049e 0x93e331852b08e2 0x105620684070829))))) (q (q (q (q (w 0x70c0de85ef0811 0x1be449d44098cc6 0x13340408075092a 0x10242cc83cb07e6) (w 0x1e54127812d082a 0x54c05988170b6a 0x5c008801b0fb6 0x11c440e81c3037e)) (q (w 0x1834331816b0b36 0x70e69181c10732 0x544315836d08ad 0xf4c116815313a2) (w 0x70c33787b30166 0x207400b80110036 0x20ac24f831d08e2 0x1834331816b0b36))) (q (q (w 0x7046918399100a 0x1e544f780b28383 0x16cc059c5bf0f66 0x6c69181c1104e) (w 0x5ac40280170022 0x706417860d0cc6 0x203c03086b7104d 0x1eba0e0c1c1105e)) (q (w 0x176447641c397aa 0x2cc0b5422d8776 0x4400d865704aa 0x16a400440b3802e) (w 0x2f54059888702d7 0x5c008801b0c1a 0x1ebc0e0880b100a 0x2ce00b80110036)))) (q (q (q (w 0x12da0e0ca7d0d3d 0xe4460d424f8a3e 0x204c364882e84ab 0x2b1435040b38166) (w 0x1a7a204c5d7053a 0x142c11644158bb2 0x3ec08086ec845b 0x115e28f84b481f7)) (q (w 0x16542c782a70c11 0x1bc2285c5b3054f 0x1be61d883b70c1a 0x1e523edc5ed0ae1) (w 0x16cc5a548058b9e 0x202e052818c900f 0x115a40bc0f714d1 0x20143d9481d8cb2))) (q (q (w 0x2cc1d8859f0b5a 0x101432d86f8900b 0x1bc237cc5bf0166 0x23b61db860d0b7e) (w 0x2c3cb837d0df1 0x2cc440282ff0f26 0x2cc20884050816 0x1a4c12b8b988df3)) (q (w 0xbcc36086550d5a 0x15d44f787b10cda 0x1ab63ca865b076e 0x14743568a6b0f65) (w 0x31843da86f909a2 0x102c59883b1076a 0x14760598411080a 0x1be41d983b7100d)))))) (q (q (q (q (q (w 0x283a356c66b0166 0x272412b88079532 0x19ac32d81290efa 0x2cc1d986ad05e6) (w 0x25ec5d187b292f7 0x22428e8c8308e2 0xed41d88c610f6a 0x1044202840b1662)) (q (w 0x1be43ca88050166 0x25ee4c887b48a3b 0x2cc41e987a71566 0x2cc20884050816) (w 0x95c1a98b989337 0x274c360869293a7 0x1e543d9899b1906 0x104428e8b190df2))) (q (q (w 0xbcc32a840b080a 0xedc05983b50cda 0x2ed430a46f98cb6 0x1b04285499b88e2) (w 0x1be45c8899b1906 0xec41db860d0cda 0x101420888050766 0x1ab4285c0b30816)) (q (w 0x1be636087a68d5b 0x2c643d085071906 0x102c202851d0f2e 0x1292402c0b30822) (w 0x2a4c09d813909fe 0x320c472852f0a5a 0x1ec424687930df2 0x1ab43d988050a16)))) (q (q (q (w 0x104428e87971662 0x142e05984050816 0x147609d81391909 0x295a356c1e30fb5) (w 0x322c2b886f984f2 0x102c36c8c828fb7 0x20160598411080a 0x8441d28c6313e9)) (q (w 0x147412687b10c0e 0x1bc42df87950d5a 0x1e4c1db860d0cae 0x15d4096850b0762) (w 0x14bc29587a707a6 0x12345ea88e50a5a 0x1044202840b1662 0x1bc2285c8050166))) (q (q (w 0x142c3d986570b66 0x2f541d883b70c1a 0x1044202840b1662 0x9c4546450b8166) (w 0x1bc42d9825a8a3b 0xec41db860d0cae 0x102c5988bd5091a 0x142c0598411080a)) (q (w 0x142e35b87a684b7 0x2cc20283b111d9 0x142c12d87970cb2 0xec4268881c8a17) (w 0x96c3cb80b3076a 0x25ec26a8cd08c0f 0x1bc42d987b307a6 0xec41db860d0d2a))))) (q (q (q (q (w 0x181c6418659076a 0x1e5c28587951662 0x1044205840504b6 0x1adc3d0425b8166) (w 0x1e5212dc7a704b6 0x1ac04480d905b6 0xe640d2812d02be 0x26643d3852b003e)) (q (w 0x6040c480f70a96 0x11c425a84bb09fa 0x1834641848309be 0x243cb83b50762) (w 0x10142058b310b52 0x96c44380b30822 0x1b243d3401f8f6a 0x33fc264401f803e))) (q (q (w 0x198c00f41818926 0x2cc42d480090f2e 0x2cc20884050816 0x12da00fc25b110e) (w 0x140464184d3182a 0x134c22b418989fa 0x11c4296854a88af 0x198c22b8c830a17)) (q (w 0x1e5c1da83b10312 0x2b543d085a90012 0x1044202840b1662 0x7c12d88870166) (w 0xad4610821e8313 0x16d41a1879512ea 0x13044bb87b30c6a 0x1d8c0e2877f07a6)))) (q (q (q (w 0x325433186f10ae2 0x152c2eb85d90a5e 0xedc30686a30d3e 0x243cb83b10f26) (w 0x2cc456a87a10b52 0x2cc20884050816 0x11c40c4825b110e 0x13f460a8c7a8313)) (q (w 0x1e5c1da83b10312 0x102c59885a90012 0x221c0598411080a 0x2fc20c4c01f04b6) (w 0xed40c48c8309a6 0x16a40048797003e 0x102c598825b110e 0x2cc1d88411080a))) (q (q (w 0x1e5c0c48c830a3e 0x102c59885a90012 0x221c0598411080a 0x328c2b8418984b6) (w 0xedc35385d70cc6 0x16a400487970762 0x2b543d081890c5a 0x102c598825b110e)) (q (w 0x115e0598411080a 0x1a6430e82b104e5 0x16a4238845706b6 0x2b543d081890f4e) (w 0x102c598825b110e 0x9ce0598411080a 0x320c127c4d3049d 0x1e5c1d88c1504e6)))))))) (q (q (q (q (q (q (w 0x96c44385a90012 0x1044202840b1662 0x2102139c01f0166 0x185430e8b09051a) (w 0x77449b44578d32 0x175c63282870ae2 0x152c29784570d4e 0x2a0c2698c8308e2)) (q (w 0xedc13987e30cce 0x1e5c1da83b10f26 0x1e9c00f85a90012 0x221c56a87a10312) (w 0x10142058b3104b6 0x34e2139c0b30822 0x13f463d43b78cce 0x16a4004879704e6))) (q (q (w 0x102c598825b110e 0xec41da8411080a 0xedc3f18bd30166 0x18b413984fd0d36) (w 0x243cb801f0312 0x221c56a85a90f42 0x10141da8b3104b6 0x2cc20883b10816)) (q (w 0x62631584cc803f 0x2de212dc5ad11b1 0x80c11842738cce 0x2a9c0318a788c0f) (w 0x52c3d7469b85e6 0x2343d746ad828a 0x25c3d746b78126 0x3e437147938122)))) (q (q (q (w 0xd1464f810a8f63 0x19a44f788768f67 0x2d823dac66d1256 0x2b7a402c3110aca) (w 0xfca40ec47b08fe 0x22cc2c448ed8b5e 0x201433e48b3800e 0x2dcc3d3497b8ca6)) (q (w 0x274e26a899b8936 0x7bc5278c6702dd 0x15945ff85a710ee 0x78446389d318c2) (w 0x212426a81c514d6 0x218444e870d03b2 0x1fc039873682df 0x20bc2368a1a8e1b))) (q (q (w 0x274e0ec88608e6f 0x24c43d38b85155d 0xf4c68e88770f8a 0x21244568659105e) (w 0x27e623683388f8b 0x21da50dc3cd0edd 0x22418a82f31a4a 0x1542528c8ad0cb2)) (q (w 0x29a62348a578a12 0x1fdc424812914a1 0x2d4c54089c694a3 0xbd407887bb0556) (w 0xc5433d86d70ca2 0x29440d587d70252 0x134445d8659105e 0x1fdc3e28669118e))))) (q (q (q (q (w 0x271e4f788c68f8b 0x4a4485897b0629 0x274c1b887c50cb2 0x2274470886102de) (w 0x19643da867c82df 0x1f1629288e28f6b 0x157c12884f10ca9 0xfc18681e305ca)) (q (w 0x1b3433e8a6101ee 0x19b417f8659038a 0xe1c5cc44f191c2 0xc740f185b3049a) (w 0x254c19a455f8cda 0x16cc0ef839b1732 0xd6c2af866d105e 0x194c33e891d0a42))) (q (q (w 0xbfc32c81c509e2 0x13c6470866d09fa 0x3e407f89ab0441 0x1484625830d06ba) (w 0x1f142d682e70112 0x1b5c46e84fd11aa 0x21240e284f110ee 0x3092278c8e10fee)) (q (w 0x3dc25b867d8df2 0x13c417f88ad1012 0x157a37cc7f71092 0x12dc25a803f0ca6) (w 0xbfc3da86590aca 0x1be443b87f71092 0x338a278c4f111c2 0x19ec374455f8086)))) (q (q (q (w 0x21dc23683871952 0x9f45c788c713de 0xbfc01f84b303c6 0x1ba642487f7115a) (w 0x34209ec5a70279 0x2372228c0d908a2 0x1ed64c586f98dae 0x1bc23e2c52111c5)) (q (w 0x2e6c2d9855d17ae 0x1bc40bc8c9c92f7 0x1b5c1ad867b0f76 0x231c4f783870f8a) (w 0x1ed40d587d712f6 0x12c429285170a46 0x19640e2882f09fa 0x1fdc45686d91176))) (q (q (w 0x19ec1fe47b59092 0x21dc4bc846d0dae 0x12644bd88c713de 0x12f413f86450ca6) (w 0x22b43fb88490cb2 0x15a233ec8bb0cfa 0x1c2a2ddc5bb0bc6 0x1f5c68280d90592)) (q (w 0x1aac01a803b138a 0x16b40e2882f17e6 0x16ec33d884911ba 0x100c1e084bd04fe) (w 0xbfc3fb86590cfa 0x16ee3da86e90db2 0x231c46e83d3131d 0x2242dd81f90d96)))))) (q (q (q (q (q (w 0x1b6445d84f1115a 0x212417f88e10fee 0xee41e989ba89e3 0x231c2d086590976) (w 0x266c26a88ad14d6 0x5ca2ddc4d51092 0x4742dd85e3806a 0x22ec26a86d711ba)) (q (w 0x13c647084f10db2 0x293c0b8851902d9 0x146409085e28a33 0x146627888e109aa) (w 0x20bc4fc87230669 0x178e29784ce8b77 0x22b40dd8cd510ed 0x1ef41d587d70c82))) (q (q (w 0x20bc16d8227075a 0x7541f243ab8fee 0x12ea33ec82f075e 0xfc2dd89eb0ca6) (w 0x1cdc0fe80350086 0x1c2c4b688770cda 0xeac33e835b04f2 0x7f632c81c5105e)) (q (w 0x1c2c23680b91751 0x20bc43b86f5153a 0x26ca1d5c7d705b6 0x3441f280b90e16) (w 0xb6c01a803b03a6 0x1e9c08a8b748b77 0xd6c4b6467d9286 0x16ec33e83e51366)))) (q (q (q (w 0x7f40d587d70756 0x71441786d91176 0x238427885190fee 0xeae29184b483fb) (w 0x5be44e81fd02dd 0x148c28b84510025 0x148c28b801283fb 0x146603989e489e3)) (q (w 0x16ee49882030f4d 0x218a33ec1e108d9 0x76c65046ab8aba 0x3b43d346cb88da) (w 0x30a41cd806506c6 0x632076c82f03aa 0xaba075c0e701d6 0x82430187d70ef6))) (q (q (w 0x22ec56f825f133e 0x148c28b8179032e 0x4b40ca818d0a3e 0x97a1b1c82f0736) (w 0x1cf40bc828703be 0xec01f86ed031a 0xbac46a882f0042 0x134187835f05d2)) (q (w 0x238c1868633099a 0x4b40af81c500c2 0x1ba623688ad10c2 0x191428f8c930979) (w 0x89c16e81bb0dba 0x6ee1cd83af05b6 0x89e1b187f9118d 0x1b9c11383a91091))))) (q (q (q (w 0x77c12f82870e72 0x5e4290835f06ba 0xec0ca818d09fa 0x3dc07c80ff08da) (w 0x235441786cb0dd2 0x22b403088e3038a 0xd5c350422790c2 0x27541bf83578a42)) (q (w 0x133422181db1092 0x18b431982eb1202 0x18447181c50612 0xd6c430812d115a) (w 0x22740b7867d044e 0x1d7446343638042 0x25d446e8b2f05d6 0x110c1ab84e3050e))) (q (q (w 0x9fc38586a1099a 0x18b431982e91202 0x166c290830909fa 0x84021803f06c6) (w 0x18447181c5105e 0xd6c430812d115a 0x22740b7867d044e 0x1d7422183568087)) (q (w 0xbac48080ff099a 0xc24187862d0c66 0x78c07688c706af 0x89c1ad82790086) (w 0x714096867d10c2 0x2274456806111c6 0x4382de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(4,66527433515093),(5,6235476935654773530676),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496881),(24,1116993323036344440),(28,120958896783493),(32,9003056067342853505173),(33,9371770238896104439833),(40,4169432591649823129647),(47,1035923583082487951),(48,139102516093015),(51,140203907670151),(52,178671847522308),(55,508963937195270151),(56,391835709717291015),(69,257522661221307960915172458512),(80,104465886920839),(89,1335409),(97,65591236260552650184065161),(101,3837138962656239214599),(111,4021867623168180912174),(113,1148540514217672758),(117,103364227653772),(120,9187550532977523703905),(121,14228807835),(125,1824004580007124998),(131,981897982156111924),(133,3099287203109908037636),(158,463918594938707993),(159,3172948079714691497988),(181,66528037494869),(183,139649050673236),(186,30830818381368988665061396),(192,563009333156831302),(196,67625804152854),(200,74961518230260843644379256),(204,1315075283132653589),(205,1004423673317326988),(209,549711875004376705654991257652),(215,14610330271413866733609),(217,4169428084752130580505),(218,9261364524271848161428),(219,1842001386330562566),(220,1071984270166646959),(221,2832537686050262749641173371209022843269693588),(224,73752813807609391682109532),(225,1139490979067232341),(230,1315075283132653572),(231,10847144917140509089798),(241,810742502202318980),(244,10939662438),(251,262460819745340580137078677510),(252,1139537711398584407),(253,120960574783635),(254,66801010639396920578080901),(263,609138438975003871658447847592),(264,1035923583082487942),(265,761166618121920597),(277,1148541065248735328),(278,68727060734029),(279,1116976830362067064),(282,139654083846249),(286,64381941411478205394632756),(288,122060555886739),(289,508963937866588197),(290,2535563671855190409825249164050436),(291,972870438513442949),(292,47834259185671),(293,1806001728584532012),(295,1013427027301310612),(297,4169432579005372489776),(298,127005875388582),(300,118758464233607),(301,1117024657037140009),(302,32038674249289998237212676),(303,102266259734690),(304,70126220757662197494333593),(307,508967238012370989),(309,906206264896267624863316426793),(313,8117553797861740028052),(319,1022438075987951764),(328,1135026966690889852),(330,30239925592079),(333,104465417224354),(334,138554573168781),(335,103366375415977),(337,631424986976139899957829845014),(339,628947897750361596845895565510),(340,53332622811168),(342,1108012517094187151),(347,980482667179396270340092207128),(348,563003834994483255),(352,68723436593188),(358,8892168410377017901201),(367,1787976884513071108),(376,1144048457918611510),(382,391835709247488007),(384,9408663730893022838934),(385,1099010816069132484),(386,140203907670182),(392,103366241058964),(397,9408965512751395758175),(399,631419243692872868752778404002),(400,33249297426088228964261943),(407,824256599484973158),(408,436871705521192977),(409,104465886920854),(413,4058752127208572772435),(418,47832917008403),(419,17113677920),(420,981897982156013608),(424,9076897086833086128283),(426,563017031214342189),(427,309516142871203859368608210966),(432,262470492369517728868474404903),(436,2292169807571370176393482675994628),(438,17114554581),(445,1139514621721690274),(446,16980287669),(447,224851335888900),(449,468422194566078471),(451,1564726),(452,1107986125593870486),(454,140200551743650),(461,105015642783906),(463,140202632241302),(464,463918594536169494),(469,9002984002601856114884),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,8117526774614708363417),(484,116561924366468),(493,68726724976693),(494,262474421489161483201370275844),(497,99517748904069),(498,12819202210),(499,12080513076),(510,76171182117836391251017861),(512,1837526928123871308),(514,923326993851793540),(516,76171182140351086490263674),(517,932334193106534532),(519,508963938873499696),(520,986377388634980484),(521,563017030140862524),(522,563017031214661709),(525,57180846399558),(531,8154384215269987958924),(538,6936750483770304528516),(543,3837386685927398170694),(544,8052379073469495423900540716916757),(548,1040435979809554582),(552,932341889620869256),(555,2535605767862188588822876356321332),(566,139650258886788),(567,563003284902903825),(572,619027450555899340452879679642),(578,8117423179726838841492),(579,131956429430928),(580,1071984270166769830),(587,1751951388109856789),(590,119860996235410),(593,92919001415815),(596,135255501365411),(603,990910679573102740),(607,9261364524272049627284),(622,140199812923444),(627,614092012815738930976992337937),(628,53332421533776),(629,423386197420032007),(632,121510330744965),(634,138555311251631),(636,468400752277372935),(637,9224385468831423414426),(639,32039855016569794759639046),(641,1842018978516606982),(642,91812912341014),(645,508960090381574231),(647,103915996954786),(648,37480611536681379847323724),(650,1121530463137759401),(652,30238717452295),(654,1099002567047127213),(656,563000534983155748),(659,51683154124822),(681,1013429225921888398),(682,74357498236005665555644551),(683,1013430876934627473),(685,26106183779),(687,990910679572848773),(688,1121523313090568342),(694,129757942939812),(697,1139538264241578153),(699,4501505510174121058354),(708,51682885427219),(710,3911137635074820390988),(713,1112516665537896612),(715,9187519004478375534743),(733,5152336218448932247765719897661572),(736,73753035303672658129092740),(738,468430991934283783),(741,66527634972742),(743,127006747828393),(744,427889798859579414),(745,4169432579004164341805),(746,15089860038491833032708),(750,1639371844329504812),(751,490925348289396781),(753,436896997912920086),(755,51682885181459),(756,508960088904769543),(758,1135039063399170220),(762,1648379043718479918),(763,1648378493358686254),(770,1148555360443424943),(771,6752301057431852613767),(772,1144046262788145326),(773,860288145484456098),(780,34156139369251540314693640),(786,391851654649405465),(800,135802438254779),(807,2535568627544799430176281404489772),(816,2150192938835204822923702394519622),(820,16712130662),(827,797199263834374241),(834,8191178622027722571921),(835,120960977109132),(837,119861063303365),(838,896320791733649543),(841,1144052860663316666),(845,140200014946439),(850,140199007617064),(853,1044962120432017574),(854,824242854582845526),(856,1139533859148005463),(859,689131017068421206),(860,508967238281003085),(861,9150620954450769649686),(863,463918596079673369),(871,1328620170231005260),(879,213856219611140),(880,122058542596243),(881,216055242866692),(882,1315084628981489668),(883,218254266122244),(885,1751958533056086060),(886,222652312633348),(887,391858251249393671),(888,76171329727821077353693380),(889,75566866777478066511241399),(891,12080382004),(892,17047691376),(893,16980017204),(894,68726725247027),(896,3252501),(898,123615875171915710570340373),(899,10773137257317103992836),(901,12685000866),(902,257522661627167855184418381833),(903,32989308690452),(904,391859900516835353),(908,3318049),(909,3350817),(911,3219749),(912,3252517),(915,47830903496711),(916,3186983),(918,3252519),(919,3285287),(921,131948576833633),(922,1769972931565568044),(924,1783483730447679532),(925,1751958535203831884),(926,1819512527466643500),(927,1842030525603495980),(931,1769972933713313868),(932,628947897750361596845895303334),(933,623994324093648022934819766405),(934,105015844151461),(935,623994323909180582197724250245),(936,136903762018456),(937,73753219640495810817704084),(941,17047625824),(944,3219781),(945,3252549),(946,3285317),(947,3318085),(949,3252551),(950,15053002578593220976646),(951,1824016129241759820),(952,26643054691),(953,1783483732595425356),(954,27381252195),(955,26374619235),(956,1148522920622260386),(957,102266460979345),(958,959366238379032738),(959,11953958580309893677126),(961,1787976885586771972),(962,12080578612),(964,4612163434626599526439),(965,9003074081741430235269),(966,6752296555481828442262),(967,3187055),(968,140200014921751),(969,761192459464155222),(970,756685010740740136),(971,954843394345042004),(972,33853944816841031409844268),(973,132503634845858),(976,1134987379439861884),(979,139647775719556),(980,1080944183911415920),(983,80273342496854),(984,14499379546461262888964),(985,215426956565512051909910904836),(987,1008886589873487968),(989,855787295776981137),(990,102266461036706),(999,468430992672546863),(1004,1837535725022232626),(1005,9003029042445480730772),(1009,810728206269186100),(1015,508963935651946513),(1022,463901001544704022),(1024,117110136447123),(1025,62126970707985),(1026,616564567463064751073685577876),(1027,609136322100238263422142505132),(1028,391843406902665236),(1029,846771848037433489),(1030,47833453633555),(1032,56630687506451),(1034,33539064520742),(1035,972894630654484501),(1036,468430989786751023),(1037,495453140528414807),(1038,1144038015041675409),(1039,1787975784867209222),(1040,4949452701289053749914950640992326),(1042,391843405828882440),(1044,77078356151936474907336882),(1046,54432000286740),(1050,1117012568181407864),(1053,1044962121438535813),(1056,37782916837109224498905132),(1062,7268841412844082880644),(1068,8855513642150263242906),(1073,8560329705973257527462),(1079,103365905580194),(1084,116004785676310),(1085,609138741206458775315741474950),(1086,1144052860462170209),(1087,1035926876180766772),(1088,4612172457768168833068),(1089,959366238378991749),(1090,7859263343234412232836),(1091,1116972980930379896),(1092,9408924972107674493094),(1093,6752319063033396625460),(1098,468422195371114503),(1106,382836208453361669),(1113,262474119515960996574936760339),(1119,8264952076524132671509),(1125,77078245444448234050519202),(1127,127005875413142),(1129,727940178934492589958258294790),(1131,959366236365430909),(1138,56631157776466),(1139,9298167940976408625307),(1140,1148549312122773638),(1141,95118830026900),(1142,544979540074897416),(1143,108313439240333),(1144,382838957366747161),(1145,468418896635412488),(1146,56631157776406),(1147,131401304367238),(1148,1071984270166614182),(1149,391843406298685460),(1150,17593863946257),(1151,67624126308374),(1152,51682885394454),(1153,34088551882774),(1154,563003285440184340),(1155,123315045764145496264917068),(1156,84122774044758),(1157,135802303979668),(1158,508950742921715737),(1159,1098994319703179412),(1160,2039932),(1161,936832844864536709),(1162,140198068535438),(1163,51682885673030),(1164,51682885623830),(1165,16644014200),(1166,1015928),(1167,140200014823574),(1168,1116976830361927800),(1169,140200014921878),(1170,1992356458997280194564),(1171,14315051716762860142596),(1172,30240126828564),(1173,16712130646),(1174,32039854985043497118449708),(1175,134153036538003),(1176,1098995419684708499),(1177,74357830281905344559308966),(1178,1148522370866495638),(1179,1148517422460141730),(1180,815247201072857241),(1181,262472608284899501991146864644),(1182,84122639433780),(1183,1139529467276443796),(1184,77078245453459833969107097),(1186,1143995678339809304),(1187,855784546259771542),(1188,1148555359436914863),(1189,131949516382305),(1190,508967238281003105),(1191,1148518522240155798),(1192,136905708208297),(1193,12617900199),(1194,16711843924),(1195,563012082338611285),(1196,9371954905175142088846),(1197,34088551882790),(1198,544997684566949905),(1199,32039855012066195602448388),(1200,1148554259388268664),(1201,623994324093810174514926264453),(1202,1067415241073754160),(1203,42374132388109499931057606114581168198),(1204,91812912316438),(1205,16711991398),(1206,32989040255012),(1207,16644841592),(1208,16711352344),(1209,4464607518428148318249),(1210,37783101318059662709833774),(1211,445905846972022855),(1212,135252212596886),(1214,121510263562372),(1215,62128917299292),(1216,122603130593372),(1217,62128917299232),(1218,137997098647612),(1219,13826056326),(1220,391843405828792327),(1221,62128917282848),(1222,1148555905367113890),(1223,508960088904769544),(1224,508960088904769561),(1225,30240126844950),(1226,3210048751038498021398),(1227,508933148923707417),(1228,508960090381033489),(1230,120960776315013),(1231,436871705521209361),(1232,563017029805252677),(1233,33853944816848729333661740),(1234,309521886228212842424412094510),(1235,1098981675453816996),(1236,1148553160883421371),(1237,262460819782225059435908317188),(1238,1143993476699136025),(1239,120958897053836),(1240,382836208453320729),(1242,468418346409599001),(1243,1098981675453817005),(1244,32989040254996),(1245,508963939007643716),(1246,810732055700734004),(1247,563009333223923732),(1248,1639371844329447468),(1249,792729751416569992),(1250,4169432557562009690129),(1251,9371981865191194566681),(1252,1098977826827509908),(1253,140199813054516),(1254,50583374045252),(1255,623995533130310265681993105540),(1256,391858252256043033),(1259,1008890439170834528),(1260,16711483432),(1261,414379000178581529),(1262,4612122915425703338009),(1263,468418346409467921),(1264,1076490610653593680),(1265,9408965512754617868478),(1267,238708374114467845),(1268,9002984002601855197205),(1270,391851654179504150),(1271,463918594066292761),(1272,1044959372659425413),(1273,47833453846550),(1274,1148555359906676919),(1275,468430992404308006),(1277,631424986976148929156377723030),(1278,3099161102320341663748),(1279,8892267487367984693388),(1280,936845491127328910),(1281,563000534983155732),(1282,16711598134),(1283,53332622442513),(1284,990910679572709509),(1285,75566940623001156706558099),(1286,14295687315),(1287,74357719596919158048481452),(1288,113260906021007),(1289,72543814246061062355009672),(1290,84122707066889),(1291,100615582810248),(1292,2150190451166623586725043672072196),(1293,14942340130749100425287),(1294,84122572750871),(1295,1121531562716471449),(1296,9187586561774139646105),(1297,120960977436820),(1298,118757524684821),(1299,563012082338537504),(1300,495453140528324630),(1301,9408947493956987838614),(1302,25389656068923175989297158),(1303,16711581748),(1304,139100301500468),(1305,9187586565073144701154),(1306,3911142141423495266380),(1307,28412966872728175315566596),(1308,1121500773102272665),(1309,554003234286264407),(1310,495453140528291910),(1311,4058752127208035762198),(1312,508963937195270152),(1313,140201625510042),(1314,1085481871150817416),(1315,136904701427878),(1316,990895283725566097),(1317,631419243840446821342454792354),(1318,103915996954748),(1319,139648245620868),(1321,1107994922022486151),(1322,1144046262788087982),(1323,563003285104599072),(1324,671105070129446965),(1325,954875284410507429),(1326,4058752127206894788649),(1327,3837386689776091324457),(1328,73753072152125359902728340),(1329,9076870067985173766183),(1330,3099161103420054618116),(1331,118757524684933),(1332,68725986926624),(1333,16711999704),(1334,508963937061052424),(1335,1098981675319574661),(1336,1040435979809603759),(1337,3837386685926659637270),(1338,47832447107091),(1339,1126004373065261234),(1340,140200014921894),(1341,279253417023889449),(1343,131948912369735),(1344,9076843046387410083975),(1346,5030646720749089049756153724919879),(1347,124807187701924),(1348,887266306565677081),(1349,124806717800596),(1351,609136321657502892105049325718),(1352,1144046256411516969),(1353,56630687973398),(1354,495453140528324646),(1355,5963285945831363350983996258435077),(1356,1108016912255041711),(1357,1040435979809628310),(1359,74357940935336641697374386),(1360,68726725238869),(1361,122058073038998),(1362,1139538264241643693),(1365,8855391997672062066729),(1366,792725353370058887),(1368,12282282134),(1370,1130537662727880868),(1371,1121500773102297238),(1372,134152566751385),(1373,508963939007627272),(1374,16643981408),(1375,1787959290313760772),(1376,15053052129185513554001),(1377,7822234720708013883476),(1379,596757225156310956348273868950),(1380,1010193228048634083570570797104),(1381,972861642084851847),(1382,1116994974048518160),(1383,75264524619575474135564420),(1384,16711942240),(1385,34088551653395),(1387,999903580948406407),(1388,468430992672219143),(1389,3837386691973973729321),(1390,391843407506776071),(1391,139652608147660),(1392,2039904),(1393,792728651904958600),(1394,1040432130579267720),(1395,62129588469840),(1396,16912310332),(1397,477416199211548711),(1398,33853833920188962826453008),(1399,76171477301769266433286320),(1400,32038858784290777728385046),(1401,262470492037476330044412821548),(1402,477416199211565100),(1403,8389484636),(1404,2150150837992060850795715043205142),(1405,68725651243067),(1406,88255421988844984502124548),(1407,4575269945379467411493),(1408,1098981675453816980),(1409,30239858483222),(1410,247725470584791078),(1411,4575269946479180365861),(1412,68725651152941),(1413,468427692258304017),(1414,468396903785332761),(1415,51133398310982),(1416,468427692124217361),(1417,17614360175956980570034520299795529732),(1418,508960088904769553),(1419,8265100695865148883040),(1421,1015920),(1422,468427692862652424),(1423,972894630118334617),(1424,22542136057876),(1425,508963388580823108),(1426,468396903785209861),(1427,9150544435592261845112),(1428,139649855914000),(1429,1085481321462112396),(1430,116011228913830),(1431,8892375605650314944687),(1432,119860593524822),(1433,9408947493957323702462),(1434,68725584339012),(1435,14295687349),(1436,936845489248256133),(1437,906206264896267624863181963310),(1438,77078245480477032680317118),(1439,1076464776828543126),(1440,2535581007850779731441294495596550),(1441,1130537659036631188),(1442,12148048020),(1444,68726725247067),(1445,609136625549358428175966994566),(1446,990904630581035153),(1447,792713258406576263),(1448,110620808023233943598080039),(1450,2990405),(1451,262471701406067351385574416388),(1452,140204444541135),(1453,119860996235415),(1454,53332622385169),(1455,17593863946245),(1457,756688860172288040),(1458,855780146803818641),(1459,14610298737422328496199),(1460,4169450606599229276177),(1462,1099002564899086405),(1463,62129319985231),(1464,8855513613009849483408),(1465,118757524668551),(1467,851279296895164548),(1469,104466222522513),(1471,103366241132692),(1472,9003096603038974386349),(1473,131952670613609),(1475,1099008067021627556),(1476,1144046258022719593),(1477,689133216293068933),(1478,84122707042437),(1479,136905037242564),(1481,824251100920053800),(1482,12617908278),(1483,1121523314097315975),(1486,423386199232012313),(1487,77077581330114941900103842),(1489,468430991934488584),(1490,12148162693),(1491,8855247895680609230900),(1493,508963937195335697),(1494,6641589058995103793204),(1495,563012082338471968),(1496,52232909922324),(1497,77078245480477032680243350),(1499,103366241099924),(1500,441397847553171511),(1501,549493036447842323),(1502,1013427024415490181),(1503,544974042382540808),(1506,77078097838972647616594086),(1507,1040432130780577942),(1508,88254721026087579625398276),(1510,1076417492459208774),(1511,8744680027829260558468),(1512,1080966726785761424),(1513,81917643235378),(1514,16979255381),(1515,1085498917339742412),(1516,117110136447129),(1517,8781695141205171814550),(1518,120958427021460),(1519,9003002018649833898131),(1520,92919001432197),(1521,5132071149981424160061995609325730),(1522,1135039063399170237),(1523,1085480221950484616),(1524,262474118076930293647676858374),(1525,1099010816069132452),(1526,118759537975432),(1527,508967237542346793),(1530,1080963974248079414),(1531,9003096606887668105412),(1532,752158319288533062),(1533,9408839372378203242646),(1535,1121523864859762841),(1536,118761551241366),(1537,9408965504507206820023),(1538,100617461989524),(1539,34156250045217882449068076),(1540,262474118076966323544475885574),(1541,98967322140813),(1542,562979093835259945),(1543,100617462030484),(1544,423386197419933718),(1545,1044952223686230149),(1546,84122639843412),(1547,3579060193706555678737),(1548,8707854109071898083473),(1549,1040435979809603750),(1550,139102449483830),(1551,9408911461862038323398),(1552,508963937866604583),(1553,959367338091946117),(1554,887308094182588581),(1555,9187577554025196322980),(1556,127006882062505),(1557,4612235519711314026566),(1558,4464575966839121977352),(1559,1842018980395655174),(1560,468400752277356569),(1561,131956831363177),(1562,423386197889835033),(1563,977398225181523992),(1564,1116976830227726456),(1565,2292174755704676207218333193486342),(1566,7600914342913118437519),(1567,810701265482457140),(1568,563017029805056045),(1569,9150593983434970022036),(1570,9003029034199143522468),(1571,30829305680793252013326340),(1572,1837536825943253050),(1573,563000534513369133),(1574,131957436235919),(1575,391858251249369095),(1576,131956831232041),(1577,990887586405974156),(1578,689133216293068935),(1579,12550840489),(1580,1121523315842384024),(1581,1044962119425319062),(1582,32038674249289996760563716),(1583,1080962874736451636),(1585,1130507972356915350),(1586,4612240023311276949550),(1588,1085494515132055688),(1589,563003285574426644),(1590,1004359898421190694),(1591,990904630581239956),(1592,29139474219027),(1593,792726454156722215),(1594,1134986279256858705),(1595,8892402627796626940069),(1596,33551602663459632861003820),(1598,18135842874295424141901830),(1599,508967238012510256),(1600,1116971880478351369),(1603,4058752127205888040982),(1604,122060489080982),(1605,130306893258900),(1606,32040076413534074370113612),(1607,1062977068563013765),(1608,238718270792957957),(1610,14610298741271156154444),(1611,56631157776435),(1612,1144040760464580713),(1613,68726724984891),(1615,391847256133115929),(1616,139649252008041),(1618,13826056343),(1619,4612235519711716900941),(1621,4169428084752600719385),(1622,2292179711696996144672912345350188),(1623,1035926878462746676),(1624,3911169165220282744908),(1625,1013427026764398732),(1626,117108257243272),(1627,495453140528382039),(1628,463904850171043881),(1629,1035927977974374454),(1630,5963285945831363328468749115490313),(1631,153825244228831500465711343554042370752520),(1632,4169428061659769151513),(1633,57180980633668),(1634,463901001746030614),(1635,382835107062530056),(1636,103915861745684),(1637,104466155225230),(1638,3800421122591875735577),(1639,468430991464718404),(1641,1012666387970130053185056866310),(1643,562982392705753108),(1644,972861642219069575),(1645,122058542735495),(1646,423386197419933721),(1647,73753182904654541010337960),(1648,4612100396326377136153),(1650,563003286044237904),(1651,116561924366485),(1652,8560307184677793996933),(1653,127005875339414),(1654,4501446951832683716645),(1655,468427692728123400),(1656,32040076255883895471611920),(1657,3837386668332527419417),(1658,468418346275381273),(1659,50583239565331),(1660,139105000063189),(1661,1144050660901912701),(1662,4575269945379467411500),(1663,68726725271643),(1664,123315045795675641727402016),(1665,9261364524272049627332),(1666,990909028627521669),(1667,103364428988509),(1668,4169432579004298559535),(1669,1842020078028251140),(1670,999912929481638033),(1671,1148555360443678942),(1672,9002970478057132277913),(1673,123314344747337198741340236),(1675,917611),(1676,139653412479047),(1677,1393962650317419330516323409272998214664077318),(1678,3800421130838347161625),(1679,9076838540037728886919),(1680,103913848479794),(1683,4949452701289053749919898913136720),(1684,468400752277233669),(1685,7181320242),(1689,122105344938054601393897476),(1690,1080943082923106385),(1691,1040435979809603719),(1694,9408915951713541472296),(1695,140203907670214),(1696,15089828488003660734473),(1698,238713322386694149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b618e82dd1729 0x65413d86630375 0x80c30583328377 0x6ec01f81150f4e) (w 0x3b443e88bb0a3e 0x22b40308675105e 0x9e43c6870a81db 0xd5a076c82f01da)) (q (w 0x794463822102ae 0x15a419e8a8f0b36 0x1a8425e85d70c8a 0x18b407b866304fe) (w 0xe6c61284fd05ca 0xd9c2908309061e 0x2184417835b04f2 0x21240e2806111c6))) (q (q (w 0x153406989ac8377 0x3040d4852b089a 0x22ec56f817904be 0x13cc27e851f0a46) (w 0xd401f818d032a 0x302c417839b03c6 0x89e689854c81a7 0x6ac23789e71a16)) (q (w 0x2cac3eb8083133e 0x22ec56f843b0dba 0x13cc27e851f0a46 0x19d446a88eb032a) (w 0x20e138806111c6 0x1b6c46e8b891389 0xd5e42483311176 0x13dc226881d0a7d)))) (q (q (q (w 0x2d40d481a101aa 0x1e9c1ab87d7070e 0x20c07b803f022a 0x302c0dd80d304e2) (w 0x71443080ed1092 0x2c3201fc31d115a 0x2a6c1998c9903ca 0xfc18e81c5070e)) (q (w 0x143c2dd40839092 0x75c1cd89470666 0xfc333808303a2 0x5bc44e882f0086) (w 0xc9c3c4896c807f 0xb9c09b88d5193e 0x21840e2806111c6 0x21dc456889d03b2))) (q (q (w 0x26aa021c16f007e 0x3e407f808386ba 0xc9c494896d181a 0x71446a886105ce) (w 0x212409b806111c6 0x3b6289827281a7 0xf2c0f2861f0911 0x1a7c37e8189064e)) (q (w 0xc520ddc3030bae 0x16542fe86470a1e 0xfc423083cb0c4e 0x199c1dc856719ea) (w 0x9ce2ae85b10112 0x137c25b84fd0375 0x54c03088e30cea 0x1b6c2d888ad026e))))) (q (q (q (q (w 0x3dc0f282730cce 0x202446382210562 0x20bc4f780891862 0x32840698849038a) (w 0x5e45ee41bb915a 0x126c3d38d1f04be 0x199c41784bd0c8a 0x9ce28f80ed15be)) (q (w 0xf2c15385631831 0x12f4322848b099a 0x207413984030a36 0x77409b866701da) (w 0x132a076c55d03c2 0x2104646849319fe 0xfc421e861308d6 0x150407683b919ea))) (q (q (w 0xbfc33a88d50dba 0x27bc46389c50fae 0x4dc581806111c6 0x6ec46e8c310576) (w 0x34c044880901ee 0x10c65081c51092 0x5bc456803f10ee 0x147c2af403f913a)) (q (w 0x34e57883248087 0x10d2076c1db149d 0x21dc475896d06b6 0x7144178ab102ee) (w 0x5a411480910f4e 0x218408e80ed17c2 0xfc3fb889d17b2 0x23b41818d1881db)))) (q (q (q (w 0x2a4458884730772 0x8943d3808d0fae 0x9f44758ca102ee 0x71417f81e30cc6) (w 0x16620ddc06b1092 0x1e9c540805b0c46 0x242c32886dd118e 0xdc455c81ef125e)) (q (w 0x16bc11081e505e2 0x7140dd88610cce 0x1ac03088490cea 0xfc3fb88bb02d2) (w 0x22b40b7889d01da 0x6ec01a81688377 0x22720ddc03f0fee 0x8a601f87f7023a))) (q (q (w 0x9ce01f8a4f0fed 0xb9c4b68c0d01a5 0x9cc01a8945025a 0x212401f81c511aa) (w 0x184471822901da 0x9ce0b7889d115a 0x238a178c79b0db9 0x293c456806111ae)) (q (w 0xfc3fb827310c2 0x8a40dd816f113a 0x21841b88b1e82df 0x1fdc0b7889d09a6) (w 0x9e465941bb807e 0x10c17f8c0b03c6 0x5bc0dd811d09a6 0x227401f87f701da)))))) (q (q (q (q (q (w 0x10e20c83be807f 0x3b632b855d184d 0x93a0b7c5170971 0xdcc5f241bb823a) (w 0x994131830e8453 0x15743348a32849f 0x12e401b888484c7 0x147c0dd8b7302e6)) (q (w 0x15bc217896284e7 0x26aa13cc1db0ad6 0xaec30e430385da 0x16bc00443578b5a) (w 0xea6428878506c7 0x10d603f80730dcd 0x134c4288009109d 0x34fc0338986889b))) (q (q (w 0xc9439581ce88df 0x216435a44f3864e 0x144e1e784fe89ef 0x1dc064802902c5) (w 0x1de30f86a88053 0x1122064c65101e9 0x1341ef451b96f6 0x11321efc3ed07ea)) (q (w 0x1e144298259195e 0x123c2894259840e 0x129c25585830922 0x24f46578c3f105a) (w 0x11c42b816901ee 0x215403181e50122 0x96612c8785040e 0x1e146578bad0945)))) (q (q (q (w 0x16a400588508a27 0x31a442d878510ae 0x2e04882590a26 0x2e005893d0945) (w 0x1a1a12cc763077d 0x6ac47e45138a2e 0xfcc02183f08a43 0x158e05a80d48abf)) (q (w 0xb243bd870b135d 0x16ee1b681068acf 0x1822305c4350ee5 0x16d42b9461f8556) (w 0x10c41e445738aba 0x3fc3d8403d807a 0x1ad432683348c47 0x10f421f46278ce2))) (q (q (w 0x52c0a28796887b 0x124c24a8c3a887f 0x3fc01289288c8b 0xe2c665466993ce) (w 0x60439d438b8ef6 0x15b402185d70ebe 0x19f61dc81c5005e 0x9b44e08b550085)) (q (w 0x114c59e4687805e 0xaac19e46a9930e 0x1b2e33982090372 0xd36179834d0629) (w 0x3a41a680ef1535 0x39c54d40e98cca 0x19541a783531602 0xbcc2ae867301d2))))) (q (q (q (q (w 0x44c18c40e98cca 0x97c0ee856b0502 0x1994179855d0412 0xce2077c0e90036) (w 0x19cc07782f301ce 0x15ac140831881df 0x1b2a140c66503ba 0x3bc140825f029a)) (q (w 0xbcc2ae801b01d2 0x78402083e281d3 0x127454f40ef8cca 0x1794206831904be) (w 0x7842b589870082 0x15a21a6c665001a 0x17845f1807712fa 0xf84365860906f6))) (q (q (w 0x834431859100ca 0x2a9433282f30ce6 0x70c3cb40778aba 0x238203bc0e900ee) (w 0x261c43141c386c6 0xdec10481b90c06 0x340f080410632 0x1994179855d00ee)) (q (w 0x17b41b5825e80ef 0x1041e282810632 0x7841a6856f0ad6 0x6e40df820d0766) (w 0x157433985910b1e 0x6fe074866505e6 0x1de4079837b08f1 0x1dc41486890c02)))) (q (q (q (w 0x1994179855d154a 0x296c2b54077837e 0x127420385ed0de2 0x1574339898d0caa) (w 0x1dc074866505e6 0xa0203bc1bf0bf2 0xbcc2ae81dd0082 0x294c43140f38cca)) (q (w 0xbcc2ae8673041a 0xec45fb82a6869b 0x19cc1a683b30816 0x6fc07486650aba) (w 0x157407780f300ee 0x3294431407785e6 0x1dc10486030d96 0x1de0df82f30aba))) (q (q (w 0x15d403b80b303d1 0x3be3328b8080ef 0x3ce2b789f10761 0x157459782f30ef9) (w 0x6fe33980770952 0x8341d981e101e5 0x19942ae85910b1e 0x19cc03b84a901d2)) (q (w 0xd3600f87a883d3 0x3ce33280f303c2 0x77414084af0add 0x295435987790caa) (w 0x218c03286cb067a 0xbcc2ae80f3041a 0x1dc25480e90cca 0x1de0df81e90ce6))))))) (q (q (q (q (q (q (w 0x208a074c089177d 0xbcc12a40b38166 0x143a0dfc0770b16 0x2c044e48365100e) (w 0x2cc33282f30ce6 0x7a60df80770b62 0x182212ac6911495 0x3112140c693081a)) (q (w 0x26da1a7c66503ba 0xd4e332839b0a1e 0x16642d880b30556 0x6fc2ae8673041a) (w 0xdae1798d3700ee 0xd94287836f100d 0x233c073834d14de 0xbcc33981e906d6))) (q (q (w 0x1dc2d880b30cca 0x4941a64077837e 0xe4c1d740e78226 0x1954359833c837f) (w 0x8340a7891e83d3 0x1a2c2b4436b869a 0x834032891e86df 0x2e0c12d884486f7)) (q (w 0xec6226885c84b7 0x213c42e800910a1 0xdbe331836e8767 0xf8e44c8bd51151) (w 0xeaa1bdc37b0699 0xf845e243ab8ca6 0x3b2226c20d0ce6 0x1574345836f179e)))) (q (q (q (w 0x48420544798b66 0xbe43a6449d8222 0x1a8c1a080de8953 0x132c147862b0d3e) (w 0x37e09b8c3519ba 0x136026804b13d9 0x101e20184070a7d 0x2edc2c882010a1d)) (q (w 0x19940ec80410b26 0x98a2f0c5b70aba 0x51c62a42638b66 0xc5417b801e8d13) (w 0x1a46188866503c2 0x1eca359c6330491 0x23ec1948b5f00a6 0xc9a365c1370c4a))) (q (q (w 0x1ad2374c325039e 0x1bd633f8629179a 0x20ea37ec179034d 0x14e411547238b6a) (w 0x98e2ba82628457 0x251a39bc6671261 0x199c688474d871e 0x1de6332878a8ebb)) (q (w 0x25e2095c12b1825 0xe3c1a9466d8cda 0xe3e36c83b086a7 0x9521d8c673141d) (w 0x169452e42558c92 0x178e1e685e28efb 0x31c23c4c5a719e5 0x224386478b81f2))))) (q (q (q (q (w 0x115e57384568e1b 0x2312273c21509cd 0x341bd478d8b46 0x16a446d437b802a) (w 0x1ea6009834c8f2f 0x1ec66958cb10c69 0x19942e781d90b81 0x8d400445c18aba)) (q (w 0x1ece2d78846846b 0x8d636486db0469 0x16bc41980771061 0xdc310823a8f6b) (w 0x7642e085e10ad6 0x173e2ae86650b9e 0x178634084e30d45 0xc92310cb05043d))) (q (q (w 0x64a1a0c3430682 0xe541f2870b014a 0xd0e08a8bde8327 0x1f165ea80611121) (w 0x15ba3fcc41f0829 0xb241d7480784fe 0xe6412f88ef103b 0xbd40ca81dd097a)) (q (w 0xdc455c83110ca6 0x2bca411c6670252 0x1a7c1a0826f0bb2 0xa5c2c248298d46) (w 0x14ec644483b851e 0x21664c382a69083 0x8ca27dc17b09f5 0x218e0ec8c570f7a)))) (q (q (q (w 0x3122442c1ab0fa9 0x1aa452548cf8696 0x23ae17d8a3891af 0x237c00486c70f2d) (w 0xbec49148ed91c6 0x24da497c14511fb 0x1944ac493184e2 0x115415682ab130e)) (q (w 0x344e7445594aa 0x15741538b4b0806 0x23b24a2c4551287 0x5ec27b48ed9222) (w 0x7241bf44f78d1e 0x157413c85c0928f 0x101e20381a88b83 0x1e82024c0490099))) (q (q (w 0x269a026c093011a 0x138c2884959949a 0xeba4b1c4430a23 0xa441cc86051262) (w 0x20ac41185230a2e 0x199c55c864d0c8e 0x238c09183710622 0x24c631c8b428523)) (q (w 0x22aa31ec63d121d 0xa44487c89b11da 0x123c24884fe8523 0xf9227fc4ab094e) (w 0x181a4bcc31103ba 0x181e3a687a100ae 0x58a281c5030ed9 0x295a3a6c15d1a82)))))) (q (q (q (q (q (w 0x14bc29684011582 0xc6c30d476d9a02 0x17447b431b8a96 0x19040d381a51352) (w 0x21840bc83670732 0x11dc0d5854f0a56 0x7145b6497b8f82 0x11c46188cf50c3a)) (q (w 0x19d41d9855d0cc6 0xb6c4188ba70f0a 0xac43c2860d12f6 0x34a4085497b8fbe) (w 0x2419881350262 0x20c45d387c1133e 0x1f7c4bd87bd0ef6 0x1e14428860d0ffe))) (q (q (w 0x24f441043318562 0x208636388608f0b 0x1d1c21a88f307e5 0x1e962fa87a30f4a) (w 0x16062f981eb0b01 0xc92479c3cd1639 0xf0c25b497b93e6 0xb3616c82cc8787)) (q (w 0xb66201840d0a51 0xdfa4bec4630a9d 0x198c5f547278e4e 0x267e2d789b49337) (w 0x1f8a4d6c0a513fd 0x75413049af841a 0x15543f142618b6a 0x16d42b9827903aa)))) (q (q (q (w 0x18fc32882fb1112 0x15d43ff832f0602 0xc0610288610ce6 0x9dc04d8037191d) (w 0x9841198ae505a2 0x16d40328b9f03aa 0x1ffc18082051852 0x1804157409b90c2)) (q (w 0x1194235867c84c3 0x2244cf80e90442 0x16441e581e50012 0x21843398857183e) (w 0x217c42d855d1062 0x214442e87df1462 0x261a13bc09b145e 0xc0643086c706f6))) (q (q (w 0x1a2c3f1868f1415 0x8840e2856f13e2 0xc0435581e5041a 0x19cc13b85ff0112) (w 0x2184363855d1062 0x28bc3ef83b30cc6 0x5340f442778136 0x19cc3f182fb0936)) (q (w 0x7a643086630aba 0x7a400a836b10c1 0x218436382770b0e 0x41a00aca2f0766) (w 0x7a6331868b188a 0x137213bc29d08a1 0x9dc2b883b91576 0x282c347898d03d2))))) (q (q (q (q (w 0x1f8c04f81c50562 0x8241068221132e 0x19cc00a859903ca 0x139c3e080890aba) (w 0x21743ef8a3110b6 0x198c3ff88610d8e 0x26c4188a2f0766 0x13f40198194802b)) (q (w 0x2f94341869f04ee 0x15c437585d7053a 0xac415a82bb0e3a 0x8844cb8afd038a) (w 0x100c2ff859903ca 0x217c42d855d10ae 0xf1c01080890cc6 0x12dc36484de84ef))) (q (q (w 0xc0401980d88603 0xc0419884dc8603 0x28bc1d984330852 0xcfc2458cbe8603) (w 0x79412a8a4b0de6 0xc740e281df0442 0x16ea12ac55d0aea 0x9542b8829d0602)) (q (w 0x215c00a83c704ee 0x1f04044855d0ce6 0x1f7c518885b09ce 0x2184363885110ba) (w 0x28bc1d986630ffe 0x137200ac09b1062 0x20c400a83cb1322 0x1b1c42d87df0136)))) (q (q (q (w 0x21743638ba710c2 0x5604d8861145e 0x95612f898d0de5 0x26342f28c770ad5) (w 0x11bc10486a90896 0xc1403385b11a7e 0x2492033c55d0ce6 0x19141f884cd0102)) (q (w 0x1f8c1dc80db0706 0x100c21d83fd0de2 0x16441e5820d130e 0x21843398857183e) (w 0xecc331855d1062 0x216c04d831d0f6a 0x28bc42e88511462 0x162c229862684ef))) (q (q (w 0x19c00a815304ee 0xc743da83b30cc6 0x28bc42e87ff0136 0x52c48f430190c2) (w 0x9dc2c58301130e 0x1ed41d9866300ce 0x28bc04d831d10ba 0x540a987ff10c2)) (q (w 0x222c47e87e280cf 0x834430801504ef 0x157433980670b32 0x7a60ef81e88603) (w 0xc163ff868f131a 0xbe424587910545 0x21440f483b104aa 0xc0418287ff0cc6)))))))) (q (q (q (q (q (q (q (w 0x19cc03385990412 0xc7442e87b50766 0x21842ae8a2f0136 0x126427784bc83d3) (w 0xf1c18286b503d2 0x5443083010242 0x21743da83b30cc6 0x824517809b063a)) (q (w 0x157433980670b32 0x77c27e81c083d3 0x192c33f898d097a 0x1ffc1e3853d0d6a) (w 0x7a424e82770cc6 0x19c2cc8209041a 0x217c43086730ffe 0xecc00a855d1462))) (q (q (w 0x26c18e885d0f6a 0x17ac1b74067945e 0x1f8c505868f020e 0x1574339820d0b0e) (w 0x247c43085ff0cc6 0x198c2ae87ff04aa 0x26c18e87b50766 0x217443080670c02)) (q (w 0x70600a888b145e 0x194c24d89af0679 0x54339888b0382 0xc7442e87b50766) (w 0x214a0e0ca2f0136 0x18546748471071e 0x198c2b485d70866 0x161c53c41e9878e)))) (q (q (q (w 0x194c24c810703d2 0x17e442d85ef0aba 0x21743da83b3002a 0x704517809b063a) (w 0x41e43080670bfe 0x15c442985d71299 0x95425d81df071e 0x70409083c7020e)) (q (w 0x17bc30085f910b6 0x1ed41d9866300ce 0x21743ff855d002a 0x26c430831d145e) (w 0x1f7c49e8194802b 0x21841d2801480cf 0x26e21e8400802b 0x41e144828d0b09))) (q (q (w 0x247a0e0c67112cd 0x7a6430812d03ca 0x14242a5841d0d3d 0xa262a1866084ef) (w 0x21fc20d800910ae 0x217400a88550b46 0x260c1f342a3945e 0xf9a151c8510546)) (q (w 0xa8c2a8830188e2 0xc06180854a8547 0x19c437a87f90cc1 0x151c1f383ed10c2) (w 0x21fc42f83010a56 0x215c4288a310012 0x28bc42e85a30722 0xc06151801510aa))))) (q (q (q (q (w 0x21fc4fb81e9099d 0x2154517885d0b46 0xa8c1808545002a 0x170a00ac6f710a2) (w 0x7a62b4857103b6 0xa8e41883a9109d 0x1b9c0f6807515f9 0x1d600a884b0e42)) (q (w 0xc0634f84570d4d 0x17da182c5db06ad 0x1d8c3d5877f07a6 0x14bc2968c950ede) (w 0x1eac5a88814865f 0xcc6496876f1936 0xf344c887850fbd 0x152c27e85010662))) (q (q (w 0x187430a828d065e 0xc14331849f10ae 0xcc600a884b08e2 0x124040858900d1) (w 0xf34479852f0efe 0x302c5bb806680d3 0xee40168571104a 0x20443f8abb0aba)) (q (w 0x1d8c03a877f0042 0x152c27e85010ee6 0x11c403488570b12 0x19e00a884b1062) (w 0x79c63f82970651 0x131c15c8975056a 0x1d8c3bf84c112ee 0x1a4033852d192a)))) (q (q (q (w 0x127c42b83310bae 0x198c00a88311096 0x1764180406788e2 0x272c23880670a12) (w 0x214c151885110c2 0x20c437d885f0b5e 0x152a033ca2f10ba 0x216c034c4670a5e)) (q (w 0x1ac479407590a6 0xf34267812d02d2 0x1d4283893d18be 0x2174518885f1042) (w 0x1d6429852f145e 0x1d43ef81371231 0x214c00a884b0a5e 0x152415f861a80eb))) (q (q (w 0x6ac1c280df047e 0x73c5af859d0afa 0x1d04398875906fe 0x9dc39d876f0802) (w 0xa3c029862b0926 0x30d42c484cf0996 0x19c10a88571822 0x214c3ef813700ea)) (q (w 0x28c442f80151096 0x18d206fca2f10ba 0x15ec147861518ca 0xbbc406859d0afa) (w 0x42c24a800714ea 0x5745af87310092 0x150c3b786cb02c2 0x215c28385090a8a)))))) (q (q (q (q (q (w 0x4dc03a8067042a 0x217c00a884b0fbe 0x14b4517885d1462 0x1ba20e7c85301be) (w 0x1d5c22b872f0b3a 0xa3c63283850d4e 0x1a0c47f8c4f064e 0x215c414862d0c56)) (q (w 0x4dc03a8067042a 0x217c00a884b0fbe 0x14b4517885d1462 0x11c40e7885301be) (w 0x22ca06fc3e710a6 0xb7c1bf84951526 0x1241df83ee839f 0xfca151c00107aa))) (q (q (w 0x21fa180c3d50092 0xd9c3bf83cb063e 0x14ac1cc848506ea 0x216c62f84711306) (w 0x218403387ff1042 0x37c283893d09fa 0x215c284873b0ebe 0x28c442f88530a02)) (q (w 0xc7e03a8a2f10ba 0x19c10a89010dd1 0x54425876f0e62 0x1404284831f0a8a) (w 0x2174518885f10a6 0xcc603a8857145e 0x5dc10080c911ad 0x1c2c1b384f50936)))) (q (q (q (w 0x12140d187e306ea 0x19c3ff800b0732 0x141c49e884f09fa 0x2174518885f10a6) (w 0x218433780df145e 0xdfc0108331025a 0x100443f83d507a6 0x215c03a85010a12)) (q (w 0x2174518885f0b12 0x151400a884b145e 0x1752064c853063e 0x133c1f683f3004e) (w 0x5442585a90192 0x217c28085090802 0x215c517885d1462 0xc7c2a4854500ea))) (q (q (w 0x2184363885b10a6 0x5a4088823c802b 0x152c26383f300d6 0x217462f84710766) (w 0x214c096885b145e 0x37c0058821002a 0x1b843f1407580ce 0x1fe419740c9937a)) (q (w 0x28fc59181890be6 0x324391885510fe 0x19c06f800b10ae 0x16a400483b300ea) (w 0x217c2a583990a56 0x216c23880151462 0x214c517885d1042 0x2184364885110c2))))) (q (q (q (q (w 0x56088816c8017 0x19e0c681790f75 0x188203ac90902d9 0x143c00540c983ce) (w 0x68e62b800a81bf 0x268211ec3730015 0x203c385431f883e 0x256408b8606865f)) (q (w 0x1ef43338c0f1846 0x1ad2198c82b18ae 0x24c42f788e30c8e 0xe04295833b062e) (w 0xe8454988f501ee 0x16d403588c5104a 0x76409b88630462 0x1fd44158c570f7a))) (q (q (w 0x7fc3d0433b8522 0xc5c4418a4d022e 0x79419382e50626 0x1fd409b86670676) (w 0x45e0ec80610522 0x8ec02c88010f41 0x45c2cd812b10c6 0x20ac0ec8c570f7a)) (q (w 0xcc443a411780c2 0x45e03081d9022e 0xe541f2850f16fd 0xdc409489788257) (w 0x27143ea41ff9056 0xebc3cd877b11b6 0x71414887f51056 0x4a418a831105ea)))) (q (q (q (w 0x211c33381ff06e2 0x16c407741ff8f66 0x1acc56e40ef8aba 0xd2c39f88ce8627) (w 0xcee2758a368663 0xcf638585671385 0x1c2a1a5c5171445 0x1bf21abc18316ca)) (q (w 0xdae3bd82d507ca 0xc0a1b7c0770015 0x50c1a6430385de 0x49c08a834c86e7) (w 0xdee29a84fa822b 0x1d6407f8cd70709 0xf6413b876f07ba 0x179c267862b0926))) (q (q (w 0xc9c0f98c9f0996 0x2bea13bc2e7026e 0xa3c57f438f86ba 0xd0619383250682) (w 0x240c193828f1431 0x128c1b9439585ce 0x75e18881d71886 0xdce0d2845b0341)) (q (w 0x22721d0c2eb1775 0xcca1d4c8ad046a 0xeba02bc05900ae 0xe440a48ceb05ae) (w 0xece59b800a8763 0x7fa136c26d061d 0x45e455890f022e 0x227a0ffc7c51141))))))) (q (q (q (q (q (q (w 0x71c11043e78d62 0x1b5c361860887df 0x15ac1e085ec883b 0x16cc2ae865701da) (w 0x250a219c1e30853 0x195c335820f14aa 0x1b0436a85b30aba 0x112e36c8868841f)) (q (w 0x1146106868d172d 0x114e18580f918f9 0x7222bc5970ac1 0xa043478b5908f2) (w 0x157432b866b1416 0x1dc2198251049a 0x116e2f68cde8867 0x115a227c44f0905))) (q (q (w 0x110c2c644578aba 0xff4219840a88cf 0x107452a8403172e 0x1b3405985b30aba) (w 0x11444c343fd8d86 0x180c1558a470817 0x19b2155c3fd0412 0x944140865516b6)) (q (w 0x1074201840d08b6 0x1b0c03b866b1532 0x157407884570556 0xa0632b85b30d9a) (w 0x78c201800d10b1 0x2e3c07686f104fa 0x16cc2ae86570cd6 0xcb419581a887fb)))) (q (q (q (w 0x295422c845d0b2a 0xf1422d824d083a 0x3c403b86570cd6 0x1b0c36685b30aba) (w 0x316c304432b88ae 0xcac4e7884d0806 0x150403b84db07fa 0xaac3618a6b0166)) (q (w 0x1b342ae80f108ae 0x1b5c14086570b66 0x14a462940f1940a 0x100c206860319ce) (w 0x102c1534281807a 0x157433582810c3e 0x1b3436b80b30b66 0x652140c6c30db2))) (q (q (w 0x8344eb898705b2 0x6e42c8858f0e16 0x2ffc1fe803d0502 0x16cc2ae866b0fd2) (w 0x1b3436b80b300ee 0x3162140c6c30db2 0xa0636c828102a6 0x103412886931415)) (q (w 0x8344c3845b069a 0x16442c783c1078e 0x19ac14082ab07fa 0x1dc2d9855d0cae) (w 0x1de36186cd0dae 0x337c22d842f07f9 0xbec49a4251849a 0xa06059884d069a))))) (q (q (q (q (w 0x115c07880771409 0x7ec00f4077940a 0x3e439340f19a0a 0x10ac22742ab81fe) (w 0xcae1d18a7085b3 0x1004196c2ab0e99 0x153c154850108c6 0xdfc3b642a98a9a)) (q (w 0x514049801e87fb 0x7e0b6817316e6 0xb8a050c3910141 0xebc682819504ea) (w 0x102e09380b30e16 0x23b2092c1251585 0x1702206cbd513ba 0x20bc2e78bd5093e))) (q (q (w 0x16e432d88ad093e 0x135c38887f6883b 0x100c22a82a68857 0x15741318279139e) (w 0x2c21586790dae 0x127c03b866b083a 0x29ac2dc88ad17aa 0x16cc4a2826284f3)) (q (w 0x1dc18e866b0aba 0x196c13c8bd5093e 0x1b5c4568a6b09ae 0x29ac24f8750854f) (w 0x31ac47642a7854e 0x1b54128441d97aa 0x195c03b831d041e 0x632107c5b30aba)))) (q (q (q (w 0x241445d425191ce 0x23b4246849f041e 0xa9c13c88ad17aa 0xf2456789ce8857) (w 0x245c3408b668867 0x2f54476848d0c6a 0x15d43ba8417192a 0xb9c124881f185e)) (q (w 0x1234153800b0856 0x105e03b88d5115a 0x16cc43d800d0865 0x15741318657082e) (w 0x9e45ea849f0cd6 0x22b403b82a7063a 0x1dc10788ba80ef 0x22b45ea8279054e))) (q (q (w 0x4743fb4077893e 0x9e62968526841f 0x16cc13189e10ad5 0x227432c803f0aba) (w 0x22ec23885ad00ee 0x10a2131c8dd0db2 0x16e42ae856b1916 0x196428a84b30d9a)) (q (w 0x212403b889d007e 0x29aa131c6d704c6 0x98c03b889d0962 0x2c0948b4484c7) (w 0xfc13180ec854f 0x24645ab407780ee 0x4c27883c281db 0xf0e05d8ae284c7)))))) (q (q (q (q (q (w 0x105e09d83d5099d 0x193a214c0070211 0xc0c194442b86aa 0xd7c0414433864a) (w 0x127c366890e8107 0x5be24c816e88a3 0x69a22ac5110a9d 0x202a0d3c0b9074e)) (q (w 0x5dc0d389370a1e 0x29449b41138226 0x1d4a0c6c1a7031a 0x1ea222bc653095e) (w 0x42a22cc01d0032 0xbbe31982ef0492 0x116e2a8898b1a69 0x240a22ec99111b5))) (q (q (w 0x1104404446f957e 0x4dc19381e70e72 0x143457b447985ce 0xd7c2ef86a08907) (w 0xb9c6068478890b 0x26e4220873888f3 0x1da220c2e7181a 0x29c1a440778d86)) (q (w 0x12660a48b8c8917 0x1dfa24ec3710015 0x29640b944a38bb2 0x12c63638842895f) (w 0x1b2c2a284d79052 0x20fc41b875d0fba 0xb9447f852d0a5e 0x240c0058371064a)))) (q (q (q (w 0x135a1b8c6bd108e 0x2bd4147832705ce 0x20fc351869f04de 0x2c0c684426f9092) (w 0xfcc08e8a1489af 0x4b409b84c70fba 0x27644228009106e 0x18745848af489bb)) (q (w 0x135c1378c650d4e 0x11c400484dd06e2 0x211c41f88431706 0x21244ec88450d7a) (w 0x1b1c41c852d0a5e 0x11c4258426f9092 0x2124137854b06e3 0x2fa457a895a84df))) (q (q (w 0x185430e8c07051a 0x28b434e835d06be 0x13f40a988230016 0x1ba41e686ce851b) (w 0x4dc65584cf1202 0x2e0c238828d0fba 0x162420b86c71086 0x276442287fb107e)) (q (w 0x20dc28485011072 0x1af4423826f0a0e 0x1240e7428d9092 0x12609b8b5f02c2) (w 0xd22151c7630545 0x2fc385825f18de 0x2d8c0d4839f017a 0xa8c0e780210f2a))))) (q (q (q (q (w 0x1243ee811d0482 0x150c2a28c950802 0xdb4146852b0a5e 0x14042838509106e) (w 0x20e41cc826f09fa 0x1fec41f86bd108e 0xa43ee40499092 0x2d405f87bf187a)) (q (w 0x1e545c981a90162 0xaac0ae40298042 0x1eec04e40b19a16 0xe7c385840b00b2) (w 0x52448f8aa302d2 0xa405887dd023a 0x14bc20086c7141a 0x13f41c987fb107e))) (q (q (w 0x142427185450a86 0x141c41b8b370016 0x20cc29586bd108e 0x2c6363825a8053) (w 0xd5a014c0291071 0x2e406a8b391726 0x2fe3fd870b075a 0xe2c06a853d0915)) (q (w 0x3c40a780b50352 0xdb41c987fb017e 0x2d41c581be817f 0x3563fd80f1029e) (w 0x5fc31f8d271079 0xdd40d083890892 0x1f7401080ec82ff 0x20fc09681491726)))) (q (q (q (w 0x1c2c05c817e8043 0x20cc1c986710ff6 0x1b1c06a884281db 0x20dc27e837101da) (w 0x140428480210a0e 0xa405886bd108e 0x12f206ac83313b2 0x18fc329809d006e)) (q (w 0x247c491816900b2 0x1efc5ae87dd023a 0xa427e802101aa 0x20dc28485011066) (w 0x20e435e88470a0e 0x20e405880088043 0x1ad2014c9d9108a 0xfcc29583d31a7a))) (q (q (w 0x12f423984f10a96 0x1e545c680370f7e 0xbec03580590162 0x5a4326863f0ca6) (w 0x4740a48923123e 0x20cc1c986710fba 0x20dc4ec88390042 0x14f45d9409d8052)) (q (w 0x35629e8d0c8163 0x2b5a05fc523017d 0x12dc09387951726 0x14ac05f842509be) (w 0x150429184710a96 0x2fe50689d90726 0x3b631c864b0975 0x5fe22780370d6a))))))))) (q (q (q (q (q (q (q (q (w 0x28c59c80d109be 0x3541b58b93024e 0x2fc1a4853d0176 0x1b1c42189990f7e) (w 0x20dc04e815306da 0x19c41c980210052 0x1fec2a080491066 0x57a010c84913b2)) (q (w 0x1a92014c07f01fe 0x6d2010c8490042 0x1a0c1d040498c72 0x2fe094800a813b) (w 0x25f2094c8110c15 0xf0425b41b58a5e 0x90608e81cf8a46 0x2a08dc11b0015))) (q (q (w 0xbdc005425b956e 0xa36408843484df 0x224a151c6391569 0x64a155c8d100c2) (w 0xf9416a8a01033a 0xc7c23583f48327 0xbde1bc800a833b 0x2a0e8c1d10015)) (q (w 0xc5c00543499572 0xc5618a800a862f 0x2a1abc3650015 0xc6400541238246) (w 0xc46188800a8633 0x2a1b2c6650015 0x47c005410f821e 0xdc6333800a823f)))) (q (q (q (w 0x2a179c2f30015 0x76400542f585ea 0x7760ee800a83b3 0x78a0f0c1e10015) (w 0x288400541e385fe 0xe26543800a86f3 0x2a1f2ca8b0015 0x2f74005440b934e)) (q (w 0x122e5d2800a889f 0x2a258cc050015 0xbfc45f44bb97b2 0x13be49b800a89bb) (w 0x2a14fc29f0015 0x24e400544f59216 0x14362c9800a89f7 0x337a1bec37d0015))) (q (q (w 0x1d74005450f85fe 0x14563bc800a8a23 0x2a0fcc2ff03f1 0xedc00542ff900a) (w 0x8a6114800a876f 0x2a293c7370015 0xd4c00545358d36 0x3ce079800a86a7)) (q (w 0x2a1a7c34f0015 0x1a4400540e781ce 0xa46148800a8a87 0x2a2a6c9310015) (w 0x75c005454f8c7a 0x45e08b800a83af 0x2a095c12b0015 0x3bc0054125824a))))) (q (q (q (q (w 0x44e089800a81df 0x2a0c6c18d0015 0x384493400b88ae 0x1dc44840e1892e) (w 0xaf411244579132 0x1b241d444978b56 0xae425086a28aab 0xdfc4d587750d06)) (q (w 0x41407e8c0d03da 0xb9c4ad8cb91372 0xcdc31f851c81fb 0x19cc5e38375075e) (w 0x2a142b641058aba 0x186c1f9863b03ca 0x88c1dc81c50bae 0x125c4ae847509ce))) (q (q (w 0x19d415e808714da 0xcde10a85a90c1a 0x125e1118a6307e5 0x1eba250c1c7061d) (w 0x11622b0c14f029a 0x32422b9c5170a46 0x1b24456458581fe 0x37c52484ee8b0f)) (q (w 0x2d40bb84048b17 0x3540d481a5106a 0x19c41d2803109ee 0xd5c18c44058166) (w 0x134c139435785ea 0x6340d380de84e7 0x13de0908a08831b 0x164e45586d3113d)))) (q (q (q (w 0x6c22cbcbd511d9 0xc5a2d9c6e70e2e 0x1ada2dcc6370c8e 0x16ee0b68171021a) (w 0x16bc33a84e7114d 0x173e36388ac8b83 0x17722eac6630b82 0x155444f45df8846)) (q (w 0x8922f3c49f0a0e 0x287a2f5c0870b56 0x54c4548c3705fe 0x17aa303c12309ea) (w 0xb2c43745eb857a 0x203c2f588a70c13 0x17ae0918311038a 0x181c2f586890f91))) (q (q (w 0x194c17a87af04be 0xc5429381e103ba 0x48c331880f0622 0x48e24e84bb1072) (w 0x20e435b85d50f91 0x1d4007824702e6 0x1d636188ac801f 0x3e00785d59152)) (q (w 0x22aa18bc2e5062d 0x17c0d445eb8da6 0x17e0a483331546 0x181e149829712b5) (w 0x31e463284e90aed 0x1cf42ec84450ede 0x190418d44458bb6 0x1d9c22284a30bce)))))) (q (q (q (q (q (w 0x68c17386070e7a 0x228c4ae85db0c36 0x263423b833f115a 0xb3c3de889f0f92) (w 0xebc36482b105b6 0xe6436388a7065e 0x22b440786bd1156 0x91c48441a38baa)) (q (w 0x175433a84d91886 0x312c341825c848f 0x31cc4c9432f8d46 0x37606d80dd0f26) (w 0x1cec3b283d10efd 0x28b408486ff0e06 0xcbc280850901ba 0x7140158247093e))) (q (q (w 0xb9c4dc830917a6 0xd6c10a81531146 0x1274455889f08e2 0xa1c16183af0d92) (w 0x1b1c45386bd0346 0x229c2d488ad0732 0x37645685d50d8e 0x111438c8b150359)) (q (w 0x3194209835d0e7a 0x15442a5861d081e 0xac45f784710c0e 0x30342d581531146) (w 0x37441c85e705ce 0x175424f8555113e 0x92c3ab83848347 0x3f41438683048f)))) (q (q (q (w 0xebc1ad870b0826 0x127c2aa889f0346 0x22b41cc880f1146 0x37441c82e7181a) (w 0x8744c740fd8baa 0x186a0d1c40f0886 0x92e2d582b50c0e 0x15d42ac85c30a1d)) (q (w 0x3841ba87b10c6a 0x54c63286a30a02 0x2234331860d0cea 0x17541ad83090392) (w 0xcbe2ec85d71072 0x2aec1f6821d04a5 0x18d42ac85710772 0x68c2a580e10d2e))) (q (q (w 0x198c0a985d7065e 0x7142d589b9111a 0xb9c1ad83090392 0x175441c84710496) (w 0x1d9c1df8aba81c3 0x1a9c39e821d0a12 0x92c0708c9b0c3a 0x227c18481c908e2)) (q (w 0x228c1d786c906b6 0xb9c60685ab0732 0x128a070c5d51072 0xcfc39e84450ece) (w 0x228c2e087c90ef6 0x2234331860d101e 0x16ac158861d0c36 0x11c41738c0d0496))))) (q (q (q (q (w 0x47400784d3113e 0x22b407e888d01c2 0x3e2ea80dd1072 0x3c070c6bd1155) (w 0x3e45686c7114e 0x19418a82f51495 0x22842a183650aba 0x1ac0f281ef02d2)) (q (w 0x7141388225043e 0xe641d783110562 0x203c36388a70b56 0x46c24e85d51072) (w 0x3e06e88ad001e 0x2dca06ec26f0629 0x7843d780fd89b2 0xd2424e826f0622))) (q (q (w 0x15541b286750236 0xf6a091c5d50246 0x229a0d1c23f0bbe 0xa0c022421d8d8e) (w 0x1a82129c1df0ae2 0xad402842838c5a 0xcbe44287f480a3 0x1843f381ab0f91)) (q (w 0x190c599432f865e 0xf6451e84c88693 0xff21e8c52f0be2 0x77418c43d996be) (w 0x175c3318b8687fb 0x148c5a64445838a 0x132623286148947 0x240a274cb6d0955)))) (q (q (q (w 0x942287c95b009e 0x21ba01ec03d085a 0x94617a81dd05e2 0x13e2178c81f09fd) (w 0x23d4454442d8b5e 0x15de24a8a9289f3 0x822e0c9e90d45 0x263418d429f853e)) (q (w 0x182e28389be8bbf 0x187e09781330dbd 0x264c663804b0dd1 0x2f2438e87290c3e) (w 0x237c28384568097 0x22b2310c57500ee 0x165231bc89d17aa 0x219a31ec59111d2))) (q (q (w 0x19164348865046a 0x1f22025c2e70095 0x82327c7c717aa 0x14f459841d983b2) (w 0x8232ac9e30d6a 0x784188423b8476 0xd9418a411f823e 0x1966087826f0caf)) (q (w 0x196e31d86510629 0x372332c4711a69 0x127c26c40dd821e 0x23bc1db410f96e6) (w 0x22642a584fd032a 0x11dc35a852b021e 0x2b3415088d90dba 0x22dc1d7881d0596))))))) (q (q (q (q (q (q (w 0x43e08d882704be 0xa8641386090db9 0x1a54150838d021d 0x97c08f80dd110e) (w 0x194c32684f5104e 0x221a06ec365062a 0x24843448c430a4e 0xa861be83e2821f)) (q (w 0xc4441382510a21 0x248462182a10a82 0xb744374251916e 0x6f425d81d103ae) (w 0x18407e41d18622 0xbd43cd86dd069a 0xd940ee831510de 0x196418881bd0246))) (q (q (w 0x47c12840fd823e 0x2f4406e40fd81fa 0xebc13881d1021e 0x1b1c1cc86bd0522) (w 0x37608f831101fa 0x43e31c864d0629 0x37636486c301b9 0x13642b9868b0979)) (q (w 0x14f408f834d16e6 0x13d41cc86b513c6 0x18fc33a86c9021e 0x37432b826f0ca6) (w 0x9c45b8410f8d8e 0x7441cc83af0f76 0x19d418881bd0d92 0x1b1c06e865705ea)))) (q (q (q (w 0x135417f40dd821e 0x144432984f5143e 0x7464a88020821f 0x51c05e855316e5) (w 0x774095834d04be 0xbd413781bd023e 0xd3205ec3110cae 0x75e5b98173006a)) (q (w 0x1540958407139d 0x47c1a6814702d2 0x1b3408781d70cf6 0x18fc13780bd01fa) (w 0xc440de865b0cae 0x1b5c07e40bd81ba 0x2f436d80bd01ba 0x3762d58008817b))) (q (q (w 0x8205ec49d0179 0x46c05e40fd8122 0xb9c3fe8020817b 0x84c1c3805e821f) (w 0x21dc472859f0a56 0x1b0c246896b11aa 0x1b5c36188dd00ee 0xb7c109810e80bf)) (q (w 0x27341dd83bd0ee6 0x23942cf852d0a5e 0x1b0c46a848d017a 0x1dc463850700be) (w 0x2b8436186f90d86 0x175202fc6750baa 0x17e33a805f0b2e 0x255208fc5a714bd))))) (q (q (q (q (w 0x17044dc405f80be 0x6f608e82728257 0x1be20ebc5bf0041 0x15c3d341dd8d86) (w 0x5245f688eb14ce 0x13543618877070e 0x3364548421380be 0x1ac08882230f4e)) (q (w 0x18340b88a6702da 0x84c0f781dd0b42 0x13543618077118e 0x43a0eec02100be) (w 0x1dc46381dd025a 0x43e10986c3017a 0x5cc0b88121149d 0x77602f84d50d86))) (q (q (w 0x25c3d38a4f0029 0x1b0c08781dd0122 0x8200ac05f09aa 0x131461d405f846e) (w 0x1d7c4c984650086 0x1436f80830496 0x12541738add0392 0xfc2021c35d0926)) (q (w 0x204016819d1436 0x24a406489fd0e7a 0x124c516835d0086 0x2b742d7862b092a) (w 0x1dba021c2e7181a 0xf3423586350d02 0x7bc1f883f50eea 0x2060408b25005a)))) (q (q (q (w 0x1a643b7846b04d5 0x2a4c22187d90d02 0x1b9c16f8589099a 0x1cf439f87ad0102) (w 0x3244b682c10e72 0x303456e85af1252 0x319459d408185ce 0x1dc43d682170c6a)) (q (w 0x1439c873f14ea 0x25da041c1c905ce 0x1a8c51b85d909c6 0x1a0c1ed82b91372) (w 0x2461738add06ba 0x79c15a83e90445 0xf4c04880830496 0x10c1738c0d0b5e))) (q (q (w 0x1b1c45d40918392 0xf2c0f28994821f 0x77609b858f0b22 0x892109c2d70509) (w 0xac5324225997a 0x21340dd843e846f 0x682128c6ad046a 0x18431b41a1816a)) (q (w 0x219c0308c1c84df 0x10d456c815e84e3 0x12441dd877309fe 0x129c2558bb116de) (w 0x219a139c5a9105a 0x21cc2d482918012 0x1b1c1a642a190ca 0x165c15542b98f4e)))))) (q (q (q (q (q (w 0xb2e03b896a8557 0xcc2092c0bf0249 0x49c13142d78b9a 0xbd62d0858084c7) (w 0x2a17fc5c918f1 0x171c3cc400b86e2 0x1462d08050862b 0x3ca198c63f0755)) (q (w 0x171c4d140f38166 0x7f605181fc8757 0x18f2089c01b0225 0x72400243b78cde) (w 0xef634a8408800b 0x82167c2cf0041 0xb4c01042d185a2 0x74e0e9802085a7))) (q (q (w 0x82161c2c30041 0xb7401042db85b6 0xf8e2de802085bb 0x82203c5b50041) (w 0xb1c01044098b6e 0xb161628020858f 0x8204cc0990041 0x2540104097812e)) (q (w 0x23e0478020812b 0x82100c2010041 0x8140104207840e 0x7560ea8020840b) (w 0x820edc1db0041 0x8cc01042038406 0x8c611880208467 0x842010c2390041)))) (q (q (q (w 0x8540f14211842a 0x8e610a82e283c7 0x27a171c2150b85 0x1834273409f842a) (w 0x10fe2e487a4842b 0x15bc2b4827d03c5 0x1246102859484fb 0x29d4303852f1a35)) (q (w 0x47c65c8c0d0c52 0xf4c56d81ef0efa 0x12ee17385a30b8a 0x15c2248c6730921) (w 0xa462344d58cc6 0xd02273c05307a6 0xdc418c43418c3e 0xdc6102891e8633))) (q (q (w 0xb1e16982c704bd 0x1122169c20514f1 0x12441cd898700ca 0x1f4c6408a4089eb) (w 0x1346268896e8a23 0x201a293c5670ac5 0xce33180350066 0x132201ac7690abd)) (q (w 0x149c15c44c98be2 0xec2b84527941a 0xec0f14437886e 0xee2b8843904f6) (w 0x4dc4e8857b1325 0x76415341e38c5e 0xa9e04b8bbc84f7 0x10e65f680570571))))) (q (q (q (q (w 0x30040b9803704a1 0x94626981bb023a 0x1b9c23584650ee5 0x12dc1dc838307ea) (w 0x2240af80f701f2 0xf4c53945538052 0x15ee13f84d48ad3 0x4f40c483b9077a)) (q (w 0x160624f803f07a6 0x163e3fa80610fc9 0xc2a2cac1f90f89 0xd7417482c10332) (w 0x8c20ccc71f0e6a 0x50c15c41d383a6 0x7840224597828e 0x80c48f4437886e))) (q (q (w 0x76c4f845a18296 0x822dac4070aba 0x12a619983390952 0x822dbc3c709a9) (w 0xa022dec2050812 0x16fe4268333041a 0x4b406a84e10d15 0x21a453a89931876)) (q (w 0x7142b883c70b7e 0x87c1f583e90f96 0x88c216808708ca 0x175c33184070aba) (w 0x1b1c45a86170c36 0x2f445d88b11026 0xa5c147828b0702 0x22dc2cd8009111e)))) (q (q (q (w 0x2a54457442d802a 0xa5c147859b085a 0x22dc2d18a94885b 0xa5c14788af002a) (w 0x540b588b68b7f 0x5ae45d86c7116a 0x11d43e582db0535 0x22d440985a90c36)) (q (w 0x111430b429b8d8e 0x223c14d85ab043e 0x16fc36388b502d6 0xa2c1478297085a) (w 0x22ec00a88b70702 0x77c15c416b850e 0x2cb40a5814504aa 0x7940f38869123e))) (q (q (w 0xa1c40981c5043e 0x157436388b5056a 0x175c2db82b883bf 0x247c30b814b028a) (w 0x247a14bc1e50526 0x1d2c2b8442d8292 0x5a40a282b9078e 0x1ac216820d162e)) (q (w 0x157415a82970446 0x22d42d5866303be 0x29ec43441df8d8e 0x374447839903be) (w 0x22ec1f386c7116a 0x2f400a88b702d6 0xa5e2f9834683bf 0x22bc0f585a5152a)))))))) (q (q (q (q (q (q (w 0x22ec00a88b703be 0x247c0968a2883bf 0x22ec14b8a9503ca 0x22bc00a88b70b46) (w 0x2f40f9895a83d7 0x7ac4344297915e 0x74a0f5c16b052e 0x95415c82cf012e)) (q (w 0x18fc328865305f6 0x74e16985a1040a 0x5c40b4811d09b1 0x1f2c2d487ee852f) (w 0x240c09682970132 0x22d40e9886912b6 0x5ac0ef81eb0d8e 0x22dc4098287017a))) (q (q (w 0x24a20b5c8bb002a 0x2d020efc02f005a 0x17dc133861515ea 0x1b8c62387a312b6) (w 0xfcc1e683d503be 0x16a423a8a6d01b6 0x25c04c87b70f96 0x5ac458806b01fa)) (q (w 0xb9c36388b50aea 0x2f445d83e71172 0xa5a0f5c015116e 0xa5e0f58015025a) (w 0xac416185ef0535 0x101c2ae80210b22 0x5445b88bb0cde 0xb9c14b83250702)))) (q (q (q (w 0x5a2010c1eb017a 0x81c4c9812d13ae 0x2f40f5802103ca 0x25b411b89b88043) (w 0x10c04041eb95ea 0x54c4588237052f 0x2b7406e83e71172 0xa6e1738015116e)) (q (w 0x24a44dc835d0009 0x22c409c829b000b 0x2f41f388b902d6 0x22ec36388b50042) (w 0xa5a14dc015116e 0xf9c45c81531162 0xa5e00a88b701ba 0x54c14b81c913f9))) (q (q (w 0x22dc06e82e715ba 0x22c40484297802a 0x3741f388b902a6 0x110c0408015116e) (w 0xa5c2c48495099a 0x22dc1f388b91162 0x103c0414081802a 0x85c1ae8589092a)) (q (w 0x20449489b9000a 0x16ac606829b1326 0x5ac45882e70042 0xf9c45c8575017a) (w 0x1b1c45a8015116e 0x1ae420040219176 0x13b439f82ff12ea 0x1334265835d0886))))) (q (q (q (q (w 0x12540728c0d0616 0x16ac0b588b105d6 0x5445b83e71172 0x1dd46328cec8103) (w 0x6fc1588617044a 0x20e2d580bd06b6 0xc2c2f0862d1349 0x20e396808281cb)) (q (w 0xd7c39f873905fe 0x21a445d88b101ca 0xd7438740e5817a 0x5ac07284ca844b) (w 0x8436388b50aea 0x22e405e88bb044a 0x39600a88b707ce 0x24b414bc2ff194d))) (q (q (w 0x18cc3158493181a 0x15d40b588b101ca 0x89436388b50b56 0xf9c45c80bd1176) (w 0xe0a072c015116e 0x7243b486ed077e 0x3034186873f0e7a 0x22e4112816b1162)) (q (w 0xa6e00a88b707ce 0xa6c31985d11201 0x15d404080e507ee 0x1b1c45a85ab01ba) (w 0x5445b88bb017a 0x133422184ca8103 0xa6e04982b881cb 0x5a417d87cb00b2)))) (q (q (q (w 0x52449182bd123e 0x16ac0108869081e 0x22dc45d86c7116a 0x20407b8919002a) (w 0xb044a384008103 0x10aa175c9750bb2 0xf5417583db052e 0x18ac24a8493181a)) (q (w 0xa5e2658901099e 0x103e18282ff0c29 0xfa4496836107dd 0xf6c67f840f08d6) (w 0xbfc04185e087d3 0x22c44ba873f0e72 0x20e2ed88691176 0xd7417485e10f61))) (q (q (w 0xfa463285d90106 0x15d40b588b10982 0x1b1c45a85ab0042 0xf9c45c80bd1176) (w 0xe0a041c015116e 0xbac3b9800104b2 0x106c21542598bb2 0x125424982590d3e)) (q (w 0xa5c04184cd0312 0x22c406e85ab0102 0x22e42ba80bd02d6 0x22d400a88b707ce) (w 0x235a040c8bb0d8e 0x93412b864d0ca2 0x74c16985a1040a 0x2e2a041c3930cde)))))) (q (q (q (q (w 0xbec10687b7162e 0xcdc491891f0f96 0x374040888f025a 0x22d401088690106) (w 0x22dc409866f0d8e 0x1ad2010c8bb002a 0x79454a85ef18da 0xe4c491891f0c9a)) (q (w 0x22bc2d288bb0ce2 0x20600a88b70042 0x32e456e8c0d03d5 0x4b4040886905ce) (w 0x240b581531162 0x8445780bd0b4a 0x5445b83e71172 0x22bc2d285688103))) (q (q (w 0x20400a88b70042 0x14ac2f7862683d7 0x95e1e984cf147e 0x21a41c981eb03ca) (w 0x22dc2d28081198a 0x22bc05e88bb002a 0x4b412b40818042 0x22bc45d8393123e)) (q (w 0x30ac51a41eb8042 0x124c223834704af 0x2a4c19084cf0312 0xf9c45c88b1064a) (w 0x5445b82e71176 0x8445783d3017a 0x1e1c625819884b3 0x1a0451a85310836)))) (q (q (q (w 0x22e445884c30c6a 0x5ac00a88b707ce 0x22bc1e98081017a 0xd745a042978042) (w 0x1214615842b180e 0xa5c472862b0926 0xf9c45c88b10be2 0x2f40b58015116e)) (q (w 0x8445783d30102 0x22bc0fa82e70af2 0x9641a38139017a 0x7940f588690042) (w 0xb0c5fd42979176 0x31f41ad83af059e 0x32dc314852b090a 0x4e41cc82970afe))) (q (q (w 0x7d41e98259025a 0x204c0f5886905ce 0x5445b83e71172 0x8445780bd1176) (w 0x22dc2d181e50102 0x7ae01088af002a 0x29d41248af518f9 0x2040b588b112b6)) (w 0x2f431483550c62 0x168c1e985830c5e 0x22dc1f388b903d6 0x20601088af002a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2535563670040953260794049395326994),(3,10847144930335655264275),(4,66527433515093),(5,8744716073670656098356),(7,10268360759),(9,119860593524869),(10,2039961),(12,119860593524871),(14,119860593524883),(15,7969817682696907923569),(16,1040454669493338199),(20,29138736037893),(24,1116993323036344440),(25,8560280159230396276869),(26,15053011584692426702852),(28,120958896783493),(29,4949492319301976595413297862713385),(30,76170591772478738989023380),(31,17047003220),(32,9003056067342853505173),(33,170161290326080233382468235773565808746520),(36,1130524467044843668),(37,30830744594392693826854916),(38,9297848144166682435708),(40,508963388110790697),(43,104465886683271),(47,1044926384022028328),(48,139102516093015),(51,7010609513809950417036),(52,508960090381541455),(55,508963937195270151),(56,391835709717291015),(58,2039894),(59,2040039),(64,8264830457893716942903),(65,9408879909721980739624),(69,257522661221307960915172458512),(71,79723788034088),(72,11419330890557434035152319308281192960089924083736),(74,79723788017704),(75,84121834528808),(76,84122371432488),(77,1010191112428476779567883362380),(78,4612127419023585878035),(79,684622468900487209),(80,12282282119),(88,9408965512752537256086),(89,1966243),(94,1253428),(95,14295408692),(97,65591236260552650184065161),(100,3837170492802037260324),(101,3837138962656239214599),(105,3910984493443620110358),(106,1148531717184864401),(110,544997683157966889),(111,103915527094324),(112,17113776214),(113,1148540514217672758),(114,47834259382294),(115,131951395651636),(116,544974042382540825),(117,103364227653772),(118,1130522268021588116),(119,132506654711860),(120,8117526762516657520753),(121,72544109484058575287402548),(125,1824004580007124998),(126,84121834545192),(130,8523278572046664351894),(131,468430990793383983),(133,3099287203109908037636),(135,16175071328),(137,1148539960636350516),(138,131955690741894),(139,138546787590196),(141,10268876852),(143,463922444504588329),(145,10268360756),(146,81922609545268),(148,262474421489161484301217505289),(149,4949442797771026957728874957824053),(158,463918594938707993),(159,3172948079714691497988),(183,1098998720098902164),(186,30830818381368988665061396),(191,23295425663328979656730324974697896842064867434629),(192,563009333156831302),(196,67625804152854),(198,77077212084469148891095092),(200,74961518230260843644379256),(201,990906280049918097),(204,118781573940566444449562664),(205,1004423673317326988),(206,4612235519711314026504),(208,855768601663250567),(209,13429792697192867651637),(211,1148539962515472529),(215,14610330271413866733609),(217,4169428084752130580505),(218,53332153065504),(219,1842001386330562566),(220,1071984270166646959),(221,123709353918617),(222,1099002018432041113),(223,140200350507184),(224,5172564151739347282571593406758982),(225,1144050650633117737),(230,1315075283132653572),(231,118761551667348),(232,136905708208168),(233,77077544220449063893671976),(234,11611185192),(235,16712015912),(236,11073388584),(237,11074052136),(238,609138438975003871652071530521),(239,37936842579973),(240,11074052148),(241,3800475183379724541977),(244,614092012816045240081272307845),(245,1008890435613679655),(251,262460819745340580137078677510),(252,1139537709519003701),(253,120960574783635),(254,8154420244067006873733),(255,139103656943718),(256,127005338427432),(257,100616522227752),(258,127005875298344),(259,127004801294376),(263,139652272136216),(264,1035923583015108649),(265,8892393596405767504012),(266,9150684000998402629649),(270,17113677910),(274,68723436593172),(275,1010191112170172821290177101856),(276,1080994216388567092),(277,140202699489376),(278,68727060734029),(279,1116976830362067064),(280,792724804889280552),(281,1044931881714614312),(282,123703179010133),(283,3099219650765100589062),(284,8855234388183684874281),(285,1044931881580167208),(286,16980090932),(288,118761551667353),(289,508963937866588197),(290,2535563671855190409825249164050436),(291,477416199010238508),(292,47834259185671),(293,36574175367821401210085417),(295,29140346839060),(296,8301994200506114973817),(297,73752813807614341028053125),(298,5172618633494152180603390147264674),(299,20771662167917445267984601810526126150),(301,1121500773102043188),(302,32038674249289998237212676),(303,102266259734690),(304,77077544251975361669415054),(305,981903480318443653),(307,508967238012370989),(309,906206264896267624863316426793),(310,490925348289355796),(311,139654956261463),(312,139100435718198),(313,2454451368531065294199149744562196),(315,2535563674878206250424883346841625),(316,53332421566486),(317,14294614056),(318,73753035303663857673084969),(319,1022438075987951764),(320,631421962853593767535382151300),(321,68726724984883),(324,2150192938835204849946949694619718),(326,1787985682753593353),(328,819721659614928950),(330,30239925592079),(333,689131017068421254),(334,138554573168781),(335,103366374359080),(336,1117009268035166262),(337,138004548583588),(339,1013427024415465512),(340,2535563673064706808994607298510873),(341,68177841971287),(342,1108012517094187151),(347,980482667179396270340092207128),(348,9798992004),(352,68723436593188),(353,11879702568),(354,97318524297256),(355,1085469776657268776),(357,2039910),(358,1085469776657268881),(359,11879686184),(360,97318390079528),(361,1148544910854864936),(363,4575346525265165926444),(364,1080995317242536077),(365,11879456808),(366,16174686248),(367,1787976884513071108),(369,1117024664621465641),(375,26297235877349137984954372),(376,119989798720873472211722246),(377,12282388532),(378,508963389318750249),(379,12684992564),(382,391835709247488007),(384,468422195371499527),(385,32038563591343554183880708),(386,563012081197359145),(392,103365100077108),(393,47832447131655),(394,4132561606655657492524),(395,1098968478964416563),(396,7859159749997756579892),(397,42374213577169033840686215347518963760),(399,68727664648261),(405,1148544910854865071),(406,15089828494601804316697),(407,64380908353263935440035873),(408,972894631259308211),(409,104465886920854),(411,1107952036370259985),(413,232759024621528839717696741380),(414,8117418661831949516936),(416,7890164376989027539513791207383044),(417,1098999269854716051),(418,47832917008403),(419,17113677920),(420,1148548762098712766),(421,120410818969748),(422,131951194325124),(423,1017926228882333748),(424,9076897086833086128283),(425,105015642701876),(426,563017031214342189),(427,1098981124422664244),(432,262470492369517728868474404903),(433,66526292647977),(434,2007092),(436,2292169807571370176393482675994628),(437,999896434928132238),(438,17114554581),(439,15503646772),(440,1148544910854635560),(441,113812205420694),(444,9187586561774139416628),(445,137454054760658),(446,16980287540),(447,224851335888900),(451,1564726),(452,124807187562548),(453,797226204553945230),(454,140200551743650),(455,68725651234869),(458,2150190451166623618250239922814980),(461,105015642783906),(463,140202632241302),(464,549493036447866899),(468,139653077958777),(469,4132561614353581309996),(472,1085494516407263385),(473,14295687220),(474,950348591616016516),(475,9408884439714182250630),(478,8855504629448483774586),(481,932341891499958408),(484,116561924366468),(488,4169432591650964299855),(492,20771479608897131142383762151286390790),(493,68726724976693),(494,262474421489161483201370275844),(495,98531291680774055686422596),(497,16175145000),(498,124805576818740),(499,139103254290528),(510,9002857882568352759860),(512,1837526928123871308),(514,5172628539734697185774288241721464),(515,15638257704),(516,132506789404712),(517,1098981675453677620),(518,436896998315434009),(519,20771479613851007473328132984813240361),(520,986377388634980484),(521,563017030140862524),(522,563017031214661709),(523,51682885427207),(525,57180846399558),(526,53332153114644),(531,8154384215269987958924),(532,48854727042712331440346837525182193668),(537,32038821863774984626946052),(538,218254735982601),(539,604183051044121657820012650548),(540,7969849224387309486212),(542,468430991934496847),(543,2271904729733100517136002940346386),(544,2535563661880814667870792604524569),(548,1040435979809554582),(549,136901412257846),(550,9408879933364500881543),(551,120956615032884),(552,16711123029),(553,18135842874295424141959174),(554,2515281263461018231586559636373536),(555,116556286443604),(556,131956026753228),(557,1080943081916432416),(558,76171181631376703397109785),(563,3911137635074820374599),(566,139650258886788),(567,14646994047942407692292),(572,309517049565559564241887109145),(577,105181158474429108314603596),(578,563017027187785773),(579,131956429430928),(580,1071984270166769830),(581,11946467380),(584,8560329705973257527336),(587,4990062091780815244786372289306632),(588,100615582785669),(590,1548340),(592,270245117720600596),(593,959379433189441681),(596,609136623778200762978118205480),(599,65287639575434805530558517),(600,100616321007668),(603,990910679573102740),(605,2535600813986300550983785598328873),(607,9261364524272049627284),(612,508966138500931663),(616,123709622493304),(618,1062973771169169572),(619,34155991687203214269472790),(622,8264825944947502260245),(627,1764745439023238241396491630592018),(628,73752813663463964821594132),(629,423386197420032007),(631,1148513574035144756),(632,121510330744965),(633,118478493705750165850341382),(634,574474002033355355844846567464),(635,990910679572750469),(636,1116958685198532630),(637,783716505988833332),(639,3911124121526621863942),(641,252565763055637102942576877574),(642,91812912341014),(645,508960090381574231),(646,1112516665537757236),(647,34088551882759),(648,74958714018894321853972505),(649,120410818642060),(650,1062973771168653364),(652,30238717452295),(653,8523251549349388402833),(654,1099002567047127213),(656,53327991848977),(659,544758000260131582424323817604),(666,140200014569524),(673,846758102799622196),(678,137999716352052),(679,116009483796532),(681,2453376011196375798934682841090284045019062294),(682,15101231225),(683,1013430876934627473),(685,26106183779),(687,11953958580309222031364),(688,100615448461398),(689,936845489248239751),(691,990889235673391244),(694,129757942939812),(697,131956228137166),(699,56630687481875),(701,8707854111820072910996),(704,345766766094204546349946256306287201689622),(706,238718270792998917),(707,1843286),(708,51682885427219),(709,77077138351540447627845684),(710,3911137635074820390988),(711,5608368711287790272536),(713,8322285654),(714,9334737114967692730421),(715,10268893316),(720,1148518520562180136),(729,3541923490836615577604),(730,127007888285736),(732,135800693096500),(733,972861642219069526),(734,8892371075659052679208),(738,468430991934283783),(741,66527634972742),(743,1974358),(745,4169432579004164341805),(750,1639371844329504812),(751,2843679882234399119056978591793358854282674224),(753,53332153065494),(755,563016480116621397),(756,508960088904769543),(757,15100510294),(758,1135039063399170220),(762,1648379043718479918),(770,1148555360443424943),(771,61026586763311),(773,563009333559468052),(780,34156139369251540314693640),(784,9298199461219823001693),(785,1769943792292634630),(786,391851654649405465),(787,9408911456361728368806),(795,17047724244),(800,135802438254779),(802,954863184681631798),(807,139102449172496),(810,77078245480485828571938902),(816,2150192938835204822923702394519622),(818,131951059804241),(820,247727118711201797),(827,797199263834374241),(834,8191178622027722571921),(835,4132561611055247695909),(837,119861063303365),(852,9408965512752000385158),(853,1044962120432017574),(854,824242854582845526),(856,1139533859148005463),(859,689131017068421206),(861,9150620954450769649686),(863,463918596079673369),(879,213856219611140),(880,122058542596243),(882,1315084628981489668),(883,218254266122244),(885,1751958533056086060),(886,222652312633348),(887,391858251249393671),(894,122058542899342),(896,3252501),(898,123615875171915710570340373),(899,10773137257317103992836),(901,12685000866),(902,31435871780660138572193801),(908,3318049),(909,3350817),(916,3186983),(918,3252519),(921,131948576833633),(922,1769972931565568044),(924,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(931,1769972933713313868),(932,628947897750361596845895303334),(935,623994323909180582197724250245),(941,17047625824),(944,3219781),(945,3252549),(947,3318085),(949,3252551),(952,26643054691),(953,1783483732595425356),(954,27381252195),(955,26374619235),(957,102266460979345),(959,11953958580309893677126),(961,1787976885586771972),(964,463901000940683289),(965,29139474259987),(966,1135033558257049705),(967,3187055),(968,140200014921751),(971,1135039055815188585),(984,36876001039406278252265522),(989,855787295776981137),(999,468430992672546863),(1005,9003029042445480730772),(1015,508963935651946513),(1025,62126970707985),(1028,391843406902665236),(1030,47833453633555),(1032,56630687506451),(1034,33539064520742),(1035,972894630654484501),(1036,468430989786751023),(1037,495453140528414807),(1038,104466222538897),(1042,391843405828882440),(1050,1117012568181407864),(1053,468430990793498671),(1056,140202430939286),(1084,116004785676310),(1086,1144052860462170209),(1088,4612172457768168833068),(1098,468422195371114503),(1106,382836208453361669),(1125,77078245444448234050519202),(1129,727940178934492589958258294790),(1138,56631157776466),(1143,108313439240333),(1144,382838957366747161),(1145,468427693399597064),(1146,56631157776406),(1147,131401304367238),(1148,1071984270166614182),(1149,391843406298685460),(1153,34088551882774),(1154,563003285440184340),(1155,123315045764145496264917068),(1156,84122774044758),(1158,508950742921715737),(1159,16913170556),(1160,2039932),(1161,936832844864536709),(1162,140198068535438),(1164,51682885623830),(1165,16644014200),(1166,1015928),(1167,140200014823574),(1168,1116976830361927800),(1169,140200014921878),(1172,30240126828564),(1173,16712130646),(1174,32039854985043497118449708),(1175,140200014717075),(1177,74357830281905344559308966),(1181,262472608284899501991146864644),(1183,1139529467276443796),(1184,77078245453459833969107097),(1188,1148555359436914863),(1189,131949516382305),(1191,1148518522240155798),(1193,12617900199),(1195,563012082338611285),(1197,34088551882790),(1199,32039855012066195602448388),(1200,1148554259388268664),(1201,37480611545690228369489991),(1202,1067415241073754160),(1204,91812912316438),(1205,16711991398),(1206,32989040255012),(1207,16644841592),(1208,16711352344),(1209,4464607518428148318249),(1213,391851654649405462),(1215,62128917299292),(1216,122603130593372),(1217,62128917299232),(1218,137997098647612),(1220,391843405828792327),(1221,62128917282848),(1222,1148555905367113890),(1223,508960088904769544),(1224,508960088904769561),(1225,30240126844950),(1227,508933148923707417),(1228,508960090381033489),(1229,1085497268072259748),(1230,120960776315013),(1231,544979540074897433),(1236,1148553160883421371),(1237,262460819782225059435908317188),(1238,1085481871016599694),(1240,382836208453320729),(1242,468418346409599001),(1244,32989040254996),(1245,508963939007643716),(1248,1639371844329447468),(1249,792729751416569992),(1251,9371981865191194566681),(1256,391858252256043033),(1261,414379000178581529),(1262,4612122915425703338009),(1263,468418346409467921),(1271,463918594066292761),(1272,1044959372659425413),(1274,1148555359906676919),(1275,468430992404308006),(1277,631424986976148929156377723030),(1278,3099161102320341663748),(1281,563000534983155732),(1283,53332622442513),(1286,14295687315),(1288,113260906021007),(1289,72543814246061062355009672),(1291,100615582810248),(1294,84122572750871),(1298,118757524684821),(1299,563012082338537504),(1301,9408947493956987838614),(1302,25389656068923175989297158),(1306,3911142141423495266380),(1307,28412966872728175315566596),(1309,554003234286264407),(1311,4058752127208035762198),(1313,140201625510042),(1314,1085481871150817416),(1317,631419243840446821342454792354),(1328,73753072152125359902728340),(1329,9076870067985173766183),(1331,118757524684933),(1332,68725986926624),(1338,47832447107091),(1339,1126004373065261234),(1343,131948912369735),(1348,887266306565677081),(1353,56630687973398),(1354,495453140528324646),(1355,5963285945831363350983996258435077),(1360,68726725238869),(1365,8855391997672062066729),(1366,792725353370058887),(1373,508963939007627272),(1374,16643981408),(1375,1787959290313760772),(1379,596757225156310956348273868950),(1380,1010193228048634083570570797104),(1381,972861642084851847),(1384,16711942240),(1385,34088551653395),(1388,468430992672219143),(1389,3837386691973973729321),(1390,391843407506776071),(1392,2039904),(1396,16912310332),(1397,477416199211548711),(1398,33853833920188962826453008),(1399,76171477301769266433286320),(1400,32038858784290777728385046),(1402,477416199211565100),(1404,2150150837992060850795715043205142),(1411,4575269946479180365861),(1412,68725651152941),(1413,468427692258304017),(1415,51133398310982),(1416,468427692124217361),(1417,17614360175956980570034520299795529732),(1418,508960088904769553),(1421,1015920),(1424,22542136057876),(1425,508963388580823108),(1427,9150544435592261845112),(1428,139649855914000),(1431,8892375605650314944687),(1434,68725584339012),(1436,936845489248256133),(1439,1076464776828543126),(1444,68726725247067),(1447,792713258406576263),(1451,262471701406067351385574416388),(1460,4169450606599229276177),(1462,1099002564899086405),(1463,62129319985231),(1486,423386199232012313),(1489,468430991934488584),(1493,508963937195335697),(1495,563012082338471968),(1496,52232909922324),(1500,441397847553171511),(1508,88254721026087579625398276),(1513,81917643235378),(1514,16979255381),(1515,1085498917339742412),(1517,8781695141205171814550),(1522,1135039063399170237),(1523,1085480221950484616),(1524,262474118076930293647676858374),(1526,118759537975432),(1527,508967237542346793),(1530,1080963974248079414),(1532,752158319288533062),(1537,9408965504507206820023),(1539,34156250045217882449068076),(1540,262474118076966323544475885574),(1542,562979093835259945),(1546,84122639843412),(1547,3579060193706555678737),(1549,1040435979809603750),(1552,508963937866604583),(1557,4612235519711314026566),(1558,4464575966839121977352),(1560,468400752277356569),(1561,131956831363177),(1564,1116976830227726456),(1566,7600914342913118437519),(1568,563017029805056045),(1569,9150593983434970022036),(1571,30829305680793252013326340),(1573,563000534513369133),(1574,131957436235919),(1576,131956831232041),(1582,32038674249289996760563716),(1585,1130507972356915350),(1586,4612240023311276949550),(1589,563003285574426644),(1594,1134986279256858705),(1599,508967238012510256),(1603,4058752127205888040982),(1606,32040076413534074370113612),(1610,14610298741271156154444),(1611,56631157776435),(1613,68726724984891),(1615,391847256133115929),(1621,4169428084752600719385),(1622,2292179711696996144672912345350188),(1626,117108257243272),(1627,495453140528382039),(1628,463904850171043881),(1629,1035927977974374454),(1632,4169428061659769151513),(1633,57180980633668),(1634,463901001746030614),(1636,103915861745684),(1638,3800421122591875735577),(1639,468430991464718404),(1641,1012666387970130053185056866310),(1645,122058542735495),(1646,423386197419933721),(1648,4612100396326377136153),(1650,563003286044237904),(1655,468427692728123400),(1656,32040076255883895471611920),(1658,468418346275381273),(1659,50583239565331),(1660,139105000063189),(1661,1144050660901912701),(1662,4575269945379467411500),(1665,9261364524272049627332),(1666,990909028627521669),(1667,103364428988509),(1669,1842020078028251140),(1671,1148555360443678942),(1675,917611),(1676,139653412479047),(1678,3800421130838347161625),(1679,9076838540037728886919),(1680,103913848479794),(1684,468400752277233669),(1689,122105344938054601393897476),(1691,1040435979809603719),(1698,238713322386694149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20443486711455 0x2394549852b025a 0x2a542c185ef0c5e 0x22dc2d181eb1176) (w 0x8445783d3002a 0x8408788b48043 0x81420386aa8043 0x43e0478b4e8103)) (q (w 0x17a0b5c2d1014a 0x80449941eb8952 0x18bc56c41f58812 0x2240af84a709fe) (w 0x7400c82b884b3 0x16145ab40138026 0x6647286330926 0x7607e80970571))) (q (q (w 0xa8443840fd85f6 0x8444f42978cea 0xa4614888648043 0x1c72132c2650ba5) (w 0x1162150cbc90682 0x158c06b80a7016e 0xba60a388f6816f 0x7da175c0bb0025)) (q (w 0x79411942fb8526 0xb3c16185de85ff 0x13ba190c3af0562 0xe641d782cf0586) (w 0x9cc4ab4325893a 0x2ce059832484e7 0x40c02581df0955 0x23c417382a08097)))) (q (q (q (w 0x8c49442a19362 0x8e0ef8abb004a 0x36c0f2801d0461 0x71411b89fd1326) (w 0xd6c1d6896d1372 0x1a74656402582a6 0x2fb21a0c5010a12 0x9ca1c1c92f003a)) (q (w 0x243a139c8a30bce 0x40c13983ad8d7a 0x229c45083830fce 0xa821c1cc330012) (w 0x3c3f3810304e6 0x228c1c182910046 0x2444f88a71142 0x1b1c33a84d91866))) (q (q (w 0x5cc0a38c1484e7 0x11c41f9806b02e2 0x51e2d183d3111e 0x262c15f815b049d) (w 0x3254564841f020e 0x1cc296837f0e8a 0x32ac4068085051a 0xfcc01381470fca)) (q (w 0x224c23883d11646 0x2162d183d3111e 0x223404286c7112d 0x19d426c82731122) (w 0x21636380b30d92 0x2c8c1f9831f0251 0x2ce1e9847107a2 0x2104094c0d50025))))) (q (q (q (q (w 0x4400b82b8828f 0x141c02540118036 0x6e16d83ae802f 0x2c4c60388190c2d) (w 0xc2407f835f0d3a 0xb9c494878b0582 0xd7c12e404b8b3a 0x9764dc8929044a)) (q (w 0x1ab2139c0210fd1 0xb1c2de41198232 0x306c0a2839d003a 0x102410288f917b6) (w 0x11c41b442918bf2 0x194424842a18046 0x1941db42c785a6 0x8141c98333058e))) (q (q (w 0x19620382d30ca2 0x7214bc085052e 0xb1e0b681730286 0x3c1b4c41d01ee) (w 0xe0e010867509b2 0x1fc200bc0170fcd 0x244ee839d8b52 0x5d444f4017802e)) (q (w 0xe0c00b87e909ba 0x2142ba83ad052e 0xa5e081860a802f 0x5e2aa86c7002d) (w 0x1042178be50621 0x7641b2856b0ade 0x97a1c1c55d080e 0xd940fa804106ae)))) (q (q (q (w 0x442ae80ef03b2 0x7d427743578812 0x3be337855d01de 0x15741b781dd10d1) (w 0x10bc114831083eb 0xd942b5856f0082 0x8a62ae840703b2 0xd5a1d6c085002e)) (q (w 0x5c04283ad0cde 0xb4616883c2802f 0x1d8c3b583bf07bd 0x1ba1abc4710ee6) (w 0x1c373406f87aa 0x32544c143ad8e5a 0x1c9437243c394d2 0x28dc37689291372))) (q (q (w 0x9419043df8b12 0xeb41e183df0a8a 0x16a4011847102a6 0x11c42d483010732) (w 0x2194449866f0aea 0x5c00880850106 0x42426b825c804b 0x1cb416f80071206)) (q (w 0x9444641098e02 0x225c44786bd1136 0x1940424025802e 0x1a8c6208aea84bb) (w 0x13ac0b0862b0a8a 0xa3c62389890dde 0xc0607f80f91326 0x5d409b8c9f1136)))))) (q (q (q (q (q (w 0x2194173888d03f2 0x15d401287e504ba 0x5c4478893010a 0xaba00bc6c90d8e) (w 0x8041d380b9058a 0x8a404240258c02 0x21400b80ef002e 0x2cfc46540178022)) (q (w 0x17a2042c24d0746 0xd6c0df40ef87ae 0xb9417c8bd30ef6 0x7e600889231886) (w 0x1f2415e84770635 0x52449181f90c9a 0x19c400b85ab0cea 0xa9410841f98726))) (q (q (w 0x52463181a919b6 0x99457a42119282 0xd7434184128453 0x4fc15a80ca84bb) (w 0x26ac4ad8993048e 0x227c28381f88197 0x32a09fc01701ba 0x97417388a5181a)) (q (w 0x141c67b813f10ce 0x228c0a986bd121e 0x5c2d580dd113e 0x255c23389908197) (w 0xa5c48285d9091e 0x1f9c08186bd121e 0x374451889f0196 0x229a065c555002e)))) (q (q (q (w 0x5c065813f86c6 0x17c422189728197 0x2ec42ec862f0b1a 0x182a0fcc60b120a) (w 0x2a8212ec50709d2 0xff214bcb3516da 0x102152c36505ee 0x39c2a142f78712)) (q (w 0x32c4338535093a 0x51a073c01701ba 0x5540fc4321825a 0x184c308854b190e) (w 0x330415a82bb1102 0x1af44878507144e 0x32c45081230fce 0x39c06e889f1146))) (q (q (w 0x8820fcc0170b56 0xa5c28181c503da 0x255c221858d1762 0x243c0448991045a) (w 0x1f9c1b2855d0d7a 0x39c0fc85750246 0x228c2d580cb113e 0x4fc2aa801701ba)) (q (w 0x8644c940cb802e 0x125c4dc896d046e 0x2fbc30e85ef0d3a 0x6fa06ec4710b56) (w 0xbe4042877b0e16 0x226a042c9230c9a 0x10e2073c0cb0d7a 0x28dc185412394ce))))) (q (q (q (q (w 0x1a7403680790a56 0x2da411181a90636 0x1f1c5558c3d08ee 0x5c44788970b56) (w 0x7941728153111a 0x248c32680b1123e 0x32c1d286710292 0x310c69087ba80db)) (q (w 0x248c17282f900da 0x19d41d2814901ce 0x1b606588650022 0x30841b0852d19c9) (w 0x27436f407988e2 0xefc3af86eb0ab6 0x265c11082b50392 0x11c4182808900f2))) (q (q (w 0x103a03cc3d507a6 0x17641ed809d8c32 0x33d447983d300f2 0x1e623880891322) (w 0x1b43f286bd1136 0x223c44b85ab1126 0x1b6065888d002e 0x152c632852d0f61)) (q (w 0x17642ae80dd00d2 0xb9c56e85ab0c3a 0x11c412588930086 0x27f400240699122) (w 0x25b206ec2e715ba 0x29d4114813f842e 0x19bc03480dd068a 0x8c25d824b1122)))) (q (q (q (w 0x54c07385ab08e2 0x225c446888f00da 0x1a600b80cb1126 0x1eec38580b904c1) (w 0x3034123833f0ef6 0x1f1c0f281e71136 0xe044c988910b2a 0x327c09b8ccd182e)) (q (w 0x1b417380690fca 0x223400b88930022 0x2f4034c0cb111e 0x14ec0bd818c80db) (w 0x7e624e8952831b 0xac40fc80df15dd 0x49425881c5043e 0xe4c29a833503ca))) (q (q (w 0x4433a867105e6 0x1a407386950b56 0x4960658017112e 0xf7431685450829) (w 0x29d4193807d07b2 0x17146168d1d19ba 0x16ac09b827903de 0x319424a87b080fb)) (q (w 0x23cc0f383030842 0xc1430e8d290216 0x224189899719ea 0x4dc13c84711012) (w 0x1f42d5806903f3 0x1f94073812510ca 0x225c446888f00da 0x1f600b80cb1126))))))) (q (q (q (q (q (q (w 0xca419382ed048d 0x1a0c2ec87b0843f 0x8a412384951936 0xb417784330216) (w 0x9e423888f307ea 0x16ac10f81ed03de 0xaec10f821b104a 0x219409b807d056a)) (q (w 0x1b43f280e7024a 0x225c449888f00d2 0x1b24065888d002e 0x1a605e87e0802f) (w 0xfac04381ad0aa1 0x1f61d2887480db 0x362065c2e71819 0xb3405a81770536))) (q (q (w 0x1a140d280ad0902 0x5240a3839f0352 0x2244798018815b 0x39e363801681b3) (w 0x23e04780950699 0x43a085c7670efd 0x19fc095410f814e 0x26e41128340824b)) (q (w 0x7b600883248257 0x2b4c4ad850f0541 0x18542f78d0e843f 0x4cc29082be8443) (w 0x8a40cc84530e86 0x176c2f7861b0516 0x11c417382210d6a 0x1542099c21f0702)))) (q (q (q (w 0xeac1ed419988aa 0x135c1234221847e 0x8fe09082b8845b 0x35a142c1d50509) (w 0xdca14bcbe705d6 0x2c1c186429b82f2 0x281c3e942bb8616 0x11ec23f8012857f)) (q (w 0xbae16289c2859b 0xbb646d8507112d 0x26e4112835f1259 0xc0e1af84a085df) (w 0xefa15fc1ab057d 0x25419e4325805e 0x2560088d050146 0x1f4a15fc2bf0fa5))) (q (q (w 0x145c00943419332 0xd7c39c43618a46 0x15cc2b3437386ba 0x441c580cd0176) (w 0x97e008825e8747 0x37a1d6c0111319 0x4438540df8022 0xed600883b487b3)) (q (w 0x1eea1eec0110821 0x4452543e98022 0xe6e008839a87d7 0x13ea1f7c01109dd) (w 0x4456343fd8022 0x10460088684881f 0xe321a9c01106a5 0x441c5438d8022))))) (q (q (q (q (w 0x95600882548717 0xcf2033c01100cd 0x441b5433d8022 0x64e008819286d7) (w 0x162a0dec0110379 0x4408244138022 0xa460088290820b 0x13d20e9c01103a5)) (q (w 0x4412844158022 0x1076008852684a3 0x212041c0110105 0x440c640858022) (w 0x4600880ac831b 0x72056c5e50425 0x118c66742138222 0x5b4086801c883f))) (q (q (w 0x17bc24b410d82e2 0xec459783d88857 0x421d8c55d0b62 0x2bc45694011874a) (w 0xcc4009412f825e 0x9343018414885b 0x19cc10287490b22 0x107220ac55d080e)) (q (w 0x6c41964433814e 0x10e64ed8898865b 0x3e40db84351129 0x178c64a88fb0802) (w 0x110e09b84710a8a 0x6dc2ae8047076d 0x110c47d84010b36 0x236446685450bc6)))) (q (q (q (w 0x22da023c8a9026e 0x79402384458d92 0x4dc17388c3064e 0x1112023c8a910e6) (w 0x11e02384558a12 0x105c0db85e30801 0x233420bc1371372 0x116645487f310e6)) (q (w 0x4dc46689191919 0x127c22c88a910e6 0x238402384550fe6 0x2be2023c7f31236) (w 0x11561af813705ce 0x21cc3f988a9119a 0x11e48d804708b3 0x34dc41a868b0661))) (q (q (w 0xdb4506834d089a 0x150426f855d133a 0x1114470839309fa 0x16c2cc446391c2) (w 0x3543288a130d5e 0x83469b838b0352 0x341407880b50062 0x16e1c9866f11b2)) (q (w 0x11e4618463008d 0x21ca1c5c4d1039d 0x139423188a9173a 0x230c3f9804709c6) (w 0x11c3108444808f 0x2384461891b0d2a 0x118e31c84be808f 0x17fc0ca84311069)))))) (q (q (q (q (q (w 0x118c4a486b507b2 0xdb41cc866f096e 0x18e432581248863 0x10c42b985ff0d6a) (w 0x14ac439866f01ee 0x11c42a58a030732 0x238446c88b709be 0x1b2402388c31236)) (q (w 0x338444c412591c2 0x1fcc023891b024a 0x49422c891a824b 0x941ec801a824b) (w 0x113459344598726 0x17fc35a834901da 0x3dc50684310ae6 0xe4c33784df1406))) (q (q (w 0x230c364852b11c2 0x26a41f4446791c2 0x19bc02d85730bfe 0x236445b83410726) (w 0xd6c29587f311c2 0x238446184670d92 0x11144bf88d880b7 0x49421c805b11c2)) (q (w 0x11c48d87f31152 0x14b42848442808f 0x26e40ad83f280b7 0x167c45483d31316) (w 0x233402d845508e2 0x21cc55e859f1152 0x1fcc46c891b008e 0x21cc454813709f2)))) (q (q (q (w 0x2ce202dc0470fe6 0x2ec1b580d102fe 0x98c09380a30806 0xdb43388393080a) (w 0xf4c2ba851101a3 0x22a429588d90b3e 0x5fe198894e824b 0xd3420e8aad084a)) (q (w 0xe8c2b98263014e 0x344096853d12c2 0x2384506836d09f2 0x22dc15f84df0aea) (w 0x1fcc26f81250fe6 0x238402386c911c2 0x31ac222404780b6 0x246c02388990206))) (q (q (w 0x11e47087f31152 0x238202dc6db116d 0x11e02380a78d8e 0xab2068c3d9075d) (w 0x17f40dc41258ca2 0x81411941b987b2 0x5cc0908920857f 0x3314439433182e2)) (q (w 0x6141ac825e8683 0x194413f86050316 0xa8c0f488350c86 0x11414e80a90156) (w 0x24841b681db078e 0x1a54023811d02d2 0x740a186e0808b 0x198c02240a9808e))))) (q (q (q (q (w 0x97a022c52b0152 0xd44156856f03aa 0x6940d484ad0966 0x16d42ae892102d2) (w 0x8041304143880e 0xb3c12f41858586 0x5e40c280d10317 0xab20c2c399032e)) (q (w 0x65e33789490c92 0x11c29581430661 0x198c470866f0732 0xe6429580450152) (w 0x5ca022c91b11c2 0x13640548171045e 0xe64023852b0a82 0x230a022c8e1008a))) (q (q (w 0x20d2054c8a911ea 0x63c1ec80ab1486 0xe60c289210072 0xf6448a812501e9) (w 0x7424d81fb02ee 0x19bc1b6803902d2 0x25fc27e8047023a 0xe647088d90152)) (q (w 0x11401c89571131 0x23ba01cc8d91236 0x7ec25e818f06ea 0xe2022c1770936) (w 0x21e425e4039814e 0x261435a40a98782 0x33ea0a1c66f024b 0x8441a041738a82)))) (q (q (q (w 0x30f20c2c0471186 0x29dc12f418f8162 0x124329894907b2 0x50a024c399097a) (w 0x12427e85730bfe 0x5a449083c704a6 0x6142ae811d0cc6 0x12ba0a1c0470732)) (q (w 0x1a540a184d90c42 0x5cc0238399030a 0x9d40ca41438a82 0x65c1ec80d104be) (w 0x10c40b381a9073e 0x4920eac11d0732 0x75427e85730bfe 0x6a2092c66f0732))) (q (q (w 0x1560b28c3900aa 0x52443987051405 0xeec200805502da 0x1364310848d094a) (w 0x6140a181251132 0x2334295852d0a5e 0x11c2a088a90d2a 0x246c01c81730732)) (q (w 0x66c055892080ab 0x5cc0a1816912c2 0x4940c240ab808e 0x50e0b98399008e) (w 0x258445486630151 0x226408e80ab0286 0x1544bf84fd0a0e 0xe40b988d9008e)))))))) (q (q (q (q (q (q (q (w 0x169c4fb40399236 0xe6053803880ab 0x32d2054c01d02d1 0x4340bb84d9003a) (w 0xe64023852b034a 0x112055c54102e6 0x126c0bb80f50c7e 0x4740b4801d0132)) (q (w 0x11c27e85071132 0x3d4055897e81eb 0xe4096891b11b2 0x24c1da40ab814e) (w 0x131c58a410d811a 0xd340be868a8287 0x25b40e289f10ade 0x198c1718c4d0692))) (q (q (w 0xaf44b2803a82cb 0x126c08687d3090e 0x7544b083c1097a 0x1ac5d188c30aba) (w 0x2264331811d02d2 0x150409684fd0a0e 0x236402385ad08e2 0x3540b2403b9152)) (q (w 0x6940d487d3016a 0x4b44bf852b0286 0x492086c8a911b2 0x43408e81691302) (w 0xe6402388d9025a 0x2894501410d8076 0x238401d810d09b2 0x2ac01c812d008e)))) (q (q (q (w 0xa0201dc91b0a82 0x5a425e8057006e 0x13f42838899023a 0x248c329863f0726) (w 0x23644c0894080af 0xdc27884bc8157 0x8341a6812102d2 0x247c49780b10156)) (q (w 0x18fc32683930ce2 0xde02b89230ca6 0xe4c01b84d90245 0xec4398173125e) (w 0x4b42a080471236 0x33f201bc0a70072 0xe6c1d7403984ca 0x15e170803b814a))) (q (q (w 0xd6c27e819101e9 0x1bf2055c047006e 0x26041cf86b505d2 0x97c0bc86410156) (w 0x6c16182cf075a 0x23841ad8399075e 0x23640238037123a 0x21c15e84968157)) (q (w 0xbc464a40f58b5a 0x92429784a50776 0x147411c410d891a 0x200c33182870772) (w 0x23342848621125a 0x15743e988d90d2a 0x9d447780488243 0x17fc07a4049832a))))) (q (q (q (q (w 0x474331804906c2 0x1574090810d1132 0xd7c1ae88cd0fa6 0x14bc29688d908e2) (w 0x614337835b075e 0x11c01b891d0732 0x238429580ab1152 0x33461c80668093)) (q (w 0xfa41b5839f00ba 0x12202ec399075e 0x1f4c05588d90286 0x238429588a900ba) (w 0x126023803706b6 0x6a4508864d0161 0x19c40a483331246 0xe6402e804910e6))) (q (q (w 0xdc470835b0a56 0x1a7430e4047808e 0x11c401b891d12fe 0x11c46c80ab0b5a) (w 0xd6c1cc83af0562 0x2384363803711c2 0xce407e81ea806f 0x11e3398409040a)) (q (w 0x2a2024c111047d 0x17608e8149141a 0x2af2033c3cb0101 0x543fb4037806e) (w 0x2ae00a87f08103 0xaba058c911006d 0xb1417580b705b2 0x2d41c686fd04be)))) (q (q (q (w 0x1d401b40b782d6 0xf1c019874e819b 0x282019c12703b6 0x28650682b90406) (w 0xb6c04a808f03f9 0x25604a80a081eb 0x3d650680f50141 0x1f5c16d81d70465)) (q (w 0x7944ef86c3007e 0x127c1e9859f064e 0xb2c1738471026e 0xca07ec0cd006e) (w 0x6ac2a884fd03ae 0x21dc07a80a10fae 0xdc05886950d86 0xdc568847101fa))) (q (q (w 0x28636188dc8067 0xce01980fd806e 0x3340d982cb006d 0x3f401b8ae10066) (w 0x3f636180808067 0x5401b803312e1 0x5601b86d9006e 0x742019c6d9006d)) (q (w 0x54c26d80371256 0x1034448410d802a 0x22ea088c077115e 0xdc361889d081a) (w 0xdc07e810d002a 0x4440d98ad0821b 0x43400a8037019a 0x2aa066c03701fa)))))) (q (q (q (q (q (w 0x225c453803713b6 0x2c434a88b505da 0x1b5c01980cd002a 0x342c01a4015806e) (w 0xd614985828067 0x157a01bc11d058d 0x2afc21a832700a6 0x1ccc39c87630dce)) (q (w 0x181c40c8c7e8157 0xfca058c0150b46 0x4361eb80cd80e6 0x54471826f1159) (w 0x44600a867519f6 0x258a090c6531a6d 0x260c4c58cef0206 0x264404485af1642))) (q (q (w 0x139c0664103802a 0x3e419384d70542 0xb9c10f8175026e 0x16a435e88751156) (w 0x106a066c01508e2 0x262c0da819900ce 0x19e00a84710b52 0x22ac0338459065d)) (q (w 0x127c06686bd118a 0x16a43998111002e 0x18e46814067802a 0x19bc66181330772) (w 0x5c45088670b1a 0x14ac53485a90e66 0x262c28084fd1306 0x16a422140cd802a)))) (q (q (q (w 0x262c280898314d2 0x131c5854123802a 0x81c05b41258a42 0x2de0fd80f1011e) (w 0x4943e1802507b2 0x334091886b06da 0x16a439984df002e 0x14ac088867500ce)) (q (w 0x544c584fd1306 0x2942eb8284819b 0x4cc33f83ad0d3e 0x19bc2d4852b0a8a) (w 0x6ac3e482db1142 0x284a091c01507b2 0xd5c04780b50876 0x142428081fb01e2))) (q (q (w 0xf64091897f09fa 0x1f24011802505b6 0x5c24f88a110ce 0x6ac00a85a90e66) (w 0x4dc625822c816b 0x11c42d482e7043e 0x2da091c015071e 0x3ac04740b786da)) (q (w 0x1ad41d682d1014a 0x2dc2b985ff01aa 0xe64337802507b2 0x1514091886b0f86) (w 0x16a439980170a56 0x33405a81ab002a 0x105a047c11100ce 0x25fc280850908aa))))) (q (q (q (q (w 0x3c408780e281d7 0xb6c01283d9016e 0x13f4075886b0f86 0x5c05a808f12fe) (w 0x44403385a90e66 0x23e06681ab002a 0x4c1dc856102fd 0xdb421d8cc304c6)) (q (w 0x2d6450858d040a 0x12e204ac0950f99 0x53c31f8653022a 0x25405bc37105a6) (w 0x137c00b80b5024a 0x16a439986750222 0x13f44c18a69011e 0x19c00a898b0a02))) (q (q (w 0x19407a87cc80cf 0x23c00a8111002e 0x327a033c0670356 0xb9c0ba81370602) (w 0x2dc27e845a811f 0x19d426f801708b2 0x25643880150222 0x2540d584590fa1)) (q (w 0x165446d808f10e2 0x19c46088c9114e 0x2312033c0150222 0x4fc564409583fe) (w 0x6dc19382790452 0x92c09b8c9f104a 0x21d418988f305ce 0x16bc55d84711156)))) (q (q (q (w 0x27d205ac0150112 0x15cc07b85ff01da 0x14b4263855302be 0x263c39980170a56) (w 0x2242d78abb0772 0x35421640cd802a 0x12dc08a814f1a6e 0xdb4066897f09fa)) (q (w 0x1af445580b5074a 0x5c081832f012a 0x1ccc33a811109be 0x2242d78abb0772) (w 0x2aa05ac01500ce 0x16bc3998441025e 0xe3a055c2e7002a 0x2aa066c225102e))) (q (q (w 0xc142d7824b0046 0x219a055c471002a 0x16bc39980ab00f2 0x48408a40eb802a) (w 0x3b2081c4b7096a 0x17fc22689f5022a 0x198c08185730a7a 0x1e445083a50aba)) (q (w 0x2d406680eb063a 0x5c24f8abb0772 0x22433a811109be 0x5403385af0e66) (w 0xaa407c893a80f3 0x35145908a6900e2 0xe3c211822080e3 0x4dc23c827907b6))))))) (q (q (q (q (q (q (w 0x22400a85af11e6 0xf540e48cd2816b 0x14041f98b570802 0x23cc2a285490a12) (w 0x1c404480150b5e 0x3b4601857281d7 0x131c0af80f7096e 0x151c67a83f30772)) (q (w 0x34da087c0890a56 0x12dc08181150c7e 0x2ce404f80d68207 0x35405d814f06d6) (w 0x4a06bc3990a7a 0x35c1b082630866 0x3ac087854b08c2 0x6ac3e880b510e2))) (q (q (w 0x165446d836d00e2 0x1ccc03c88c1114e 0x137c00b80670b5e 0x19e00a86750222) (w 0xf4c1e8841b0331 0x544c584710b46 0x44400b849f01c2 0x5403385a30e66)) (q (w 0xb9c0ad82ba80f3 0x21d4312883b07e6 0x168c070806107a6 0x1e419780f5002a) (w 0x1ccc088801708e2 0x1e600a80670b46 0x1e4453806111b5 0x1e600a8111002e)))) (q (q (q (w 0x99c318869d08a5 0x16342f88b6f0992 0x29a44c1898b0a02 0x168c238810d0e66) (w 0x91c23740b5802a 0xb9c1c78c4b0e72 0x4ac183845281d7 0x1424280804b0486)) (q (w 0xb9c058802301d6 0x6ac3e480f510ce 0x229c238810d016a 0x12e00a85a30e66) (w 0x2cc1e181590311 0x32ac1f9852d051a 0xf4c00a85a308e2 0x1f3c297843e8163))) (q (q (w 0x9dc0f18279147e 0x3d44388137193e 0x204458580b10fa2 0x5c03c804b07a6) (w 0x19c2d187330222 0xf4c22e404b802a 0x5400b80e100c2 0xc0a0802880f3)) (q (w 0x1424299897e8007 0x1da400183bf07f2 0x1cd439f87090f0e 0xf3c1dc80cd0156) (w 0xc140778abb00a2 0x127c45384711322 0x542d187330112 0x11a42a380d88007))))) (q (q (q (q (w 0xc1e98071133e 0x168c399804b00f2 0x44426f801700ce 0x13ca001c0150cea) (w 0x5d409b85190c46 0x194434404b85ce 0x22bc44f804b00a3 0x11ac2498a3480cf)) (q (w 0xfcc4e884cf08ca 0x56c4c9828f09ce 0x5d409b8c9f01f2 0x144038c0150b52) (w 0x227c45888b500ce 0x14600188af0222 0x5bc0e783990251 0x2c840b080f7025a))) (q (q (w 0x19e33187cb0112 0xc4c2c280f90b65 0x267a03cc2e71012 0x234a055c3cd08ca) (w 0x9ac1ea85d9064a 0x1d84044890d136a 0x1c4c3c787290e2a 0xd8434581028163)) (q (w 0xdb4058846101ae 0x22bc45a849f0362 0x1e443483930f96 0x19bc19b80670b52) (w 0x137c1f388b9115e 0x14405580170cea 0xc45a8111113e 0x30ac2004051802a)))) (q (q (q (w 0x6dc0c48b6f0926 0x4dc47d81e313a2 0xf4c00a85a90a32 0x5407a801680cf) (w 0x22e4458806710d2 0xf4c5d587cb07ce 0x5445a85a9113e 0x2dbc249825680cf)) (q (w 0x78c4e888f50312 0xf4c00a85a9026e 0x18cc3c88a9280f3 0x183c35040b185ca) (w 0x56c51f818907e6 0xd6c058830b02aa 0x1f2c33a82db15de 0x21a42d483d31756))) (q (q (w 0x227c1f388b900f2 0x19c00a88b51162 0x19e001811100a2 0xa4549849312bd) (w 0x35c131827c8163 0x198c1c981c10ab2 0x14ac058812d06da 0xee4230846b0032)) (q (w 0xb8c09e80ab133e 0x1f2c03c886900ce 0x1442ba83d31756 0x227c1f385a91172) (w 0x127c00188b51162 0x19d408884df002e 0x8c0844003802a 0x19d426f80b70fc2)))))) (q (q (q (q (q (w 0x1fb45348c950fd6 0x11c42a8898309fa 0x1f9c2c7839d0fe2 0x540888017093e) (w 0x1872028c0030fd2 0xe3c62585d9056e 0x1bc1ef8545192a 0x8c0848717035a)) (q (w 0x1f82033c47105ce 0x1fc43f6806700ca 0x5c24f858f0fd2 0x541ce81110fce) (w 0x14600180510fd6 0x28b41728d370fc1 0x1a5c15c83a10f62 0x9ac4ce83430d3a))) (q (q (w 0x1dc41ea84c10f46 0x14b4330874709fa 0x260c0da85510786 0x1fac23887ed14d2) (w 0x127c00a858f0cc6 0x34c048896c80cb 0x10c09c80e5099a 0xb9c011824b01ba)) (q (w 0x10e00a8471060a 0x1d1a048c5010a15 0x1e3c38a826b0bb2 0xf343bf40b18e26) (w 0x1c543b080b107ee 0xe640d680648163 0x2c43f5866f066e 0x1f9c238858f0122)))) (q (q (q (w 0x14400a849f0fda 0x1fa43f8867509be 0xc1ce8111002e 0x9c4af4051802a) (w 0x22c0fb402787e6 0x160c027821b00cb 0x6242f98b09018e 0xe3c30a861d0c52)) (q (w 0x14242ec8baf1856 0xf4c59183f3004e 0x163c048805107a2 0x1fb43f487e708e2) (w 0x127c001839d0fe2 0xe00a8111002e 0x226a028c41510ed 0x161c001408b8da6))) (q (q (w 0x1cb454b86e68167 0xea403088e2816b 0x540598003016f 0xbe4161818a819b) (w 0x35e1c88335075e 0xe4406b8cc90669 0x231c43b8673040a 0x1fbc4cb40d782ea)) (q (w 0x16a439c81af0362 0x120a06cc717002a 0x1e0406c83fb07fe 0xbf40af8131016a) (w 0x22459083031012 0x16a4004854101ae 0x1e205ac015044a 0x1e600a83d30b96))))) (q (q (q (q (w 0xea443b80f50fad 0x542d483d31756 0x35e2a080b500f2 0x15bc678855905e9) (w 0xea401f83b90cc6 0x4f4590830305c6 0xf4c2e58bab01ae 0x33411280b50aea)) (q (w 0x2400185410cea 0x2d600a85a90166 0x257c3b9878307e1 0x16a4004819d01af) (w 0x1c402540d9802a 0x12e46388d500a2 0x1a0c23585d90139 0x16a400480d901ae))) (q (q (w 0x14600a80ab0112 0x117c1b5860301a1 0x3a405d85370796 0x64c26a83b90d16) (w 0x138434082cd077a 0x198c10a87d700a2 0x3fc07b86750aba 0x2401f88d501f2)) (q (w 0xea428f88c70b52 0x2d4066804b002a 0x12e00185410166 0x1e443b80f50751) (w 0xf4c5d587d70a82 0x1602028c0150b52 0x147c02880890066 0x33402583d30752)))) (q (q (q (w 0xc05a80f701fe 0x542d480b30012 0x146141830a8097 0x12c038c6c90005) (w 0xce0ab80328097 0x1b2446e407981fe 0x68a001c04b0006 0x11e40db838f0f3e)) (q (w 0x1fda025c8090626 0x22aa001c00300e2 0x87445640718da2 0x2ce0738636813b) (w 0x2c6a05ac6bd1159 0x34600180cd8c1a 0x35e57a8be90645 0xafa06cc5cf0005))) (q (q (w 0x23c2068877007e 0xb743ad88d5118e 0xa047c8c70812 0xc04780dd8d8e) (w 0x231a047c0d901a2 0x83420740e18d8e 0x27c42f2846d0572 0x28342ae85b11336)) (q (w 0x227401f804b10ee 0x16bc004860d11aa 0x36407080dd002a 0x12e00180d1011e) (w 0x2d22047c2ff0645 0x11a42a482ef0bba 0x1fc3cf841f07ea 0x2c4c39f866903be))))))))) (q (q (q (q (q (q (q (q (w 0x9a417382250b46 0x34600a89b91252 0x21d206ec6b11171 0x1c9438340e584e2) (w 0x1fc38686ed0c62 0x23ec0ae8163026a 0x3a600a88110b46 0x168c64f883b01a1)) (q (w 0x541e985cb1022 0xc2c2a28c9681a3 0x325c18640eb9406 0xfc41f9802f0a8e) (w 0xf4c00a85a300fe 0x1d9c039855e81df 0x1ce38e87250dbe 0x160c549804f05f5))) (q (q (w 0xc3431886331036 0xf4c2e585a3039a 0x1cc1af804f802a 0x89406880eb01de) (w 0x168c004860d019a 0x3a400a83d31022 0xa4134839481a3 0x204409b89291372)) (q (w 0x5411283d30b96 0x206c17d85828053 0xc3c186835f0c62 0x403f83f1005e) (w 0x8941e985cb0b46 0x9b40284001802a 0x4039804f06be 0x241e982250052)))) (q (q (q (w 0x600a88110b46 0x34406e86c5016d 0x10fa000c0150002 0x18bc2498447006a) (w 0x168c47a8a93147e 0xa600a881107a6 0x183400080ff0066 0x542d1800907a6)) (q (w 0x6025800301b2 0xbe0e3824f1861 0xc5438d82b30659 0x1a1c3cf8c31044a) (w 0x183406681811382 0xbc20c80150012 0x645908547146a 0x267c21e813d0832))) (q (q (w 0x541e985cb0b46 0xf4c004802900f2 0x12c2d1800101b2 0x6001860d002a) (w 0x664dc82691251 0x1fda014c6db0fd1 0x111c472402f8d8e 0x18a431582451036)) (q (w 0x4e462584850396 0xb9c2e2801912da 0x661af80150b46 0x6000802f0005) (w 0xb9c00c81890909 0x60404d400387a6 0x5400483150efe 0x6639f876907a6))))) (q (q (q (q (w 0x14241f6806d07e5 0x1cf438c801908d2 0xce1e980150b5e 0xa2411b81f113ed) (w 0x8941c782c10a12 0xf4c00a85af0012 0x1e7421e810a806b 0x106c58781a30756)) (q (w 0x16bc004838f07b6 0x28ea025c3d3002a 0x106c3d686a30bea 0x12c00c873f07ee) (w 0x661e980150b5e 0x22a025c2ab1145 0xf9c2c9823500c2 0x146073889c809f))) (q (q (w 0x1b61138509120d 0x13f40e285d70af5 0x1ce1c782c107b6 0x1e6606862d06a9) (w 0x203fc5eb0041 0x542aa8663037a 0x17a045c0010042 0x11c01f8145003a)) (q (w 0x102400082050522 0x5b41098170808f 0x134c15385970002 0x402e886680bf) (w 0x17602e80008137 0x54c18482370615 0x3c00040b78002 0x8c40968504819b)))) (q (q (q (w 0x404c82db02d2 0xebc30386768133 0x34c09d839901ae 0xaac04582e70b52) (w 0x3461ad88e3002a 0x1cac16b87770741 0x2dc1a2800709ae 0x1f540378a3713fa)) (q (w 0xc2c0e282430132 0x8c23882e70612 0x1e045800102a6 0x4e409d82a11029) (w 0x1c13280d301a2 0x1b1c3cb88db08e2 0x415588e3023a 0x33403082e7093e))) (q (q (w 0x1e00a85750116 0x11c403381090785 0x22c00081530b52 0x1cb42144067802a) (w 0x4ec05b406f8e02 0x54c19d40d185ce 0xc2c184802b0002 0x14241c740d985ce)) (q (w 0xa3c06c8c95070a 0x1d5406889031326 0xc2c574802b00de 0xb9c00081530612) (w 0x16a4011402b8116 0x19e00a808b00ce 0x1be239807b07e9 0x1b1c1c0803f011d)))))) (q (q (q (q (q (w 0x1ee20482dd075e 0x7414381770185 0xdc0b480d70036 0x34c096813b0732) (w 0x47446e835b05ce 0xb9c03d80670002 0xac1ae835f06b6 0x127c066801500c2)) (q (w 0x252a003c0070aea 0x22c00388d50d8e 0x1b1c43b4007802a 0xc6a01bc0470057) (w 0x21c45fa81791a0e 0x74c12f83ad0cde 0xb0c16786dd0cca 0xe1c1d7801b0562))) (q (q (w 0x22c2a080150cea 0x127c08e80370002 0x540308001000e 0x67c02280a88037) (w 0x3040cb863b06c2 0x408e82ad004a 0x8041cb82af0cde 0xf6436e86010586)) (q (w 0x150433a80370036 0x184003849f0116 0x20c456401b802a 0x4003801b10ce) (w 0x22741b488ac800f 0x19d426c800101ce 0x6e0458541002a 0x20ec14c4007800e)))) (q (q (q (w 0x7cc14a88190c0e 0x1b1c460402585ce 0x231445e88c700ce 0x19941f64037800e) (w 0xb7c36382db03be 0xd6c1b980d3075e 0x15dc516404585ce 0x1714000815301a2)) (q (w 0x112023c0150b46 0x1bc3eb40458732 0xfc10781df0132 0xdcc069804505be) (w 0x172c0128003008e 0x40a985a307a6 0x127c030803705ce 0xcfc62e4003802a))) (q (q (w 0xb3c58d825f0046 0x34c1d781390586 0x171402382e706b6 0x238c1e98399004a) (w 0x2c6c63a8264804b 0x11c1ad83af05b6 0x12c4718399004a 0x1c01b80030f1a)) (q (w 0xe00a8061093e 0x4001805f0041 0x192001c001001e 0x31c083858315b2) (w 0x187458486290312 0x14245348c2b07b6 0x26ec01383f30842 0x21c4048847107a2))))) (q (q (q (q (w 0x21b400081530d8e 0x3e003886b07a6 0x21dc00786c90041 0xc24f80071976) (w 0x3e02e8001002a 0x18bc2f78bf90c4d 0x23d45498a3f0a56 0x7450e402587a6)) (q (w 0x1f449780250092 0x25407288e30b42 0xc003800f0f1a 0x1e000801500c2) (w 0xe00380030135 0x4740b484990d59 0x3e36888a6800f 0x22aa001c0030035))) (q (q (w 0x13144c7400f801e 0x24a43ba82191772 0x240c1a289fd06fe 0x8a401c8cb912b6) (w 0x2b74025800102a6 0x11c4125802305ce 0x10aa00dc0150006 0x2542ae8c7f0cde)) (q (w 0x11c4c982170432 0x11c400d80d112da 0x22ac24f80031636 0x5407288e3002a) (w 0x6c03080b48037 0xf74345401b802a 0xd6c51680db078e 0x1f54565855701e2)))) (q (q (q (w 0x6ec28f83b91006 0x134c24f8153023a 0xc1738add0002 0x401086db11b6) (w 0x6c00a8593009e 0xc8200dc01501ca 0xb9c1ad80d30946 0x240c28780b6803b)) (q (w 0x24240a3402385ce 0x91c03983c70782 0x8543e4801d0046 0x32c24f86750cc6) (w 0x22b4000811d1146 0x92c00a8003013a 0x22b404e839908e2 0x2bb200ec0150006))) (q (q (w 0x140ef8d2900de 0xdcc069813905be 0xc06582e706ba 0xe3c2848220800b) (w 0x36413c82470a5e 0x32c00280d10046 0x6d403640058006 0x88c04381ad14d2)) (q (w 0xdfc36f828b0e26 0x32453a895b0392 0x40a9800503ce 0x7400182e715ba) (w 0x40a98043093e 0x1624f801d0006 0x1446a86c70e65 0xca002c01b0116))))))) (q (q (q (q (q (q (w 0xa4c01a8633181a 0xac438401d80aa 0x1d1a012c0050047 0x6b438a80b107a2) (w 0x54c4bf89830a12 0x24423880030002 0x24c0fe84f6804f 0x51c05d859706d6)) (q (w 0x41b682410026 0x2ec1b583ae8057 0x408e84a30026 0x59c19e403386da) (w 0x69c0d481870306 0xac01983d90172 0x21dc1c380270a56 0x19d433182150f86))) (q (q (w 0x21b400d849f0006 0x54010802510ce 0x21da00dc001000a 0x1400d80258d92) (w 0x6e07388ac800b 0x2272015c015000a 0x14073802b0012 0x1fc0004005802a)) (q (w 0x654067803a8057 0x8543e48377000e 0xc32f80050cea 0x1494000811d002a) (w 0x1e007888d1156 0x5400186750429 0x22ac32e8071114e 0x7c08c85ba801f)))) (q (q (q (w 0x3c32784d90002 0x1c445380150cea 0x22ac003849f000a 0x1c2a0802a800f) (w 0x24bc35b8a16800f 0x1c34a86750dba 0x1400a811d0c1a 0x1cc604400f8002)) (q (w 0xee42be829300a6 0x2c4458a8c7f0446 0x3c3e482bd010e 0xc74001811d00f2) (w 0x8400388a3000a 0x1b72007c09d0002 0x274306800f01ce 0x1c34a80150cea))) (q (q (w 0xa6c12f40078b0e 0x2ec23e89ad0736 0xd2c2518012801f 0xe6c0d082b8803f) (w 0x5ec28980a50146 0x9fc3ed402b941a 0xd8429f868b0822 0xae2015c02b0cc6)) (q (w 0x2ec5228913011a 0x2834015847d001e 0x3e000811d0292 0x21c1d88d1907e5) (w 0x1400087d708e6 0xae36380070006 0xee453f81051181 0x524588808707e6))))) (q (q (q (q (w 0xac3e88665070e 0x40018005063a 0xe6a015c0010042 0xce1d78057015a) (w 0x6447286331819 0x6e200cc003000e 0xa1c00c88c70b62 0x2ca4019835b07b2)) (q (w 0x1c0048005007e 0x32da00cc0c5002a 0x54c47a88e5003a 0x7600380030002) (w 0x95200cc6c70031 0x207416a812d10f2 0xe4c00381bf0a36 0x1aa41f54033800a))) (q (q (w 0xcac104814b0c9a 0xdd41ec83670892 0x19c41c9855d0066 0x7400c88dd1182) (w 0x6668b8001000a 0x3e00780110001 0x2374008c1490109 0xac00c852b001e)) (q (w 0x401080051636 0x8543ea400f8cc6 0x1c03080030cea 0x6a200cc663002a) (w 0x14ac338864d031e 0x52401387d71246 0x19d400c82150722 0x1ccc3318009000a)))) (q (q (q (w 0x5400180070c1a 0x13450b40198002 0x1433a86dd125e 0x47400a800700c2) (w 0x19d436e401d8002 0x9c2958011002a 0x1ccc00c80c5003a 0x24002800f0c1a)) (q (w 0x54003802100c2 0x944002400f8002 0x144000800f002a 0x16bc00a80070012) (w 0x2f4000c003002a 0x16000827a8007 0x41be8001022d 0x33e400584b6800f))) (q (q (w 0x149405f823d127e 0x149405f84630002 0x237c36984df0002 0x238a003c0070006) (w 0x41be80070d86 0x424e801e800f 0x25ec53183288017 0x40f089f0801f)) (q (w 0x1984314831e8023 0xf4c08f8b2315b6 0x118c35a401588e2 0x154429e85ff09fa) (w 0x19bc05f81ad0016 0x1fac05880010732 0x24410a87b9002a 0x137c01787f108e2)))))) (q (q (q (q (q (w 0x127c1b287e90b5e 0x1fdc3f380070fda 0x400280030fe6 0x5600187f70d92) (w 0x209419380f7062d 0x8ec119806b03ca 0x7641b283e305ba 0x17b200cc001026e)) (q (w 0x2fc152827f0a46 0x432880070d2a 0x19bc2fc81f4803b 0x7e00085b11176) (w 0x29422f860304bd 0x11ec05d817907c2 0x113c07881950a6e 0x2fc24e851f0016))) (q (q (w 0x742b640218002 0xd9455d83b90ade 0x227a00ec0010c1a 0x71400e80278d92) (w 0x183417188a10f12 0x2742d588ad0112 0x195200ec015000a 0x3b41cc800b0bfe)) (q (w 0xee405f849d0946 0x54c2a08abb09be 0x22b433780890b56 0x1f2400e80270002) (w 0x2742d58215115a 0x4002801506ca 0x230436d88ae803b 0xbe07088c08057)))) (q (q (q (w 0x19bc01f849d0631 0x5bc5eb81dd0c8e 0x157424f8365039e 0xc62019c0010b62) (w 0x1ad4325864d14c2 0x17fc29e81dd006b 0x12741cc866f0016 0x157401988dd0fa2)) (q (w 0x150460b84df005e 0x3dc4f7815306ca 0x5400e80051012 0x1b6c00f400b8002) (w 0x7c1a388dc803f 0x1400589ef0056 0x2202005c015003a 0xad44af84fd0bb2))) (q (q (w 0x7e41dc802d096e 0x1ccc55d84df060a 0x127c2a0827908e2 0x16ac306813702a6) (w 0x3dc05589ef0112 0xd200fc0011012 0x3c0fa83810456 0x73c0b780130bfe)) (q (w 0x137c337855d093a 0x54c1b288bb115e 0x202407b813713de 0x1400e800b003e) (w 0x3e0008007002a 0x1f5a00fc6c9118d 0x3c00f86c90042 0xd942d5821513de))))) (q (q (q (q (w 0x54002801d0016 0x3e454800b8002 0x27c02c83e10911 0xb8423e8296803b) (w 0x7409b85210fa6 0x15742d885fb0022 0x4c00289ef1186 0x137c0e7836502de)) (q (w 0x540a9800f0a82 0x4600080bf0016 0x347c521817701e5 0xa9418c83ef0aca) (w 0xe6435a864d01da 0x19bc2ff8961093a 0x5bc009801111c2 0xd942a084df039e))) (q (q (w 0x27bc461855d02a6 0x2c0028015001e 0x16c008c001017e 0x2a243ed401d8016) (w 0x843e980af08ea 0x145446c85ad06ca 0x147c24e8195053a 0x4445b80bf0716)) (q (w 0x15740038695003a 0x5400789ef1186 0x1e000800b000a 0xeca005c00100d2) (w 0x219a005c00b0002 0x18c2cc400f800e 0x157433785ff02a2 0xe1c43580d50226)))) (q (q (q (w 0x8541e583d30f86 0x4c36388711322 0x2fc1b681cf01c6 0x54c26f887706ca) (w 0x21a400780050b5e 0x2e00080070016 0xecc00580070049 0xecc439400b8002)) (q (w 0x1e00080070016 0x1b0c003400b80ea 0x4607e8006801f 0x1c03b800f138d) (w 0x16002800b0022 0xecc002800f10ed 0x2f43f940058002 0x14a401e834e800f))) (q (q (w 0x1406f83ef0826 0x1fda005c001031a 0x1c00280e70006 0x1402840078002) (w 0xe2407b825c801f 0x41b281d90622 0x441b188ac8023 0x14073849d11c6)) (q (w 0x21f400786d10002 0x14059800501ce 0x3c05388d8801f 0x56007891a8023) (w 0x18342a081ed0db9 0x65200ec0010d2a 0x7e14e85ed084e 0x27c0bb8a431425)))))))) (q (q (q (q (q (w 0x7c2b881e10572 0x2e430082af0416 0x1574005824d0592 0x3dc3e983990772) (w 0x305c47084a51186 0x22a424689ef1012 0x54c2a08365093a 0x141c00e86950c1a)) (q (w 0x5400080051132 0x1c00788730022 0x3e17b83108017 0x2c05086d70015) (w 0x141b2800e8023 0x40ec81d70002 0x5607e800a801f 0x3e000849d001d))) (q (q (w 0x115c00789ef1119 0x127200ec675000a 0x3c005401f8002 0x3ec0808d32801f) (w 0x26441e783d704b2 0x86000808903de 0x82012c50708a1 0x314400e80250e66)) (q (w 0x3c4b5860d00ee 0x54008800b00ee 0x21dc361800a801f 0x41b2400b801e) (w 0x4600082f2801f 0xde200ac00104b5 0x41f2401d8002 0x96000840a8043)))) (q (q (q (w 0xff2015c0010915 0x4286402d8002 0xce0008352805f 0x153201ac00106dd) (w 0x42a740378002 0xee000811a8073 0x76201ec0010b71 0x414f403f8002)) (q (w 0x11600084368087 0xa92023c0010705 0xc01440018002 0xbc00e40298016) (w 0x7601f800503ae 0xe01480030fe1 0x62014c005008d 0xc44f80090b5e))) (q (q (w 0x2c45a8005111e 0x2436b88b68013 0x1b6c004c00b116a 0x1dc35f88c08033) (w 0x1444b823511b2 0xc0048019114e 0x14444c40038046 0x39c11a88ba8013)) (q (w 0x6e002801a8033 0x6c470800b004d 0xf1404b80448037 0xdec4fd80130b2e) (w 0xf429c83a70c0a 0xb40108039006e 0xa401f800f0076 0x22dc001860d17aa))))) (q (q (q (w 0x2400d801911c2 0x1aea009c0050016 0x25a2010c7f3026e 0x3400083b705ca) (w 0x15bc21783c90bda 0x1574203856b0082 0xc306800f0042 0x4dc4708bd5007e)) (q (w 0x2400c80130fe6 0x600d80050016 0x9cc360801d0fed 0x2b44000400d8016) (w 0x1afc46340138016 0x4c36088ad113a 0x140008077001a 0x22ec00b88b68003))) (q (q (w 0x342aa896e801b 0xc306800b000a 0x9cc36080810007 0x22b2006c0030016) (w 0x340018077138e 0x600186c30002 0x14322844b10e5 0x10a000c0010016)) (w 0x2001c001003e 0xa005c0150066 0x2600280090386 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,182),(1,40),(2,213),(3,2031640),(4,17047683159),(5,16711606422),(7,245),(8,1499315),(15,189),(18,134153036554404),(21,1458309),(24,1116993323036344440),(25,1564855),(26,1892535),(115,17114497145),(348,9798992004),(1169,140200014921878),(1560,468400752277356569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0xae2005c00b0001 0x2c0a7814d0056 0xac4618400b8022 0x7c01283af038a) (w 0x16940198007001e 0x400180351142 0x39c00440039152 0xc2002c003000a)) (w 0x1400489230056 0x2c00080110006 0x2 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h33 h36 h44 h58 h59 h63 h64 h78 h79 h92 h96 h100 h107 h114 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3985,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850⟩,⟨⟨(R u36 Z157 36),Z4093,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1111 85),Z2053,(R u57 Z3111 57)⟩,⟨Z474,Z1293,Z2332,Z3415⟩,⟨(R u78 Z704 78),Z1553,(R (R Z2616 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z35,Z4009,Z35,Z35⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1911 37),Z2889⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4126 u107 107),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1159 85),Z2124,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z500,Z1358,(R u78 Z2370 78),Z3491⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1596 79),Z2654,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1048 21),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z346 79),Z4150,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1206 u32 32),Z2181,(R u128 Z3296 128)⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),Z2435,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1755 114),Z2691,Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4049 u63 63),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2011,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z415 1),(R Z4166 u63 63),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1228 96),Z2276,Z3318⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1521 u14 14) u32 32),(R u114 Z2579 114),Z3633⟩,⟨(R u114 Z929 114),Z1810,(R u114 Z2790 114),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,(R u101 Z1892 101),Z2856⟩,⟨⟨(R u36 Z161 36),Z4100,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1130 21),(R Z2063 u100 100),(R u121 Z3132 121)⟩,⟨(R Z481 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2343,Z3424⟩,⟨(R u78 Z715 78),(R u96 Z1580 96),Z2629,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1018,(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z290 78),(R Z4130 u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3209⟩,⟨(R u78 Z504 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2376,Z3498⟩,⟨(R (R u79 Z775 79) u80 80),(R u128 (R u96 Z1636 96) 128),(R u36 Z2664 36),Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4033 u63 63),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1057 21),(R u37 Z1973 37),(R u121 Z2939 121)⟩,⟨⟨(R Z375 u136 136),Z4154,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1216 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u79 Z544 79),(R u21 Z1461 21),Z2450,Z3560⟩,⟨Z897,(R Z1760 u100 100),(R u37 (R u21 Z2716 21) 37),(R Z3908 u107 107)⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,(R u21 Z1081 21),(R u36 Z2022 36),(R u121 Z3026 121)⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R u37 Z2287 37),Z3322⟩,⟨(R (R Z612 u80 80) u92 92),(R u78 Z1532 78),(R u114 Z2588 114),Z3641⟩,⟨Z942,(R u36 Z1825 36),(R u114 Z2797 114),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,(R u101 Z1898 101),Z2863⟩,⟨⟨Z175,Z4117,Z175,Z175⟩,(R u21 Z1141 21),(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨Z489,(R Z1335 u92 92),(R Z2354 u14 14),Z3449⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 (R u79 Z1585 79) 96),Z2642,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1036 u92 92),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨Z300,Z4135,Z300,Z300⟩,Z1182,Z2154,(R u128 Z3246 128)⟩,⟨Z516,Z1387,(R (R Z2406 u15 15) u63 63),Z3505⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 (R u65 Z1692 65) 101),(R u114 Z2674 114),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4040 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨(R Z400 u80 80),Z4158,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1220,Z2261,(R u128 (R u96 Z3305 96) 128)⟩,⟨(R Z562 u107 107),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3606⟩,⟨Z920,(R u36 Z1772 36),(R u101 (R u85 Z2742 85) 101),Z3914⟩⟩,⟨⟨⟨Z149,Z4061,Z149,Z149⟩,(R u85 Z1103 85),(R u36 Z2028 36),(R u121 Z3038 121)⟩,⟨(R u65 Z449 65),Z1256,(R u101 Z2310 101),Z3327⟩,⟨(R (R Z616 u80 80) u92 92),(R u96 (R u78 Z1538 78) 96),(R u114 Z2592 114),Z3663⟩,⟨Z946,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2812,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R u37 Z1906 37),(R Z2882 u184 184)⟩,⟨⟨Z184,Z4121,Z184,Z184⟩,(R Z1154 u151 151),(R u121 Z2096 121),Z3167⟩,⟨(R u78 Z496 78),Z1339,(R u78 Z2365 78),Z3473⟩,⟨(R u79 Z762 79),(R u96 (R u79 Z1589 79) 96),Z2646,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4024 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1040 u92 92),Z1957,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z334 79),Z4139,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1194,Z2166,(R u128 Z3292 128)⟩,⟨Z528,(R Z1391 u92 92),(R u79 Z2418 79),Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2682,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u121 Z2975 121)⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1224,(R (R Z2270 u100 100) u107 107),(R u128 (R u96 Z3309 96) 128)⟩,⟨Z570,Z1496,Z2488,Z3611⟩,⟨(R u114 Z924 114),Z1782,Z2767,Z3920⟩⟩,⟨⟨⟨Z153,Z4082,Z153,Z153⟩,(R u85 Z1107 85),Z2035,(R u128 Z3090 128)⟩,⟨Z462,(R u121 Z1274 121),(R u101 Z2320 101),Z3378⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),Z2607,Z3670⟩,⟨Z959,(R u37 Z1875 37),Z2837,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,(R u101 Z1889 101),Z2851⟩,⟨⟨Z158,Z4094,Z158,Z158⟩,(R u85 Z1112 85),(R Z2058 u100 100),(R u57 Z3112 57)⟩,⟨Z475,Z1294,Z2335,Z3417⟩,⟨(R u78 Z705 78),(R (R (R Z1576 u15 15) u32 32) u63 63),(R (R Z2618 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),(R u128 Z2890 128)⟩,⟨⟨(R u78 Z284 78),(R Z4127 u107 107),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1166 85),Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z501,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3493⟩,⟨(R (R u79 Z772 79) u80 80),Z1597,(R u36 Z2655 36),Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1049 21),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨(R Z349 u69 69),Z4151,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1213 96),Z2183,(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u79 Z539 79),(R u21 Z1452 21),Z2437,Z3546⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,(R Z2698 u100 100),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R u36 Z2016 36),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u1 Z420 1),(R Z4167 u63 63),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R u37 Z2278 37),Z3319⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u32 32),(R u114 Z2580 114),Z3635⟩,⟨Z930,(R (R Z1813 u100 100) u107 107),(R u114 Z2791 114),Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3996,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z981,(R u101 Z1894 101),Z2858⟩,⟨⟨Z162,(R Z4102 u63 63),Z162,Z162⟩,(R u21 Z1131 21),Z2064,(R u121 Z3137 121)⟩,⟨(R Z484 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2346,Z3427⟩,⟨(R u78 Z717 78),(R u96 (R u79 Z1582 79) 96),Z2630,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u101 Z1935 101),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z291 78),(R Z4131 u107 107),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1170 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3240 128)⟩,⟨Z505,Z1378,Z2382,Z3500⟩,⟨Z795,(R u128 (R u96 Z1641 96) 128),Z2665,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨(R Z376 u136 136),Z4155,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1217 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3301 128)⟩,⟨Z546,(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨Z900,Z1765,(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u21 Z1082 21),(R u36 Z2023 36),(R u121 Z3027 121)⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),(R u37 Z2290 37),Z3323⟩,⟨(R Z613 u80 80),Z1533,(R u114 Z2589 114),Z3645⟩,⟨Z943,(R u36 Z1831 36),(R u114 Z2798 114),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u101 Z1901 101),Z2875⟩,⟨⟨Z178,Z4118,Z178,Z178⟩,(R u21 Z1142 21),(R u57 Z2076 57),Z3155⟩,⟨(R u78 Z491 78),(R Z1336 u92 92),Z2356,Z3469⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 Z1586 96),Z2643,Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1037 u92 92),(R u101 Z1939 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4136,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1188,Z2158,Z3252⟩,⟨Z520,(R Z1388 u92 92),(R (R Z2408 u15 15) u63 63),Z3506⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u114 Z2675 114),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨(R Z401 u80 80),Z4159,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1221,Z2262,(R u128 (R u96 Z3306 96) 128)⟩,⟨Z565,(R u85 Z1488 85),(R u128 Z2467 128),Z3608⟩,⟨Z921,(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4062,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1104 85),(R u36 Z2029 36),(R u121 Z3040 121)⟩,⟨(R u65 Z450 65),(R u121 Z1265 121),(R u101 Z2311 101),Z3328⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 Z1539 96),(R u114 Z2593 114),Z3665⟩,⟨Z954,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2813,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,(R u37 Z1907 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z189 u100 100),Z4122,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1156 85),(R u121 Z2100 121),Z3168⟩,⟨(R u78 Z497 78),(R Z1340 u92 92),Z2366,Z3475⟩,⟨(R u79 Z763 79),(R u79 Z1591 79),Z2647,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u92 92),Z1958,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z335 79),(R Z4140 u63 63),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1195,Z2167,(R u128 Z3293 128)⟩,⟨Z532,(R Z1392 u92 92),(R u79 Z2424 79),Z3522⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),(R u114 Z2684 114),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u121 Z2976 121)⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,(R u96 Z1225 96),(R (R Z2271 u100 100) u107 107),(R u128 (R u96 Z3310 96) 128)⟩,⟨Z576,Z1500,(R (R Z2511 u33 33) u50 50),Z3612⟩,⟨(R u114 Z925 114),Z1783,Z2768,Z3921⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4084 u107 107),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1108 85),Z2046,(R u128 Z3095 128)⟩,⟨Z463,(R u121 Z1277 121),Z2325,Z3384⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,Z2610,Z3690⟩,⟨Z962,(R u37 Z1876 37),Z2838,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,Z971,(R u101 Z1890 101),Z2852⟩,⟨⟨(R u36 Z159 36),Z4096,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1128,(R Z2059 u100 100),(R u57 Z3124 57)⟩,⟨Z479,Z1296,Z2340,Z3420⟩,⟨(R u78 Z706 78),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R Z2619 u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1932 101),(R u128 Z2903 128)⟩,⟨⟨(R u78 Z287 78),(R Z4128 u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z502 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3495⟩,⟨(R (R u79 Z773 79) u80 80),(R u79 Z1598 79),Z2656,Z3821⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,Z1214,Z2185,(R u128 Z3298 128)⟩,⟨Z541,(R u21 Z1456 21),Z2439,Z3547⟩,⟨Z883,(R u114 Z1757 114),Z2700,Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),(R u36 Z2017 36),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R Z429 u137 137),Z1235,(R u37 Z2281 37),Z3320⟩,⟨Z593,(R u96 Z1527 96),(R u114 Z2583 114),Z3637⟩,⟨Z936,(R u36 Z1819 36),(R u114 Z2792 114),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3997 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u101 Z1895 101),Z2859⟩,⟨⟨Z172,(R Z4114 u107 107),Z172,Z172⟩,(R u21 Z1133 21),(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨(R u78 Z486 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2351 u14 14),Z3428⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 Z1583 96),Z2636,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4015 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z293 78),(R (R Z4132 u63 63) u107 107),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1171 85),Z2147,(R u128 Z3241 128)⟩,⟨Z512,Z1381,Z2383,Z3501⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u128 (R u96 Z1647 96) 128),(R u36 Z2666 36),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z382,Z4156,Z382,Z382⟩,Z1218,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u79 Z550 79),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨(R Z906 u50 50),(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z3911⟩⟩,⟨⟨⟨Z147,Z4059,Z147,Z147⟩,(R u21 Z1083 21),Z2025,(R u121 Z3029 121)⟩,⟨(R u65 Z446 65),(R u57 Z1248 57),(R u37 Z2291 37),Z3325⟩,⟨(R (R Z614 u80 80) u92 92),(R u78 Z1536 78),(R u114 Z2590 114),Z3651⟩,⟨Z944,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2803,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z179,Z4119,Z179,Z179⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z3158⟩,⟨(R u78 Z492 78),(R Z1337 u92 92),(R u78 Z2359 78),Z3470⟩,⟨(R (R u78 Z723 78) u80 80),(R u96 (R u79 Z1587 79) 96),Z2644,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z331 79),Z4137,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1189,Z2164,Z3263⟩,⟨Z521,(R Z1389 u92 92),(R u79 Z2412 79),Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R u114 Z2677 114),Z3871⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u121 Z2945 121)⟩,⟨⟨(R Z403 u80 80),(R Z4160 u63 63),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1222 96),Z2265,(R u128 Z3307 128)⟩,⟨Z566,(R u85 Z1490 85),(R u128 Z2473 128),Z3609⟩,⟨(R u114 Z922 114),(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4063,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1105 85),(R u36 Z2030 36),Z3052⟩,⟨Z455,(R u121 Z1268 121),(R u101 Z2316 101),Z3352⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u78 Z1540 78) 96),Z2594,Z3666⟩,⟨Z956,(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2830 u63 63),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u37 Z1908 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z190 u100 100),(R Z4123 u63 63),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1157 85),(R Z2112 u107 107),Z3178⟩,⟨(R u78 Z498 78),Z1341,Z2367,Z3488⟩,⟨(R u79 Z764 79),Z1592,Z2652,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1959 37),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1201,Z2168,(R u128 (R u96 Z3294 96) 128)⟩,⟨(R Z533 u15 15),Z1393,(R u79 Z2428 79),Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1727 36),(R u114 Z2686 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u1 Z408 1),(R Z4164 u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1226 96),(R (R Z2273 u100 100) u107 107),(R u128 Z3311 128)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1507,(R u121 (R u114 Z2516 114) 121),Z3613⟩,⟨(R u114 Z927 114),Z1785,(R Z2776 u50 50),Z3922⟩⟩,⟨⟨⟨Z155,Z4086,Z155,Z155⟩,(R u85 Z1109 85),Z2047,(R Z3102 u92 92)⟩,⟨Z469,Z1282,Z2329,Z3388⟩,⟨(R u79 Z657 79),(R u78 Z1545 78),Z2613,Z3697⟩,⟨Z967,(R u37 Z1879 37),Z2839,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R u101 Z1891 101),Z2855⟩,⟨⟨(R u36 Z160 36),Z4098,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1129,(R Z2062 u100 100),(R Z3129 u63 63)⟩,⟨(R Z480 u14 14),Z1305,Z2341,Z3422⟩,⟨(R u78 Z707 78),(R (R (R Z1578 u15 15) u32 32) u63 63),Z2627,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u101 Z1933 101),Z2908⟩,⟨⟨(R u78 Z288 78),(R Z4129 u107 107),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3496⟩,⟨(R (R u79 Z774 79) u80 80),(R u79 Z1599 79),(R u36 Z2657 36),Z3822⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u21 Z1053 21),(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨⟨Z370,(R Z4153 u63 63),Z370,Z370⟩,Z1215,Z2188,(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),Z2444,Z3559⟩,⟨Z894,(R u114 Z1758 114),(R u37 (R u21 Z2710 21) 37),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4055 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z2019,(R u121 Z2982 121)⟩,⟨(R u65 Z434 65),(R u57 Z1239 57),(R u37 Z2284 37),Z3321⟩,⟨Z600,(R u96 (R u78 Z1529 78) 96),(R u114 Z2586 114),Z3639⟩,⟨Z941,(R u36 Z1822 36),(R u114 Z2796 114),(R Z3930 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R u101 Z1896 101),Z2862⟩,⟨⟨Z173,Z4115,Z173,Z173⟩,(R u21 Z1140 21),(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨Z488,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3443⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 Z1584 96),Z2641,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4016 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1028,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z2152,(R u128 Z3245 128)⟩,⟨Z515,Z1384,Z2387,Z3503⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u36 Z2667 36),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z391,Z4157,Z391,Z391⟩,(R u96 Z1219 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3304 128)⟩,⟨(R u79 Z555 79),(R u85 Z1482 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨(R Z908 u50 50),(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4060,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1085 21),Z2026,(R u121 Z3036 121)⟩,⟨(R u65 Z447 65),(R u57 Z1251 57),(R u101 Z2304 101),Z3326⟩,⟨(R Z615 u92 92),(R u96 Z1537 96),(R u114 Z2591 114),Z3661⟩,⟨Z945,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2806,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,Z1905,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z181,Z4120,Z181,Z181⟩,(R u21 Z1144 21),(R Z2086 u33 33),Z3166⟩,⟨Z495,(R Z1338 u92 92),(R u78 Z2362 78),Z3471⟩,⟨(R u79 Z761 79),(R u96 Z1588 96),Z2645,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1039 u92 92),(R u101 Z1941 101),(R u121 Z2930 121)⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,Z1192,Z2165,(R u128 Z3291 128)⟩,⟨Z522,(R Z1390 u92 92),(R u79 Z2417 79),Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2680,Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z404 u80 80),(R Z4161 u63 63),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1223 96),Z2268,(R u128 (R u96 Z3308 96) 128)⟩,⟨Z567,(R u85 Z1493 85),(R Z2483 u80 80),Z3610⟩,⟨Z923,(R u36 Z1775 36),Z2753,(R Z3917 u63 63)⟩⟩,⟨⟨⟨Z152,(R Z4064 u63 63),Z152,Z152⟩,(R u85 Z1106 85),Z2031,(R u128 Z3083 128)⟩,⟨Z459,(R u121 Z1271 121),(R u101 Z2317 101),Z3372⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R u78 Z1542 78) 96),Z2606,Z3668⟩,⟨Z957,(R u37 Z1873 37),(R Z2832 u63 63),(R Z3939 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1910 37),(R u128 Z2887 128)⟩,⟨⟨(R Z191 u100 100),(R Z4124 u107 107),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z499,Z1355,(R u78 Z2368 78),Z3489⟩,⟨(R u79 Z768 79),(R u79 Z1595 79),(R u36 Z2653 36),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u37 Z1960 37),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z344 79),Z4149,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1203 u32 32),Z2169,(R u128 Z3295 128)⟩,⟨(R Z534 u15 15),Z1447,(R Z2429 u107 107),Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1737 u33 33) u50 50),(R u114 Z2688 114),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1227,(R (R Z2274 u100 100) u107 107),Z3317⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1518,(R u114 Z2571 114),Z3632⟩,⟨(R u114 Z928 114),(R Z1791 u33 33),(R Z2778 u50 50),Z3923⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4090,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1110 85),Z2052,Z3105⟩,⟨Z473,Z1288,Z2330,Z3412⟩,⟨(R u78 Z703 78),(R u78 Z1546 78),(R (R Z2615 u59 59) u179 179),Z3742⟩,⟨Z968,(R u37 Z1885 37),Z2849,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
