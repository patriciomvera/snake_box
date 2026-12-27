import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (lf 57349) (lf 9002857885867424759956) (lf 53332622934096) (lf 3178845)) (node (lf 7674566190327676371080) (lf 13893165191) (lf 13503584176538181550126) (lf 138552827412566)) (node (lf 999903581619568790) (lf 16174948559) (lf 16980549813) (lf 999903581619568790)) (node (lf 7315267629) (lf 6241869907) (lf 141304224686305) (lf 7315267629))) (node (node (lf 13221568645) (lf 4228358203) (lf 129757540286628) (lf 3342697)) (node (lf 46732801122323) (lf 14564335753) (lf 62129856946257) (lf 46732801122323)) (node (lf 95119098552453) (lf 6107619411) (lf 1153058410180837560) (lf 95119098552453)) (node (lf 7449485359) (lf 12839492374438441861196) (lf 3178761) (lf 7449485359))) (node (node (lf 11208351879) (lf 12685107381) (lf 1108012517094375590) (lf 139647641436176)) (node (lf 188423) (lf 6241755205) (lf 9445818464107209818288) (lf 188423)) (node (lf 10847144907794660253702) (lf 117112149942421) (lf 68727664902204) (lf 10847144907794660253702)) (node (lf 8781505959783715618958) (lf 16980353229) (lf 3195179) (lf 8781505959783715618958))) (node (node (lf 13758505101) (lf 14295867589) (lf 139104396091597) (lf 1884262)) (node (lf 155037179535378) (lf 7449862223) (lf 2023651) (lf 155037179535378)) (node (lf 101716705222821) (lf 9076798002144061571222) (lf 141304358985967) (lf 101716705222821)) (node (lf 3557187603) (lf 123710025162959) (lf 3293509) (lf 3557187603)))) (node (node (node (lf 1204357) (lf 4228276263) (lf 9445746397716005191888) (lf 3342685)) (node (lf 7674638256168252833928) (lf 127008023109831) (lf 140203907735759) (lf 136354475212896)) (node (lf 1318945) (lf 15101206733) (lf 17114800375) (lf 1318945)) (node (lf 11879686309) (lf 14832853203) (lf 1157564759124345056) (lf 11879686309))) (node (node (lf 13221798021) (lf 4501284810151336230938) (lf 1892455) (lf 3244399)) (node (lf 46732801122309) (lf 118761216065672) (lf 508967238280806448) (lf 46732801122309)) (node (lf 11342749829) (lf 14698586323) (lf 8389615675) (lf 11342749829)) (node (lf 4228243471) (lf 15101305051) (lf 3326235) (lf 4228243471))) (node (node (lf 1122313) (lf 139100905971885) (lf 66527500754985) (lf 117659019165736)) (node (lf 5838659591) (lf 14832771277) (lf 1007699) (lf 5838659591)) (node (lf 95668787273862) (lf 9002984002601856041108) (lf 9445872513900345131228) (lf 95668787273862)) (node (lf 62125695639569) (lf 69825498701915) (lf 3326251) (lf 62125695639569))) (node (node (lf 1216014783430647814) (lf 14295801989) (lf 16980484269) (lf 2080894)) (node (lf 1794203) (lf 14966989007) (lf 2056403) (lf 1794203)) (node (lf 792726454291169416) (lf 14564384981) (lf 9445881521099733975230) (lf 792726454291169416)) (node (lf 12148170899) (lf 15101321423) (lf 3260743) (lf 12148170899)))) (node (node (node (lf 2483101701) (lf 4161159190) (lf 9445746397715736690848) (lf 3318163)) (node (lf 10134659219) (lf 1035945575865442438) (lf 140203773452463) (lf 138553901154406)) (node (lf 1843361) (lf 16175079633) (lf 17114783959) (lf 1843361)) (node (lf 11611185293) (lf 53332555817045) (lf 3187075) (lf 11611185293))) (node (node (lf 2617319431) (lf 12550824091) (lf 495453140528414790) (lf 3252619)) (node (lf 117110136283283) (lf 745551) (lf 132507192107217) (lf 117110136283283)) (node (lf 810742502202318980) (lf 14698569875) (lf 16980599003) (lf 810742502202318980)) (node (lf 12819243183) (lf 139103322218709) (lf 3227941) (lf 12819243183))) (node (node (lf 9740061023700435124228) (lf 8523341883) (lf 1941613) (lf 1474612)) (node (lf 2214780949) (lf 15906480269) (lf 679987) (lf 2214780949)) (node (lf 57727649128487) (lf 52232641470535) (lf 9335178535360133824700) (lf 57727649128487)) (node (lf 132503030849681) (lf 69825364451415) (lf 3211583) (lf 132503030849681))) (node (node (lf 13892722831) (lf 1630279) (lf 69826572574823) (lf 131955623329876)) (node (lf 846764701211852940) (lf 16040714383) (lf 1728691) (lf 846764701211852940)) (node (lf 385069) (lf 16711885015) (lf 141304359002361) (lf 385069)) (node (lf 32988906012708) (lf 17114587355) (lf 3195211) (lf 32988906012708)))) (node (node (node (lf 4630683653) (lf 12416614568) (lf 1892579) (lf 3342691)) (node (lf 7748434236364146507923) (lf 14564335815) (lf 1080995317645164718) (lf 139654889193596)) (node (lf 29139809902597) (lf 1728595) (lf 1153058410315284696) (lf 29139809902597)) (node (lf 8707709976289488437388) (lf 68725987057749) (lf 3260675) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 68723570860085) (lf 131407143297191) (lf 117657408552976)) (node (lf 117110136283269) (lf 1679437) (lf 132507057660081) (lf 117110136283269)) (node (lf 6912548903) (lf 50583239802900) (lf 16846119099) (lf 6912548903)) (node (lf 11745419407) (lf 16980386013) (lf 3211559) (lf 11745419407))) (node (node (lf 11342520453) (lf 17114325167) (lf 1639378441399271468) (lf 139650057355316)) (node (lf 2147663892) (lf 6376005711) (lf 2007267) (lf 2147663892)) (node (lf 468400752277372936) (lf 47834259308566) (lf 69826438225983) (lf 468400752277372936)) (node (lf 132503030800529) (lf 12913288357382577635406) (lf 3326271) (lf 132503030800529))) (node (node (lf 927837190414786694) (lf 1468220762757849094) (lf 69826438291535) (lf 123159664394326)) (node (lf 10805764239) (lf 62128917192781) (lf 16712114389) (lf 10805764239)) (node (lf 1433773) (lf 16711950553) (lf 141304358969569) (lf 1433773)) (node (lf 101716973740181) (lf 17114587343) (lf 3342667) (lf 101716973740181))))) (node (node (node (node (lf 155653) (lf 9002839869819446395028) (lf 53332622934048) (lf 3244381)) (node (lf 7674638247921714299016) (lf 15503909063) (lf 140203907735783) (lf 139652339056726)) (node (lf 999903581619568782) (lf 14027448465) (lf 2007253) (lf 999903581619568782)) (node (lf 4094009381) (lf 8255152219) (lf 141303956250849) (lf 4094009381))) (node (node (lf 11074117765) (lf 4094124083) (lf 134155586797732) (lf 3178861)) (node (lf 3556941829) (lf 118761216065732) (lf 62129856946225) (lf 3556941829)) (node (lf 11611218085) (lf 5839151123) (lf 2056315) (lf 11611218085)) (node (lf 4228243495) (lf 12839492372788973043788) (lf 3293455) (lf 4228243495))) (node (node (lf 11208417415) (lf 139100906021045) (lf 1108016365720617126) (lf 98967321215016)) (node (lf 5838659591) (lf 7315497029) (lf 1153054011731607728) (lf 5838659591)) (node (lf 127005338443943) (lf 9003002018649834406084) (lf 68727664771132) (lf 127005338443943)) (node (lf 1450033) (lf 9298167940976811344076) (lf 3244331) (lf 1450033))) (node (node (lf 11610988677) (lf 1679557) (lf 139104396091565) (lf 1966192)) (node (lf 155037179789339) (lf 6375989263) (lf 2023635) (lf 155037179789339)) (node (lf 101716168319113) (lf 9076770979996205891734) (lf 141304358887615) (lf 101716168319113)) (node (lf 483379) (lf 140202833862871) (lf 3342661) (lf 483379)))) (node (node (node (lf 9798992004) (lf 4228276247) (lf 8302034753247350751392) (lf 3211615)) (node (lf 1543675923) (lf 118211393151111) (lf 140203907735727) (lf 138553498501216)) (node (lf 6509830161) (lf 16174948557) (lf 16712130791) (lf 6509830161)) (node (lf 12685025453) (lf 14698569883) (lf 1157564758855909600) (lf 12685025453))) (node (node (lf 7231862348606289805445) (lf 12819341499) (lf 57731273252903) (lf 3260783)) (node (lf 10182981059645083369476) (lf 118761216049288) (lf 508967238012370992) (lf 10182981059645083369476)) (node (lf 99517413499013) (lf 14295916691) (lf 8523833435) (lf 99517413499013)) (node (lf 7449600047) (lf 139103053766869) (lf 3244321) (lf 7449600047))) (node (node (lf 2751537159) (lf 16980091061) (lf 66528037642281) (lf 131952670539816)) (node (lf 14429642899) (lf 15906513101) (lf 1007667) (lf 14429642899)) (node (lf 1384489) (lf 9003002017000365523092) (lf 9445872513900345131196) (lf 1384489)) (node (lf 11216124826914795126824) (lf 53332690001999) (lf 3178801) (lf 11216124826914795126824))) (node (node (lf 9731956871) (lf 1613957) (lf 139104127393965) (lf 117661971955796)) (node (lf 14698111123) (lf 16040730831) (lf 2056371) (lf 14698111123)) (node (lf 828755251310133384) (lf 136903762043093) (lf 9445881521099197104318) (lf 828755251310133384)) (node (lf 12550824083) (lf 17114603743) (lf 3293511) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 3355754518) (lf 9445746396616225063072) (lf 3342687)) (node (lf 12013707411) (lf 14027382981) (lf 131407143362735) (lf 139653412798566)) (node (lf 15100813457) (lf 15101206673) (lf 16577781975) (lf 15100813457)) (node (lf 15906218149) (lf 68725987057755) (lf 3195139) (lf 15906218149))) (node (node (lf 4764803079) (lf 16845856923) (lf 495453140528414758) (lf 3187075)) (node (lf 12147925125) (lf 181425459019852) (lf 141303419363537) (lf 12147925125)) (node (lf 1368103) (lf 981902380739747986) (lf 16980598971) (lf 1368103)) (node (lf 11879702671) (lf 15101305045) (lf 3309861) (lf 11879702671))) (node (node (lf 9731907719) (lf 8523341871) (lf 68727060930637) (lf 116560312827956)) (node (lf 1543675913) (lf 8707854109071898083468) (lf 67076786634802) (lf 1543675913)) (node (lf 216195324652584968) (lf 52232641372183) (lf 9445872510601273245884) (lf 216195324652584968)) (node (lf 97318390276241) (lf 69825364418639) (lf 3244351) (lf 97318390276241))) (node (node (lf 11745222791) (lf 56630687948871) (lf 62129856897071) (lf 136353669906516)) (node (lf 990895282853200020) (lf 8781650092566125265038) (lf 9224480056518695862450) (lf 990895282853200020)) (node (lf 483373) (lf 15101272277) (lf 141304359002353) (lf 483373)) (node (lf 32988906012692) (lf 140202699579599) (lf 3244363) (lf 32988906012692)))) (node (node (node (lf 4630814725) (lf 16644513972) (lf 15906414757) (lf 3178857)) (node (lf 1220629) (lf 14564335813) (lf 1144046262788145326) (lf 1220629)) (node (lf 1315075283132653572) (lf 5839167571) (lf 1153058410315284664) (lf 1315075283132653572)) (node (lf 1433647) (lf 68725987057741) (lf 3293443) (lf 1433647))) (node (node (lf 10134560903) (lf 68723570810925) (lf 1108016365720846534) (lf 126453501706256)) (node (lf 1237015) (lf 5436448837) (lf 1153054011731837136) (lf 1237015)) (node (lf 3154436103) (lf 46734747664404) (lf 2072701) (lf 3154436103)) (node (lf 16040452263) (lf 139103053717709) (lf 3227943) (lf 16040452263))) (node (node (lf 11342585993) (lf 139650796044462) (lf 16980517101) (lf 1736788)) (node (lf 1476558856) (lf 7449747535) (lf 2007251) (lf 1476558856)) (node (lf 468400752277356552) (lf 51682885550102) (lf 69827176546398) (lf 468400752277356552)) (node (lf 1466419) (lf 123710025195735) (lf 3350935) (lf 1466419))) (node (node (lf 1187857) (lf 1468229558850871302) (lf 69826438291503) (lf 126458199326806)) (node (lf 12819112087) (lf 62128917192721) (lf 16712114357) (lf 12819112087)) (node (lf 12483674284) (lf 1117015867454570708) (lf 141304358904033) (lf 12483674284)) (node (lf 101716973625493) (lf 1843297) (lf 3211601) (lf 101716973625493))))) (node (node (node (node (lf 141838207991812) (lf 9002857884217955877012) (lf 53332622835744) (lf 3277149)) (node (lf 7674638256168252850316) (lf 14430036103) (lf 132507192058063) (lf 126458870415456)) (node (lf 999903581619536014) (lf 132506252353743) (lf 2007221) (lf 999903581619536014)) (node (lf 7315234853) (lf 6376087635) (lf 1157564759124410608) (lf 7315234853))) (node (node (lf 11074183301) (lf 8254890043) (lf 1099008066618687652) (lf 3309933)) (node (lf 5704425477) (lf 114362498449544) (lf 508967238281003088) (lf 5704425477)) (node (lf 99517145063557) (lf 12470404365078758055954) (lf 8523849851) (lf 99517145063557)) (node (lf 3154436111) (lf 123709890978005) (lf 3277077) (lf 3154436111))) (node (node (lf 13355901063) (lf 16980091067) (lf 66528037642343) (lf 1376296)) (node (lf 712727) (lf 7315628109) (lf 1153054011597390000) (lf 712727)) (node (lf 127004935774343) (lf 8117540287063797563540) (lf 68726725247036) (lf 127004935774343)) (node (lf 62125695688745) (lf 1826911) (lf 3260715) (lf 62125695688745))) (node (node (lf 13758472325) (lf 13758931077) (lf 132507057627309) (lf 2031736)) (node (lf 1269907) (lf 7449731087) (lf 2023603) (lf 1269907)) (node (lf 6789194545579406164104) (lf 9076798002144061472918) (lf 9445881521099734106334) (lf 6789194545579406164104)) (node (lf 417811) (lf 15101321431) (lf 3211591) (lf 417811)))) (node (node (node (lf 1089541) (lf 4228177943) (lf 9445746397716005191840) (lf 3277151)) (node (lf 5570224147) (lf 127007486173319) (lf 132507191861423) (lf 139653010145376)) (node (lf 158336117121040) (lf 14027432081) (lf 16712130775) (lf 158336117121040)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 1157563659344281824) (lf 15906250925))) (node (node (lf 1105927) (lf 12819325107) (lf 56631493189671) (lf 3285391)) (node (lf 12147925139) (lf 647245) (lf 508966138500743216) (lf 12147925139)) (node (lf 12148121765) (lf 14698602707) (lf 8523833403) (lf 12148121765)) (node (lf 4058562945784431820814) (lf 14832853205) (lf 3293473) (lf 4058562945784431820814))) (node (node (lf 2751537157) (lf 16980091053) (lf 1621357445551800360) (lf 138549740404776)) (node (lf 14429642887) (lf 15906480325) (lf 811091) (lf 14429642887)) (node (lf 22542605918217) (lf 9003002018649834291348) (lf 9445872513900345000124) (lf 22542605918217)) (node (lf 97318524493969) (lf 69825498701911) (lf 3178813) (lf 97318524493969))) (node (node (lf 113809185431687) (lf 14295867589) (lf 1135039063399170220) (lf 123159530176596)) (node (lf 10403094669) (lf 16040714439) (lf 1859795) (lf 10403094669)) (node (lf 828759099802173576) (lf 15101272279) (lf 9445881518900173848766) (lf 828759099802173576)) (node (lf 102266662445202) (lf 140202699612375) (lf 3342663) (lf 102266662445202)))) (node (node (node (lf 2483134469) (lf 4161060886) (lf 1859683) (lf 3195235)) (node (lf 12013756563) (lf 14564253893) (lf 140203773255855) (lf 138554572243056)) (node (lf 1351717) (lf 16174948497) (lf 2039929) (lf 1351717)) (node (lf 15906349229) (lf 68725718605909) (lf 3227907) (lf 15906349229))) (node (node (lf 2617434119) (lf 9224227824150620029082) (lf 468430992672604198) (lf 3219847)) (node (lf 14295408773) (lf 1794255) (lf 141303419347153) (lf 14295408773)) (node (lf 3154452519) (lf 1744981) (lf 17114816731) (lf 3154452519)) (node (lf 16040468655) (lf 139103322218701) (lf 3326245) (lf 16040468655))) (node (node (lf 11342520455) (lf 1432213954964701230) (lf 68727060930605) (lf 123157382692916)) (node (lf 2214780937) (lf 1695823) (lf 2023669) (lf 2214780937)) (node (lf 468400752277372964) (lf 51682885648454) (lf 2089087) (lf 468400752277372964)) (node (lf 132503030833321) (lf 12913153249393756520526) (lf 3277119) (lf 132503030833321))) (node (node (lf 13892706439) (lf 47834057990151) (lf 69826572574799) (lf 138552693194836)) (node (lf 990895282853200012) (lf 1712209) (lf 16980582645) (lf 990895282853200012)) (node (lf 483375) (lf 136904298930389) (lf 141304359002337) (lf 483375)) (node (lf 29140413874196) (lf 14967038159) (lf 3260747) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 16644513960) (lf 134156258132164) (lf 3211625)) (node (lf 3556941843) (lf 14027366537) (lf 1974385) (lf 3556941843)) (node (lf 1315079681447600132) (lf 6107603027) (lf 1121531563521802424) (lf 1315079681447600132)) (node (lf 3288719399) (lf 68725718556749) (lf 3326211) (lf 3288719399))) (node (node (lf 11208302727) (lf 1423171021246464044) (lf 1108016365720846502) (lf 131951059927056)) (node (lf 188435) (lf 6241787981) (lf 1153054011731837104) (lf 188435)) (node (lf 6912598055) (lf 50583239688212) (lf 68726792364093) (lf 6912598055)) (node (lf 16040583343) (lf 14832804045) (lf 3309863) (lf 16040583343))) (node (node (lf 9731940485) (lf 1613893) (lf 16175177933) (lf 1753174)) (node (lf 2147663880) (lf 6375989319) (lf 2007219) (lf 2147663880)) (node (lf 101716168335525) (lf 9076798002144061571270) (lf 69827176546366) (lf 101716168335525)) (node (lf 434227) (lf 140202833862875) (lf 3178821) (lf 434227))) (node (node (lf 2951695233922430500872) (lf 14430101703) (lf 69826438094895) (lf 131955757547606)) (node (lf 855771900466610318) (lf 12396644407632502292496) (lf 2072821) (lf 855771900466610318)) (node (lf 3288703013) (lf 1794139) (lf 141304224751857) (lf 3288703013)) (node (lf 6936804533563976614036) (lf 53332690051153) (lf 3227987) (lf 6936804533563976614036))))) (node (node (node (node (lf 1106053) (lf 9002857885867424645268) (lf 53332488618016) (lf 3293533)) (node (lf 7674638256168252850312) (lf 15503777927) (lf 132507192058031) (lf 131956428636256)) (node (lf 999903581216882830) (lf 123709085573265) (lf 16443416757) (lf 999903581216882830)) (node (lf 7315365933) (lf 14967087323) (lf 1157564759124410592) (lf 7315365933))) (node (node (lf 13221666949) (lf 4228341787) (lf 134156257886372) (lf 3211631)) (node (lf 5704687637) (lf 118760544960648) (lf 508967238281003056) (lf 5704687637)) (node (lf 12148088997) (lf 14430150867) (lf 8389615707) (lf 12148088997)) (node (lf 7449468967) (lf 139103322218715) (lf 3244315) (lf 7449468967))) (node (node (lf 13356032135) (lf 12685058221) (lf 62129454243881) (lf 116559507521576)) (node (lf 5838659603) (lf 14027432133) (lf 1007715) (lf 5838659603)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 141304224653501) (lf 127005338427527)) (node (lf 62125695672361) (lf 53332690034775) (lf 3309867) (lf 62125695672361))) (node (node (lf 918828891648401540) (lf 1745093) (lf 16980484301) (lf 2064508)) (node (lf 1532059) (lf 14027448519) (lf 2056419) (lf 1532059)) (node (lf 828759099802173604) (lf 9076798001593970114710) (lf 9445881521099734106302) (lf 828759099802173604)) (node (lf 12550840499) (lf 140202833862863) (lf 3227975) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 4161159206) (lf 9445746397716005126304) (lf 3293535)) (node (lf 3025491222364862709779) (lf 127008023044231) (lf 140203773452495) (lf 131956831289446)) (node (lf 1319057) (lf 132506252353741) (lf 17114783975) (lf 1319057)) (node (lf 12684992677) (lf 1810525) (lf 3162371) (lf 12684992677))) (node (node (lf 1543577607) (lf 12819325083) (lf 61029808136231) (lf 3342703)) (node (lf 14295408787) (lf 745549) (lf 141303419363565) (lf 14295408787)) (node (lf 12148056197) (lf 14430134419) (lf 17114833147) (lf 12148056197)) (node (lf 11879702695) (lf 16980353243) (lf 3178789) (lf 11879702695))) (node (node (lf 2751602697) (lf 1564735) (lf 1621361843598311464) (lf 139649252048936)) (node (lf 117657878806662) (lf 15906611405) (lf 811059) (lf 117657878806662)) (node (lf 57727112241189) (lf 1761367) (lf 9445872513899808129212) (lf 57727112241189)) (node (lf 132503030849705) (lf 69825498701903) (lf 3244349) (lf 132503030849705))) (node (node (lf 11745239183) (lf 14295801989) (lf 1957999) (lf 126458065109076)) (node (lf 14832279693) (lf 16040845519) (lf 1859763) (lf 14832279693)) (node (lf 828759099802157192) (lf 136904298930391) (lf 9408965512754617893054) (lf 828759099802157192)) (node (lf 1482805) (lf 14967070935) (lf 3162443) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 136901614280873) (lf 23757373539) (lf 3228003)) (node (lf 14161240211) (lf 13356277897) (lf 1144046262788341966) (lf 139654620758136)) (node (lf 29140078370853) (lf 8855446076609906966672) (lf 141303956299961) (lf 29140078370853)) (node (lf 15906218125) (lf 53332555767885) (lf 3252619) (lf 15906218125))) (node (node (lf 4764917767) (lf 1548349) (lf 495453140528185382) (lf 1179664)) (node (lf 14295670933) (lf 14631420108) (lf 141303419347121) (lf 14295670933)) (node (lf 2751782919) (lf 50583239802948) (lf 17114816699) (lf 2751782919)) (node (lf 12819226791) (lf 15101305037) (lf 3162407) (lf 12819226791))) (node (node (lf 9731907717) (lf 17114325179) (lf 1639371844329504812) (lf 138550545711156)) (node (lf 2214764553) (lf 5436465223) (lf 2056437) (lf 2214764553)) (node (lf 468396903785332744) (lf 51682885648406) (lf 69827243532351) (lf 468396903785332744)) (node (lf 132503030833297) (lf 12913288357932669026382) (lf 3309887) (lf 132503030833297))) (node (node (lf 13892968591) (lf 56630687883271) (lf 69826572574767) (lf 139652204838996)) (node (lf 990895282853150860) (lf 62128917192783) (lf 2040053) (lf 990895282853150860)) (node (lf 163831125229612) (lf 16711885013) (lf 141304358969585) (lf 163831125229612)) (node (lf 32988905898004) (lf 17114587351) (lf 3293515) (lf 32988905898004)))) (node (node (node (lf 11074084997) (lf 1531963) (lf 134156258132132) (lf 3228009)) (node (lf 5704425491) (lf 14564237449) (lf 62129856946281) (lf 5704425491)) (node (lf 99517413531813) (lf 5704933395) (lf 1153058410315055288) (lf 99517413531813)) (node (lf 4228259887) (lf 12839366271999406669900) (lf 3350935) (lf 4228259887))) (node (node (lf 13355786375) (lf 1423205656064114732) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 5838659603) (lf 7315529805) (lf 1085498367919390896) (lf 5838659603)) (node (lf 6912532487) (lf 121510330785989) (lf 68727664902236) (lf 6912532487)) (node (lf 16040452239) (lf 16980353237) (lf 3162411) (lf 16040452239))) (node (node (lf 11611021453) (lf 178125984538628) (lf 16175177901) (lf 1835104)) (node (lf 2147647496) (lf 7449731143) (lf 2056439) (lf 2147647496)) (node (lf 101716168335497) (lf 8191327264458147414166) (lf 69827176415294) (lf 101716168335497)) (node (lf 3959857203) (lf 15101321435) (lf 3195205) (lf 3959857203))) (node (node (lf 6493974569610265067656) (lf 15503843527) (lf 13503521126143398363182) (lf 136353804124246)) (node (lf 999887088542466190) (lf 15101206735) (lf 16980549845) (lf 999887088542466190)) (node (lf 4094042157) (lf 6376104027) (lf 141304224751841) (lf 4094042157)) (node (lf 9002857885867424759972) (lf 53332690051105) (lf 3277139) (lf 9002857885867424759972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x36234dc3bf0aa1 0x1374103469d814e 0x4ac12381fd83fa 0x14942af412b8166) (w 0x1a7e18d8356840f 0x1a860c7819101e1 0x1a8e29f84c9066d 0xbca352c4c90abd)) (q (w 0x6d41f48105008a 0x135c2a741b18362 0x29c0f9454f8aa6 0xd72353c1dd0aa7) (w 0x109a354c51107e6 0x83a210c42109b2 0x46c0bb8253026a 0x16442cb85af0b86))) (q (q (w 0x109e002858f0b2a 0x1592355c0c501b1 0x842356c4e309d2 0x13441ab46af8996) (w 0x1ace057800a8d63 0x1ad61a18347004e 0xd161a684db0689 0x8421a6c4e9068d)) (q (w 0x14bc2a446b783ba 0xc6c19c46b989fe 0x1af628883608d77 0x1afe10281630401) (w 0xd7e1af84e306c9 0x197a360c2690691 0xddc32d46c38afe 0x15c433346c58cca)))) (q (q (q (w 0x135428f46c78cd2 0x116c35c451f8a42 0x196c33386690cc6 0x1b2631a85f08a43) (w 0x1462365c52f0a99 0x13e428c46cd89ea 0x1b4612c817a8d9f 0x1102369c5710a31)) (q (w 0xa0c1b146d58506 0x1b661f283608daf 0xd0a36dc4c90ab5 0x14bc2a546dd84c2) (w 0xfdc14283648dbf 0xa141af43658a22 0x1b2e2ba86ca8dc3 0x83a371c4e50401))) (q (q (w 0xd120d2c1a9034a 0x7740fa46e584c2 0x1ba622d854e8dcf 0x1bae28084ff0ca5) (w 0xacc2e386110bed 0x7a410046ed82ee 0x1bc6142800a8ddf 0x17260bb859f0b91)) (q (w 0x1bce12585010a99 0x1bd61df84ff068d 0xeb437bc3bd056d 0xa9c16382a88df3) (w 0x1bf626d854c8df7 0xd8a37fc31b0675 0x13c41a54701850a 0x141c0938267040a))))) (q (q (q (q (w 0x1c1610b851a8e07 0x5da383c52b0abd 0xee437945c78b8e 0xcc4075838c8e13) (w 0x1ad637c86b481d7 0xef413080b50689 0xca419582b70016 0xef437246b58d6a)) (q (w 0x1c2e13383488dcb 0x150a386c451083d 0xb2c20e470f8a4a 0x12fa389c2c70e23) (w 0x1c5e17a871588ba 0x7c238cc4f70a39 0xb34236471b83ba 0x1c7e13384228e3b))) (q (q (w 0x1ad229cc53909e5 0xeec36e46b586ee 0xacc36486268dbb 0x14bc2b2472188fe) (w 0x1c9631885948e47 0x1074211819308d9 0x90c124817a8e4f 0x1439285f28e53)) (q (w 0x11442a047258566 0x1cb61e683548e57 0xe32397c18d083d 0xebc1c6473181d2) (w 0x119c20e473381d2 0x1cde233841e8e6b 0x1ce60f5853309e5 0x5ea39dc1dd041d)))) (q (q (q (w 0x96a39ec245049a 0x3fe08280ff045e 0x1c72117c59f0b39 0x5bc211818d096e) (w 0x96e10b8127083e 0x97a25bc70d0a7d 0x17bc2cec5910bba 0x2b4377459f8566)) (q (w 0x1bbe292853e8bbb 0x7d2386c4cd0675 0x93c107471d822a 0x1d0627b85188e7f) (w 0x1d0e05384d103e9 0x119415b47458672 0x119626184bd05ce 0x1d1e261818d0975))) (q (q (w 0x5ea3a4c1330429 0x3141ad474b8a6e 0x10123a7c3cd0e9b 0x13ec382475185f6) (w 0x1d4e228853e8e0b 0x123aac4c90671 0x10722cac5970b2a 0x8dc2a1459789ee)) (q (w 0x1d6602780dc8eaf 0xc6c3adc0c506b1 0x1d7e161853e8ebb 0x17bc2c8862308ad) (w 0x26c19e47618566 0x1d960a1817a8ec7 0x1d123b3c0a70dcd 0x170c0bb4769814e)))))) (q (q (q (q (q (w 0x1dae267820e8b87 0x1db619c84c90a7d 0x5ea2f9c5f30565 0x150a3b7c2470482) (w 0x1dce19b87718992 0x1dd637984eb0409 0x1dde29a83f10e61 0x7b23bcc0a703e9)) (q (w 0x11a420f4095812a 0x16442c7800483db 0xc6c138875a8b23 0x142ce858e8ef7) (w 0xe6405386ba8b1f 0x1df61f8856e8b3b 0xe643aa477f8a6a 0x1e0e06080dc8f03))) (q (q (w 0x1e161e782f70809 0x159a3c3c31b06b1 0x93c10a47898a5e 0xa0c3ae865c8f17) (w 0x774109478d84e2 0x1e461bb851c8f1f 0x1e4e1ac84d10425 0x1e4a3cac26f0845)) (q (w 0xa0c3358797818a 0x1e363c6813304e2 0x1ad23ccc0a301bd 0x150a35ac4f9008e) (w 0x1ad23cdc1f30996 0xd1235ac78d04fe 0x99c1a1426f84de 0x19241e6864e8f1b)))) (q (q (q (w 0x1e7e12b856e8f3b 0x13ca3d0c0e901e5 0x1502119c2330462 0x182a3d1c4550476) (w 0xf64364c2b30d92 0x1e7e29b879e8f4b 0x101a03cc1b900f1 0xde43a047a785f6)) (q (w 0x1eae1bc85188f53 0x1e423d6c3e50815 0xde428e479189f2 0xd6426684308f5f) (w 0x1ece03780868f63 0x11023dac4710ab5 0xd723dbc50b0832 0x177a3dcc32d07b6))) (q (q (w 0xbb424d45df8c6a 0x11e423d86ec8f77 0x1efe26684348f7b 0x156a3e0c139086d) (w 0xf9420847c38a4a 0x1f1e28587188f8b 0x1f2609982710881 0x8d23dfc7bf06b1)) (q (w 0x11bc21d423581ce 0x1f3622d854a8f97 0x1f3e33884710cdd 0x7fa3e8c03f0881) (w 0x11023e9c4d909de 0x13bc10147d58a1e 0x8bc00247d789b2 0x1f661f1835e845f))))) (q (q (q (q (w 0x129a3edc2870551 0x1c417947dd88e2 0xf4020807e8fbf 0x1f2e13887ca80ff) (w 0x106421d47e18ab6 0x18dc0e486628fc7 0x1f9e292855c8fcb 0x1d2a3f4c3790a3d)) (q (w 0x1fae2b685690916 0x1fb62a484e70849 0x1d2c0bd82570ad1 0x15ac26f856c8fdf) (w 0x1e602080788ad7 0x1fa204ac2310129 0x3341b242318b06 0x15b627e873686cb))) (q (q (w 0x7b238fc5030e3d 0x140c3ca41ed89fa 0x1e5627e87ec8e6f 0x96a0d8c1b30361) (w 0x166c00241b389f6 0x164e2c9800484b7 0x5da002c5990009 0x17040bb45998b7e)) (q (w 0x5de2e281768b37 0xaca2dfc5ef0565 0x17d415945c18be2 0x17be2fb82b28b8b) (w 0xc92159c5f90565 0x17fc19245f18bfa 0x17d630b8416864b 0x105a2fbc619082d)))) (q (q (q (w 0x18cc2db44178c2a 0x166631985988b6f 0x164a2dfc6330b7d 0x18d42cd45938c6a) (w 0x170631a85c08b37 0x16c220bc635082d 0x18c42dd45b18c62 0x179e31885e68b77)) (q (w 0x17c22fcc6310c3d 0x18c42fa45f18c62 0x17f6316862a8beb 0x122f4c62d0bd1) (w 0x18b40bb40058c5a 0x171631685c482ef 0x16b22d1c6110b45 0x18442f045ad8c22))) (q (q (w 0x17ae30885ea8bc3 0x183a2ffc6110c0d 0x184412d46078c22 0x17be30885ee84b7) (w 0x16d22ecc5db0bb1 0x176c2d445b58bb6 0x176e0ee81f28b53 0x183e09381e90405)) (q (w 0x1c92308c02503fd 0x15a230ac31f063a 0x2f42ca46178a5e 0x187e1e487068c33) (w 0x18ae17b82f90565 0x8d2316c0ad0015 0xcb4399463183ce 0x262319c53107de))))))) (q (q (q (q (q (q (w 0x7a404cc32f0196 0x1fa31ac0ad01ca 0x189422c407f81da 0xb0c19e44598bde) (w 0x1cce0f282108e0f 0xe4419b47ed817a 0xe441e484028fe3 0x14441fb86168fe7)) (q (w 0x1fde28886168feb 0x16923fcc4d10421 0x43c31b4005800a 0x1fee09c84348b4b) (w 0x1aa23fec2cf0a99 0xfbc15b47ff84fa 0x83a401c3f51003 0x4dc10948058996))) (q (q (w 0x17402b8088900f 0x202e1c783389013 0x101a406c4510949 0x30430c480f85f2) (w 0x204623884a48c33 0x8f2370c0cd0dc1 0x894409c5990b9a 0x9540bb85d4844b)) (q (w 0x14fa40bc221102b 0xd1a112c545044a 0x334380481986d2 0x206e29485428e03) (w 0x157240ec5110add 0x7f240fc19f0342 0x201440f4821843a 0xd720cec19f033a)))) (q (q (q (w 0xd82402c5130506 0x1c8a40fc32706d2 0x15cc3fb48238ae6 0x209e0dd8728904b) (w 0x2aa414c17f0a89 0xfdc3344005800a 0x20ae01b84348157 0x37a416c4830d21)) (q (w 0x10c2417c04d014a 0x20aa418c2dd05c2 0xfdc34c4035806a 0x20ce24184c29057) (w 0x1654302809f0745 0x157a41ac5f30b8a 0x15cc33148378a5a 0x1dd241cc6670cd2))) (q (q (w 0xa0c21d47758a02 0x156a41ec4831077 0x20fe1e7840505b6 0x55a3c1c04b0f05) (w 0x6044144841802e 0x15bc241858c8303 0xda436b48298ad2 0x5341094843864e)) (q (w 0x211e296855c908b 0x140412484630dbd 0xaec15f86a28493 0x212e241843c9093) (w 0x922410c24b1041 0x139c2b742498ae6 0x213e18e8336909b 0x2012428c5330aa1))))) (q (q (q (q (w 0x156a402c369064e 0x3e4041485388de 0x9c41af40838112 0xa0c15440f98176) (w 0x152e299854a90ab 0x17ba3f5c2590fd5 0x17ca42bc3cf0792 0x1fc242cc3cf0792)) (q (w 0xdac1a3431d863a 0x15c436f47f1864e 0x2176275820290b7 0x217e05d827106cd) (w 0x2a430c27d056d 0x99415548638162 0xfd41ae4265861a 0xc0c154486584fa))) (q (q (w 0x10ec0dd814890cf 0x15c13248698882 0xaa437d831684cb 0xaa401082a290d7) (w 0x21be058834890db 0x802438c2370a89 0x4e40aa46118c22 0x21d60de849890e7)) (q (w 0x216a3fbc7f70e46 0xcbc00547fd8ffa 0x21de03080f690b7 0x21e623083bb0d71) (w 0x21ee24582590acd 0x21f628485770a31 0x101243fc2eb0935 0x178431248319062)))) (q (q (q (w 0x64312c45704be 0x84a440c339030e 0x96c30c8883827e 0x10c2442c5c70b86) (w 0x20c641882db05ae 0x224035805d0015 0x4541014089810e 0x22261f6835c910f)) (q (w 0x10f241ec5111079 0x1424445c43b0d6a 0x223e22d8550911b 0x22461f482ff0821) (w 0x202449c4710f85 0xccc27940ef81de 0x225e2288420912b 0x108a3e8c03d0fa1))) (q (q (w 0x138421148998fae 0xca41a5489b89aa 0x117c096841e913b 0x228620d834a913f) (w 0x80427584f10aa2 0x229620c841e9147 0xd12453c4190b2d 0x15f428d48a984ce)) (q (w 0x142c20c888a9157 0x22be0538338915b 0xd0a458c4750ab5 0xdc428e48b3864e) (w 0x22ae27a88aa916b 0x22a23c6c3730f19 0x2cc31648a986e6 0xdfc1c283388c5b)))))) (q (q (q (q (q (w 0x13dc20c84f2916f 0xd0c01383469173 0x122c2b5402789f2 0x22ee28183468917) (w 0x22f6188836d0811 0xd2a137c0b504dd 0x10ea45fc4ff04ce 0x143c24788c184fe)) (q (w 0x7f2462c4191187 0x120c2b248c7824e 0xbfc20548c98a1e 0x144c41d48cb87c2) (w 0x13f42a4483b8832 0xf9c2b548cd88b6 0x141430748cf8912 0x1c2e281870a8c1f))) (q (q (w 0x1b5a468c1930261 0xfe42b546d78a26 0x13fc34d48d38912 0x23562d8811a8d37) (w 0x108246bc4190e3d 0xefc45f48d984ce 0x236e297887a917f 0x237628683710a31)) (q (w 0x237e286836b06c1 0x1b62470c0a70d55 0x142c28c46d986de 0x239627b887c91c7) (w 0xdac1ae804506c1 0xada022c50d064e 0xd8c1af82e9065a 0x14341b882a90df6)))) (q (q (q (w 0xd9a473c03d0086 0x160c28c48e9819a 0x107a475c50d06de 0x142c3a048ed88b6) (w 0x23c6088840c91df 0x21d62b288750ad1 0x130a479c0c50421 0x13fc36e48f583b2)) (q (w 0x1d4236ec32706d2 0xa2c1b347518216 0x23de18082aa8517 0x1b8237ec4e90df9) (w 0x5143ea48f987ea 0x1b823eac2870832 0x102a47dc3e506da 0x11c43f348fd8612))) (q (q (w 0x2406188840e91ff 0x152a481c32b068d 0x65c236454b88b6 0x241e195870a920b) (w 0x102a484c4190845 0x13f43e6490b87d2 0x243613382a28f9b 0x243e1db81110815)) (q (w 0xe32488c19508d9 0x142c45c49138752 0x1edc47388689173 0x239e20c82830a1a) (w 0x2456297824b0f99 0x245e26282eb0979 0x107246dc57311b5 0xf1420249198832))))) (q (q (q (q (w 0x247624684bc9237 0xd82459c2671165 0x107248fc32d07de 0x136c276842311a2) (w 0x24862c086e891a3 0x14bc22d85730a91 0x15d435c492389fa 0xe3c2a846b98762)) (q (w 0x6460c88130924b 0x84a41ec4191079 0x95c31849278d62 0xd84147885a8c63) (w 0x7fa147c51306be 0x12f242dc12703ce 0x153c39e8487039e 0x24ae287843a9253))) (q (q (w 0x1bb2421c5131085 0x1b3a496c25104a6 0xa4098437586ea 0x1f7e18187de8d9f) (w 0x21460bd873d10a1 0x24be05080a9045d 0xada498c3990ee5 0x24ce17f83098612)) (q (w 0x24d606286b10421 0x15240ca822b02f5 0x140c459422b8a9a 0x144419688889167) (w 0x24de0c285449113 0x6fe0df82f10931 0x126611d893703e1 0x324109803906b1)))) (q (q (q (w 0x24e61e6869e926f 0x1aea49dc3cd06ad 0x42c202493d8136 0x25061e28356927f) (w 0x1b6c1ab49438ade 0x251602780de8db7 0x7b24a3c0c50d3d 0xda43854949825a)) (q (w 0x13b438f494b864e 0x120c2878788929b 0x25460dd8440929f 0x254e2b784e906cd) (w 0x255628485790a35 0x255e29283cd0f69 0x256629283cd0ab5 0x1aea4adc0c51271))) (q (q (w 0x140c1a5495d8732 0xa1c220495f84ce 0xb2c1554961828a 0x2596241888c92c7) (w 0x223a4b3c5811199 0x97419b838f09fa 0x203e1cb880e911f 0x25a611b809b03ed)) (q (w 0xd2a4b5c3bf0a99 0x14bc4b5496d89d2 0x7360e687b292d7 0xe8a174c2e90825) (w 0xe643cd47b3857a 0xc9c27f88188f37 0x24124b7c3bf1033 0x13e43f842d185a2)))))))) (q (q (q (q (q (q (q (w 0x237e19388de8fe3 0x22ca482c573129d 0x140c3c648b386d2 0x1b6628686d88f1b) (w 0x152a465c36d1195 0x15cc48a454b89fa 0x216e282885a922b 0x14823fec52f0ff9)) (q (w 0x14443fb45219072 0x22608780888fef 0x110a414c50f1051 0x1ff221fc43f09c2) (w 0xe7442444438ae2 0xe441cb82b28ffb 0x1dd427488a09093 0x92c1df854d0a9e))) (q (q (w 0xf9c2b248a1816e 0x253e26b84d5091e 0x13124b8c5750e45 0x236c3f7497383ae) (w 0xf3433485090492 0x15f43744249878a 0x237432e48db8496 0x251a46ec57d09ea)) (q (w 0xefc32d88dd0492 0x15f446d83b90cbe 0xc8c05f83588493 0x884111820e91b7) (w 0x1dae3b5843292eb 0x36a4bbc1a1033e 0x2fc1ab4979818a 0x170430583d692f7)))) (q (q (q (w 0x218e05c88628c17 0x25f6288832d06cd 0x25fe06381e50425 0x26061ce875f066d) (w 0x15ba4c1c17d0239 0xba420649858922 0x14441f1836685d3 0xc3c1db840e930f)) (q (w 0xe041c284009313 0x22c626488b09317 0xa3a192c3850649 0x2600483e50196) (w 0xe1628982830f71 0x14ae29583d10ab5 0x9ea357c6af0ab9 0xf4c37645ed8bda))) (q (q (w 0x13b41a547b987a2 0xaf4201498d89b2 0x15f4366498f880a 0x16f40a046cd8a1a) (w 0x1714302499184b6 0x19ea3d9c7b31327 0x62425f499591ae 0x16442d049978326)) (q (w 0x142c349405180a2 0x133c21945a18a12 0x266e09c89998426 0x267609e82530e75) (w 0x267e2df8601073d 0x1bb43f381a70e75 0x8e41ce8395125a 0x77447949a18476))))) (q (q (q (q (w 0x268e1cc833891e7 0x1b9a4d2c3cd040d 0x179c13d49a78136 0x4e410749a98be6) (w 0x29c06d49ab83ba 0x108412e833c935b 0x143427b88b4935f 0x26c622a86ec916b)) (q (w 0x3144d9c1390f1d 0x26de09c8158936b 0x176a4dcc5590429 0x143c2b349bb8472) (w 0x26f6138843e8acf 0x5624dfc0c5124d 0x8bc2f649c1809e 0x107c367841c8bdb))) (q (q (w 0x270e19184d28d9f 0x1d6a4e2c5f509a5 0xcda3fcc0c50ff2 0xc5425d49c7871e) (w 0x9dc06487be9393 0x149c1ca853e8f7f 0x135427281fe9397 0x273e2e4862e939b)) (q (w 0xcda4e8c5250a81 0xe4c3de49d38636 0x275e08a81f693ab 0x22124ecc3cd0801) (w 0x170a4edc0a3013a 0x9409849dd8c32 0x278604e872493bf 0x156a0efc1df03e1)))) (q (q (q (w 0x188a23cc3cf08f2 0x186406c46238b32 0x1eb61b687ac93c7 0xb5e16b88b106a9) (w 0x1652027c04f05f9 0x22ca17ec5c3026e 0x94442349e5877e 0x27a609c892693cf)) (q (w 0x100c20283930c55 0x27b6061822e93d7 0x8e42a049ef817e 0x4543b349f18a52) (w 0x171430283a093e7 0xcc01887928b8b 0x89c0714605818a 0x89e2cd85b881c7))) (q (q (w 0x12923c9c2bd0959 0x27d6229853f057a 0x2602113c2270281 0x131c21949f78636) (w 0x8fa4fcc4710f6a 0x5b24fdc5990b9a 0x3242ca416d8266 0x235646a85c293fb)) (q (w 0x150a3dfc13f0f7d 0x30c06d49ff8732 0xe40ac4a018096 0xb6425540338066) (w 0x6c0ad4a0385c2 0x281e2ba8616940b 0x27bc117827706b1 0x97c1bf884e9413)))))) (q (q (q (q (q (w 0x134a505c5e30566 0xb7c3e143838706 0x283e1e98355141b 0xd621d0c2b10741) (w 0xce4f7822f0066 0x28461ca85270a85 0x284e1d483b7056d 0xf2c06c89ef1091)) (q (w 0x285618d833907fe 0x55a50bc04b01b5 0x30c02583590072 0x286e2e882549433) (w 0x22600580530111 0x156a05fc0bf0b1d 0x167a50ec5510a46 0xd6406d82dd009a))) (q (q (w 0xcec45b82c1018a 0x287e4a3831b0672 0xcc11789831431 0x6c404440338b6a) (w 0x2c0bd82b70626 0x79c0f480e900ce 0x3cc07b812f025a 0x92c08888210402)) (q (w 0x6c632f86670a0a 0xe3c04d82b9073a 0xacc50f8515043a 0x314019835905ba) (w 0x7bc50f80a5013e 0x21244a3837f0636 0x287c052809f0066 0x3141ac82dd03de)))) (q (q (q (w 0x282a2dac9470636 0x6c2410c3d7055e 0xb0c37786670772 0x14541e882b30572) (w 0x145410e88210cbe 0x251c1ac82dd0136 0x27c06280330c26 0xcdc0f78a1f014a)) (q (w 0x101a0d8c31b0b6a 0x260c0ab482181ae 0x17b42d98139136e 0x76c4434a0b84b6) (w 0x87450589371432 0x141415982bb1042 0xcc1ac82dd0136 0x287c052809f018a))) (q (q (w 0xc6c2da833703de 0x14540d88947078e 0x55c4c181588067 0x16d6160858e8363) (w 0x36c16e80130b3d 0x4c06f482186b2 0xcec19c8a1507fe 0x31441048878636)) (q (w 0xcec1608947116e 0x19124c1c31b0672 0x132c4c040338066 0x280405f88209417) (w 0xce419d82c1116e 0xaca05fc9470636 0xf441e9852513ee 0xcc05386509043))))) (q (q (q (q (w 0x1344bc40bf817e 0x238205fc0bf014a 0x29c4c148e187fe 0xcc05f86431403) (w 0x124412c87888067 0x4c50246438a1e 0x210600788408f13 0x2816007801702b5)) (q (w 0x20da50ac1190dcd 0x45c2134a1984a2 0x8842af442783ba 0x10644954a1f8a5a) (w 0x16d419d4a218906 0x7142e145b58672 0xe542f94a23838e 0x116c2104a25873a))) (q (q (w 0x28a61dc865e944f 0xe820efc23903bd 0x2a450a43a1855a 0x1a60d480688153) (w 0x1a1a0d4c4cb0a7d 0x1e522b9c5750ae6 0x116c374823713ae 0x1e5608889008dd3)) (q (w 0x1e4a480c5810cbd 0x6423c9c5c5058a 0xdfc3c940238046 0x15d432f41919406) (w 0x31c04747938cd2 0x275e2418566811f 0x212e28784191095 0x1072501c0190b3d)))) (q (q (q (w 0x12444b84a1589ce 0x31c3994a2b8a1e 0x28b6237843e8e67 0x15aa517c13904f5) (w 0x10d423784cf0e7e 0x212a518c1390f82 0x17ac13d4a338266 0x82610484d2946b)) (q (w 0x97a51bc2dd0c15 0x2fa51cc5d10bbe 0x224415b40bf8296 0x22be45786509477) (w 0x24bc51ec1dd126d 0x290644b84a6947f 0x290e091845f083d 0x2916091845f0841))) (q (q (w 0x13bc22888710409 0xcdc12e84230842 0x191409386670136 0xc6c4578505017e) (w 0x92c46346bb8d76 0x97402482a690e3 0xc6c19b875b04e2 0x18dc02d82a6918f)) (q (w 0x9c446380dd0216 0x31419b875b04ba 0xd3c19a83fb06f6 0xc6c05f86450a2a) (w 0x1e4c384865e86f7 0x14bc18d88af06f6 0x1fba1bdc6bb0cd2 0x96424546bb90f6))))))) (q (q (q (q (q (q (w 0x22be23486de8917 0x28fa371c4d50dc5 0x17401548c78636 0x291e26581f0947f) (w 0x292618d82dd0eb5 0x150a525c42d0281 0x49c44c4a47948e 0x143c12c89849133)) (q (w 0x3743028834930b 0xe641bf80c5014a 0xdec1e5839707fe 0x29243054835910e) (w 0x199c1bd839d06fe 0x27c5048480910f 0xcec2fe81a1014a 0x183430984a50322))) (q (q (w 0x17141eb82bd0582 0x15cc3ae845105ba 0xc6c12586f30aa2 0x20d41bd837f071e) (w 0x221c280852f0a76 0x49c4844191906a 0x182a15ec5050343 0xdec1bf8399073a)) (q (w 0x1942240c75d05ba 0x7540bd41918322 0x17160b48573839e 0x165439980e3011d) (w 0x231c0fa833b0036 0x16a418d8a3d03ba 0x644470837a811f 0x17c073817a81c7)))) (q (q (q (w 0x16a639e80f701e6 0xb04309892f0675 0x17f61bf860b07ae 0xe84304808f0c05) (w 0xc6c51e837f0bfa 0x6441bd848101c6 0x38e2d7811a811f 0xcea0c8ca4b09a5)) (q (w 0x23c334437b8582 0xe860858636811f 0xada047c08f128d 0xfe415b4481875e) (w 0xada301c3f10bfb 0xb2c152460d88ce 0x221e0d18140906b 0x1caa463c95b011d))) (q (q (w 0x1064102841f046e 0x19840ed8505024e 0x2941178a09126e 0xc6c4c1809b013e) (w 0x194404788210a4a 0x21c4333472b8066 0x42435548218136 0x1cac410898290e3)) (q (w 0x21a410c6510066 0x47c0b08067060e 0x155c129819080cf 0x19a0b0c2110426) (w 0x5840ed82050d7e 0x16e415c82b700ea 0xb411785930566 0x93c08240678016))))) (q (q (q (q (w 0x5ec0ed80770422 0x18c0678205056e 0x19c003812500ca 0x3cc07380e901ca) (w 0x92c514811101ee 0x26c04f80a50a02 0x1d744c1865f0cce 0x2fc18d834f018a)) (q (w 0x23c1e983d1078a 0xcc39588210ca2 0x16f2003c947118e 0x8ba019c141146a) (w 0x1572031c09f014a 0x5140b5406588ee 0x1d6182840e80cf 0x160433340cf8b02))) (q (q (w 0x116c27e8a1481cf 0x60c08d40f3919a 0x9ea183c1f30323 0x155c2f584d3085a) (w 0x58410982110b7a 0x2fc3ae83d306a6 0xc6c51e81dd011e 0xaa003c947000e)) (q (w 0x40a015c42105a2 0x121c21e408f837e 0x5ec3a58630817f 0x33e1f480ce82c3) (w 0x5ea318c0070cc9 0x1ca442d87d303da 0x49c0b5816f035e 0x1cae01c85ec8d7f)))) (q (q (q (w 0x19a410c50b0a39 0x47c0bd406780aa 0x1dbc10081fd03ce 0x107c131891090b7) (w 0x13844e68423118f 0x49c27d87af0462 0x1f5c14f81b28463 0x13ec28e81271132)) (q (w 0x114c4d841b38e0a 0x80c27281b28f5f 0x199a0d9c12709f6 0x197c49e82038732) (w 0x6ce31882310366 0x183a118c57f0fd1 0x15402c800b015a 0x6ce32881b30d7e))) (q (q (w 0x15ba307c1a70ab9 0x85c3324495892a 0x14620d9c0070366 0x1fba28cc5090af2) (w 0x6cc32846bf8fd6 0x123c28789708367 0x117413184208fd3 0x5ec3b280be8fd7)) (q (w 0xe9c1da82b69133 0xaac1738290876b 0x6fc2b74291854e 0x1cbc0b441bf820a) (w 0xb74395472f8246 0xc6c1ac869f0426 0x238609982128e57 0x24be1ce83950dd9)))))) (q (q (q (q (q (w 0x16bc08d801b0675 0x68c40b493d8b32 0x23cc504c2131363 0x115e3118456942b) (w 0xa92311c10b0f4d 0x24f23d3c04904e2 0x1d9c47982130346 0x31435382390476)) (q (w 0x29c0a5831b03ba 0x1c9249ec6670366 0x28b2392c27704e6 0x1c40434a2984e2) (w 0x1cf42b9891c945b 0x15cc48b4245848a 0x91622d82450a96 0x88448bc18313f5))) (q (q (w 0x18c4361893c923b 0x14ec1e686c6946b 0x251c51a8631127a 0x24f639e854c8c63) (w 0x25604a80e51129 0x120244ac24f11e5 0x22542b44a358782 0x14bc284869f078a)) (q (w 0x225449d8668912b 0x103249dc31b018a 0x1a7c1e2880b10e2 0x197c053831b06f2) (w 0x314318893b1017 0x46421341b38366 0xbbc17880fe884f 0x8b427940ff8926)))) (q (q (q (w 0x5ec1c383890ad2 0x110c2a68469056e 0x142429784f50dbe 0x42c3ac422d8e7a) (w 0x1b7e085894489e7 0x84c3b3814d01b5 0x1d6605380c503ba 0x1e3a44ac0c51129)) (q (w 0x1d64322493b818a 0x1ed433047598366 0x123c248822c928b 0x197a116c419115a) (w 0x13d449c8a498f56 0x22bc3f74a4b818a 0x22be30b82590e52 0x22bc526c3c5128d))) (q (q (w 0x19a43ac865109ea 0x24e436347599496 0x3143ac86c30a76 0x142449c86688eb3) (w 0x1942457c759018a 0x1b0c32f893b0e12 0x142c3308139115e 0x6cc322875909be)) (q (w 0x1c1444a86508367 0x198c12482188e0b 0x1c143228249888e 0x19a428d822d0cc2) (w 0x13d429d895b0d8e 0x53c3b3422d8366 0x1b0c524451b9276 0x922116c4f5045a))))) (q (q (q (q (w 0x24e440542498296 0x92432282170ca2 0x142433481b30a2e 0x8b4062850b0cc2) (w 0x8c449c865e8367 0x142433480c50366 0x6bc21f41b3845a 0x9ac0978422845b)) (q (w 0x92627e88ec8463 0x242228bc4910879 0x16d2361c26b0252 0x146c003470583c2) (w 0x1d9c0c886a68a37 0x1c2650086508323 0x145a083c0bb020d 0x145e287817b0eca))) (q (q (w 0x12ea39ac2630e69 0x5ec15b84870602 0x116c3e6854b0a62 0x12f4149822c8a97) (w 0x152c39484870976 0x10644a4841d04c6 0x116c28084490cc2 0x209c14e85c4845b)) (q (w 0x90c0e784bd098a 0x107c27387cd0e52 0x8b43228127144e 0x6cc332800708b6) (w 0x10f2116c7090a02 0xadc0bd87650926 0x90e26f85310a66 0x68412e89c70a99)))) (q (q (q (w 0x15b40f682430a02 0x19841258419024e 0x198c22584450c8a 0x1c18d8709045a) (w 0x1f82116c1b30cca 0x223c39684df0a46 0x24041e6831b0496 0x107429d822d1072)) (q (w 0x1064225866308b6 0x199400384490cc2 0x90e38485010366 0x127441c895b1201) (w 0x1caa14ec53b045a 0x29410281db83b6 0x31437f809b013e 0x68420f825d0a8e))) (q (q (w 0x111433081270832 0x90c322829d0cc6 0x1c11687090a02 0x5ea0d0c1b30cca) (w 0x95c0bd41b388c6 0x90e24288c0845b 0x107c14d81890989 0x15420c4c5970d9e)) (q (w 0x28a214ec531075e 0x95c36843af8266 0x65e0cb80f084af 0x1eaa231c3030101) (w 0x45c0f844878a16 0x151e21381f08977 0x129a2a5c04b01b9 0x63c212456d830e))))))))) (q (q (q (q (q (q (q (q (w 0xc3403082d28b8b 0x1b4623382630782 0x25e04b838b0665 0xe12199c4f50885) (w 0xfb44be438586da 0x110e28288a08717 0x1f72118c5050461 0x11244db4709888a)) (q (w 0x5863b781608e53 0x25da07fc48f01fd 0xb6416b472d827a 0x62627b818885af) (w 0x1776280824b0bb9 0x7f428083bf1145 0x22aa3acc24b016e 0x15fc24347658a16))) (q (q (w 0x28ac115448789ea 0x14cc0d947ab8c2e 0x6ce39e854d0a9e 0x26a204ac0e90129) (w 0x123c3ef47dd826e 0x4640fa47e187f2 0xa1c0a387b69017 0x209e13582a6828f)) (q (w 0x223e06e80490549 0x12561fc82590929 0x17c231c07108c5 0x103e088840e912b) (w 0x1b4a450c57d11c5 0x192a369c4f50a12 0x242a325c4450892 0x63c36748a385fe)))) (q (q (q (w 0x145a0c7c419114a 0x24a2232c57308ca 0x15ce2c0845b0772 0x1b3e27384d90a99) (w 0x19b2455c2df1351 0x116c0c44487890e 0x62620c88a10afa 0x63e22d818f1241)) (q (w 0xeee1d583bb056d 0x1cda457c11511ad 0x23b620c88c18252 0x143c2ba83eb0f55) (w 0x26f43fc43eb8a5e 0x1d2406286af08de 0xc8c4c84749818a 0x60c11082268f57))) (q (q (w 0x25e42ed81a30c0a 0x77437388f30426 0xebc36d490b818a 0x24a63a78927075f) (w 0x77437388451215 0x10a44bc8651018a 0xd5c12987aa908b 0x1eae0628935124e)) (q (w 0x24a61e680c51251 0xd6a3c8c50b0f21 0x32410989398072 0x13fc1df893c9277) (w 0x22a2321c643127b 0x9b415b49498762 0x37402585ec84db 0x25de1ad86db05be))))) (q (q (q (q (w 0x197a061c0c30a95 0x1d3c37a854b86e6 0x264449b80390632 0x23cc10982530cb6) (w 0x25f60ee80c50342 0xefc29883290e61 0x35c2ac8976936f 0x288c0c3815b094e)) (q (w 0x96c2ca81f10b8e 0x198c09b844b084e 0x23cc109825304a2 0x774062809b12fa) (w 0x10a4332809d0146 0x24a42b9865e894f 0x13fc0c7865e8ae7 0x196c2b98929077e))) (q (q (w 0x211432884a70342 0x249c49c87aa831f 0xddc45044a7818a 0x9a4195800a8ae7) (w 0xaa41558347050e 0x1f4400547ab86ee 0xd1401084ed0656 0x142c1bb87ab068e)) (q (w 0xadc249887e8043 0x13b419482610876 0x8437a83450526 0x13d428a86c5077e) (w 0x155404d81a10a16 0x13d42b98845031e 0x121c0c74021831e 0x8649480210342)))) (q (q (q (w 0x190a0c7c2eb056d 0x252432f44878a5e 0xfaa2b9c8450136 0x19dc33683b909fa) (w 0xfae01081a10ae6 0x26422b9c0210cd1 0xc641098a3d0346 0x10a445f81dd11e6)) (q (w 0x28c04d80c50296 0x18140284643813a 0xc64130834a8f57 0x12444c289430c06) (w 0x93c31b85a50b52 0x191406288f309e6 0x14bc27f809b0c86 0x21141f583bf0a1e))) (q (q (w 0x11ac0bd43eb8ae6 0x68432d4235846a 0x6841f5865a88d7 0xadc194895e87d7) (w 0x263420e4573918a 0x15cc27687348c87 0x211404d83bf117e 0x19640d086eb0ca6)) (q (w 0xd5a010c3eb0042 0x194e1e885738642 0x16a2375c32312f5 0x4d439d45a9821e) (w 0x1ac040484584a6 0x63e163818e917f 0x2292064c0c9100d 0xca41a142c789fa)))))) (q (q (q (q (q (w 0x24f2403c4ff0756 0x14bc43c86030916 0x13ce06284f290f3 0x9b23e6c4e70f99) (w 0x91446680f30a62 0x91624888ac81e7 0x13fc1a5809b0dd1 0x10944ef834a8dd3)) (q (w 0x24e61ee88c8918b 0xaa249ec3f90915 0x16ec31449438602 0x3ce1d880f28c53) (w 0x185a3cbc1390f2d 0xd2c27183191282 0x23cc2ed824f0136 0x10221a5c0c509fe))) (q (q (w 0x183217fc37305fe 0x1fa2306c6b907ce 0x9442e3461787ce 0x234c49e822c8d73) (w 0x1bac1288546845b 0x1ba22a3c1dd0192 0x1ba646684e904ce 0x1ba637484430ca1)) (q (w 0x7c40648837084d 0x151e0ee86eb0a8e 0x5ea374c3bf0dd1 0x121c33041d183a2) (w 0x92e1258650890f 0x19a412589b5090d 0x13fc4b544878c8a 0x110c32c4487890e)))) (q (q (q (w 0x121e24386688fd3 0x191411b83cd0a8d 0x27e22a3c24b090e 0x148c4a248378272) (w 0xefc221854d0042 0x151c33183cd09fe 0x121e32f86e9090e 0xd5a2a3c4711335)) (q (w 0xbdc3d98321018a 0x14ec4c78403080a 0x264c1d146e98342 0x1ece02689ee8747) (w 0x11fa469c6eb13d9 0x1a9423fc55b0356 0xdc4d4493d8992 0x19824a0c35506ae))) (q (q (w 0x1d640108651136a 0x251628a8645043a 0xd4e1388353111d 0x27f2447c329056d) (w 0xefc2904949818e 0x12741e681a10a76 0x20e443c86628a43 0x5b243cc5550a76)) (q (w 0x31406e82130092 0xb1425681c30436 0x68429d84070746 0x2743d5416d8a2a) (w 0x31406c80dd0146 0xf2c1e3816d05f6 0x7bc4a2814b0dd2 0xe8a0b6c87903ba))))) (q (q (q (q (w 0x10bc13984a5058a 0x68429d84010cc2 0x95411085da8747 0x26a439285d90146) (w 0xe8c17b82f90c56 0x1bac1ad83570642 0x7bc01085551276 0x31410981a310f2)) (q (w 0x8ba1d1c8f303ba 0x176c256c0a3013a 0x17662ec82550442 0x20408180ed0b51) (w 0xadc1818071039a 0x16c2ec82b30572 0x18dc3df83bf136e 0xf141e583c70cc2))) (q (q (w 0x84c12781a30746 0x42408580c511e6 0x7bc0ee802102da 0x1c0a040c555128a) (w 0x92c32883bf016e 0x28b2040c9450102 0xf3433440ed8606 0x17b4051890a82db)) (q (w 0x73601c82df085e 0x52c0e686db0cd1 0x3141ad86eb128a 0x14ec41c87e8839b) (w 0x24f431481408747 0xe8c36d82df085e 0xd5c4a2814b039a 0xb7e062835b0072)))) (q (q (q (w 0xca1d1c5eb0b79 0xb7c33488b10f6a 0xd5c0d180390992 0x52c49a892706b6) (w 0x5b40628081128a 0x99c15240338102 0x13341a884308103 0xa9609388d682db)) (q (w 0x21e406281cd124d 0x198422286630a42 0x73601980210ca2 0x25140938267144d) (w 0x111433142df839a 0x251415283518cc2 0xce16f81cd0066 0x736493842b06b5))) (q (q (w 0x13fc4c689690aa1 0x4541df82a589ce 0xa9608a82a485bf 0x99c51382df0839) (w 0xcc27f865508b6 0x116c133864285bf 0xb7c1df80b709fe 0x10c62e288c485bf)) (q (w 0x10c41368111019d 0x259c27384e90a62 0xec427f845b1242 0xb7c2c0844305be) (w 0x17ec027815a85bf 0xb5c22c85c1030a 0x14ac38484ab057e 0x3142a3404f88e2))))))) (q (q (q (q (q (q (w 0x1dda0adc0330f26 0x56c24342d78652 0xb7c32580330d0e 0xf1441b415b8c8a) (w 0x129417a84090863 0xbfc15b444388e2 0xdcc13388070c1a 0x13a427f854908ce)) (q (w 0x19a217fc3b10f1a 0x114433182ff0886 0xdcc32584ff0a92 0xbfe1d8878d09d2) (w 0xc4c08984310815 0x198c02781c90c6e 0xcc29d82ff0f26 0x56c1d883730c96))) (q (q (w 0x13e33082df0c8a 0x56e35785570411 0x13fc36582370695 0x826019865f0762) (w 0xada0bec17d0e11 0x10da16fc3010616 0x3ca17fc7b1041a 0x25343c640f38b02)) (q (w 0xcc32f434b824e 0x19a413382088863 0x198a104c0330f26 0x5b40ad444381e6) (w 0x11c417f86db085a 0x77447982130886 0x56e2188209018a 0xd6a0b6c34b0ca1)))) (q (q (q (w 0x3143fc87b10ab2 0xec40ad816c8413 0x3cc1a8804f0862 0xada027c04f0862) (w 0x228c40384ed0e6a 0x4441b982670f1a 0xcc34283b109fe 0x138c4b04033809e)) (q (w 0x106c102404f89da 0x86010803281e7 0x2c49982870545 0xdcc45488070162) (w 0x8409784310762 0x8601988d704ce 0xd72019c57d0cc9 0x14620adc3e306da))) (q (q (w 0x12143f1416d86de 0xd2e26d835c85ff 0xbf220dc45f0261 0x186410942fd826a) (w 0x77404e80a305fa 0x10ec02381488863 0x15d43fb4443887a 0xe9e1d388f088b3)) (q (w 0xd72243c0210cb9 0xf861f0836d04fa 0xe9a252c51112e1 0x13541a543a787b6) (w 0x56e288815a8697 0xf0e29a852f0785 0x36216bc3ad05ad 0x281a27fc0dd001e))))) (q (q (q (q (w 0x162a290c51107c6 0x153e2a785510a5e 0x212a2abc50b0fc5 0xbfa023ca21008e) (w 0x12ea2d4c51304fe 0x60c0aa44bb8476 0xbc009861482ab 0x36406f833d0672)) (q (w 0x1394278835c805f 0x16f6003865c86bb 0x17160d080210cd9 0x267a163c45b058d) (w 0x1b241ea45d9858a 0x12961f184a487ab 0xce22f6c3b711f9 0x28605085fb863e))) (q (q (w 0xe7a306c447106d 0x10c42e145ff8bfe 0x190e053890a8c53 0x192e1d983270f19) (w 0x96a32ac4530a7d 0x126a357c09f014a 0x1b26220843b0376 0x1c9a365c05f01e1)) (q (w 0x142c43446e989ee 0x1e4e1bb83428e13 0x14d429b84651255 0x15ec464848309ce) (w 0x14de283889c88cb 0x164a388c7110e4d 0xf7418447ab813a 0x15e420682e90826)))) (q (q (q (w 0x14c45f42e986f2 0x10361cc86988613 0x10723d8c39b080d 0x138c3c647e388ba) (w 0x1fde1de83428fd3 0xbb617682ef06bd 0x21ba1ecc3d90801 0xbf23fcc32b0a0e)) (q (w 0xb744d448078472 0x21be5048210906f 0x21e618285830811 0x9b244ec4f71211) (w 0x12d415548a387de 0x23261d68346918b 0x141c19580b1068d 0x10642d0888a8163))) (q (q (w 0x20ce2bd88328b43 0x3144df87c906b5 0x222e23a892e8f93 0x27a207dc0fb0821) (w 0x1fa41ba4411879a 0x2a1bac57f0762 0x1fa606683b18196 0xc3c15b428f851e)) (q (w 0x238c26c8964861f 0x9f4141887491fb 0xf8c0b6834b09ae 0x5b6286836d0af2) (w 0x8ca3f1c2630fc5 0x14243d44097812e 0x24260f182fc8467 0x270243ec37110f9)))))) (q (q (q (q (q (w 0x94c40941c98392 0xfd4451492184a2 0x1f0c3e583549147 0x1f2e22e891886ab) (w 0x134418f82fd0425 0x23e047856e863f 0xbac17386ad0d51 0x1aa622f891885cf)) (q (w 0x220a44bc8970a89 0xaec5014035806a 0x2542441c3370672 0x126c28982830832) (w 0xf8c22c4497892e 0x126e17687de88b3 0x23d2411c5111045 0xfcc41148f5862a))) (q (q (w 0x11fc2af48238912 0x29430a833688ff 0xcac057895e9257 0x1541408080925f) (w 0x200c13087f68103 0xa141b1835f09aa 0xd8e066832706d2 0xd8c3fbc0b50d65)) (q (w 0x24400543639296 0x1cc2022c04511be 0x18642f94091875a 0x1ae03580848e63) (w 0x1e4a042c53510e9 0x6f4391479389f2 0x6f629785690456 0xdac01380450fe1)))) (q (q (q (w 0x3341454027864e 0x110414b889c808b 0x142c20c815f02c6 0x8ae05187aa82bf) (w 0x1e6405180110dcd 0xa5e18683088517 0x11fc50f81ab139d 0x14941e8852b040e)) (q (w 0x14e6198853888ff 0x4b420f81950409 0x141444f47238a0a 0x1eae39b800a8f33) (w 0x1eae3d5812f0015 0x229a011c02305a5 0x1f441438263106a 0x1aa2169c4190a16))) (q (q (w 0xaaa354c50304ce 0xe8c44347f18616 0x7a400543a384f6 0x7f4282812f0402) (w 0x8444438212906b 0x227e495833c910f 0xbcc02081b90291 0x13d44504041887e)) (q (w 0x168621485a08373 0x1cd2450c57711f9 0xddc486473589fa 0xb9e1f982e691bf) (w 0xe8a048c3290121 0x13d40c440398072 0xe8e22487c08313 0x2a1f9c4470a8d))))) (q (q (q (q (w 0x242a2a3c7d50d86 0x77410986e7029e 0x53e0628007014e 0x1c331844b0c89) (w 0x76e0ed87228fab 0x1c1a88429029d 0x27c0ed846c8e47 0x107c131809b014a)) (q (w 0x141409382bd1306 0x1f5421484190ca2 0x1c1a881a10e46 0x289433341db818a) (w 0x6843c38275066e 0x29403189ef0636 0x52c22685f90c42 0x1c0ed8429093a))) (q (q (w 0x97437f82bd04ba 0xf4c2e040a5857a 0x53e0a7865884eb 0x251c4fb83d104e9) (w 0x9d60d086570a4a 0x119413883c50e99 0x294214814f1442 0x190c13a414f83b6)) (q (w 0x113430e80a5029e 0x1c0ed849d0296 0x8c3f540a58852 0x280c19c402388ba) (w 0x1e540ed414f866e 0x134c0ee865084eb 0x14942148a250bea 0x2462232c31b066e)))) (q (q (q (w 0x250426a89cb08a2 0x283c20c842906aa 0x106c48c43558636 0x54a20dc4d51136) (w 0x66c09985c902fe 0x2744221843d0446 0x1f9a0cdc451095e 0x4c44cb846f0416)) (q (w 0x1e1c20d819b0842 0x9d422684d31352 0x34000801b0026 0x167c1c7861b0bea) (w 0x53c2df82b30be6 0x9741aa83c507a2 0xc4424e800708ca 0x29420c842903b6))) (q (q (w 0xc6c507852513ee 0x193428d86568337 0x66e05281a10336 0xfa4020c27f0081) (w 0x1f2a105c311090a 0xf7c207427584c6 0x76c18883558752 0x29410582b701ce)) (q (w 0x76c0cd850504ea 0x21a426f80ea81cf 0x9c44d4802d0016 0xc6c4a3875b078a) (w 0x14944fb837d0852 0x53c1c7831b141e 0x14944fb8a0f06fa 0x121402043d18636)))))))) (q (q (q (q (q (q (q (w 0xc444a083c5056e 0x14944fb842903b6 0x11fa020c31b141e 0x10450889cb030e) (w 0x9d40738a0f07a2 0xc6c0cd85050462 0x106421481db093a 0x22044274041814a)) (q (w 0xabc1ca8a111396 0x82c15b40e78636 0x110a0cdc0a503b6 0x82e25f843d035e) (w 0x9d428283b70045 0x76c188819b04c6 0x14d449c4023814a 0x24dc03140a58af6))) (q (q (w 0x260430983390996 0xb7430583d7073a 0xc6c1fd89470f0e 0x29406281a10d32) (w 0x76c020802306fa 0x1060d086668047 0xacc4c1827700c5 0x282c10940a58cc2)) (q (w 0x1c330842b014a 0x3143c382dd0636 0x112432240a5928e 0x8c052419b8cc2) (w 0x76c24e804101ce 0x2960a5819a8047 0x10f20a7c9f7029d 0x143c273874b035e)))) (q (q (q (w 0x27440c2871a83b7 0xe7c37742778476 0xabe2df86010f5e 0xdf6293837f0a85) (w 0x196c1bfc0230cb9 0x9ac21143b78cca 0x88c110821087a3 0x144c20c86d48447)) (q (w 0x1c9c14682fe87af 0xb3c194800b056e 0x10641a283490ff2 0xa5e0308296851b) (w 0x82a167c0af1205 0x144c21d81270526 0x141448c88a50832 0x1d6c41b83568417))) (q (q (w 0x10ac39542ff818a 0x103e10b882087d3 0x106e0d080210cdd 0x1f0a21ec2dd1419) (w 0x8ca16dc2db05b2 0x7ec46b42338af2 0x11962f68860889b 0x1e3223fc0e91225)) (q (w 0x18fa1d2c329074a 0x10bc36d44bf8216 0x31410483cd0a37 0x1e1c21580388413) (w 0x1c063897f0e66 0x31e06284108073 0x23e29a80e9011d 0x104629a83f10ad1))))) (q (q (q (q (w 0x584316811f00cd 0x135c42e406790b6 0x149e1cd853e8857 0x16fe06c87b301bd) (w 0xf1c159862b0f61 0x252a159c9eb0796 0x75c0e845c18fee 0x75e27b88ea83a3)) (q (w 0xa8c0b182cb0841 0x1c7a0b1c2630df6 0x17e627688d1003e 0x25ca300c39913a5) (w 0x10e42b7460b88be 0x14bc2c6443986ce 0x137626e85508c27 0xe6c20082bf0a7d))) (q (q (w 0x84c42f84348c37 0x18862688319099a 0x7360e68209124d 0x1192042c2b50109) (w 0x26e44df420986da 0xf9c03a42b5818a 0x1196482867a80eb 0xada31fc2c10ebd)) (q (w 0x121f3c3dd07ce 0x10fc34840059082 0x9c4099813908de 0x3143a789bf0db6) (w 0x195e20c87988c87 0x24b232cc3ad0f41 0x2422352c6a51162 0x257433346d583ca)))) (q (q (q (w 0x1bfe05386fb8342 0x1e6a05ac0b50d81 0x120c2d046c1814e 0x1b9c06981568b43) (w 0x94405e80c1084e 0x109e09c873b1366 0x11fa391c8fb0015 0x139404c43df87be)) (q (w 0x32c05780e5103e 0x135443286f88133 0x26400580b504de 0x2661b483270dc2) (w 0x11ec09e872d0359 0x186205ac253034a 0x6740d6447f8516 0x94c0d2847b027a))) (q (q (w 0x3ae07586f0833b 0x69608a8451135d 0x1a541cc86e70eda 0x28c4dd8254835b) (w 0x186c2f787250bae 0xd6c264832104e6 0x4f447983570dd6 0x9ce0ee80c50426)) (q (w 0x245a190c2391035 0x84c10882230346 0x19c405381ac88f7 0x13561618624835b) (w 0x1db419e801b0c49 0x11e437644e58dce 0xa041514479833a 0x46431f86248bdf)))))) (q (q (q (q (q (w 0x189629f8745067a 0x19da0f0c1e11385 0x22f2338c6830046 0x8c33743db87b6) (w 0x11f43e146ed8cf6 0x6140fb447d879e 0x1cce11d89d10e57 0x19ea3a2c86106cd)) (q (w 0x171433c441b8836 0x1d2e1cd89d48b8b 0x1a8420f8195032d 0x7ec14688a6832b) (w 0x142c46b82670462 0x65e3e3841909ee 0x25620fdc0a313c1 0x14e415b428d88de))) (q (q (w 0xcc619888b88a73 0xdbc1d346a18a6a 0xe2445c43a78afe 0x9bc167800a8713) (w 0x8be11782b28e9b 0x12162428289087d 0x21fa3afc6ff0d19 0x6ec01e82a90966)) (q (w 0xf620c87b70e12 0x8620ddc4fb081d 0x1f1a05cc3450172 0xf1c2b9440f8432) (w 0xc9c1b58342878f 0x914033457389f2 0x167432884fb042e 0x145436281a10cce)))) (q (q (q (w 0x238421f40678cd2 0xef415b827f091e 0x1ddc0c74245875a 0xaa421f804f0686) (w 0x1d341438055028a 0x196c27c80c5048a 0x199c32881dd0b3a 0x19a403386d30376)) (q (w 0x10fc0c782a880cf 0x1540a28245854e 0xf23a6c74d050e 0x106428584430f76) (w 0x1b5410a444391de 0x8ec40342118422 0xddc0cb46d583e2 0x1dde19488c8832f))) (q (q (w 0x1f6a3c6c27f0fc1 0x168433447958fa2 0x1e6e20c87348b43 0xcc23d0c1bb11cd) (w 0xadc005853103d2 0x110c39a81470926 0x6ec20c88ad0462 0x40a0a3c6d30372)) (q (w 0x1b2a037c06f04b2 0x39403781610ede 0xf0c1c440ad815a 0x3d43168297056e) (w 0x1bc0b0805f01e2 0x2a037c6690f1a 0x3c2081c265052e 0x1dbc02f806f03f2))))) (q (q (q (q (w 0x14d4074898502c2 0xf140568103056e 0x18dc2d2878d128e 0x22841fd86630c46) (w 0x142c28e89290cd2 0x196c1cc865109f6 0x19440a386670cba 0xf601e855680df)) (q (w 0xf2078c93310d9 0x19740dd865b0ef6 0x51e32884fb11c6 0x1bc0a385790cbd) (w 0x1e8432884fb11c6 0x1f44153406f8ca2 0x9fc37b4147850e 0xca419f81470e12))) (q (q (w 0x51e28581bb09da 0xa1c13388630691 0x65a0a3c14709f6 0xf427d88e30ae2) (w 0x51c27d88e30376 0x91201ec65100de 0x2e201dc03b0086 0x63c21d404384d2)) (q (w 0xd1c1a284ed0652 0x142c27d851d089a 0xa1c00540b991be 0xf405880430172) (w 0x13ec285851d00de 0x3ca01ec6510376 0x1972021c4f10682 0x2c632d806f8342)))) (q (q (q (w 0x2e601e83790cbd 0xdc432e89290b41 0x3ce05c803d0cc6 0x17c374829b117d) (w 0x2c0b082d300a6 0x106445682310922 0x3cc24e803d0ca2 0x16944a383c5015a)) (q (w 0x19a429d86230c6e 0x2e407983990ca2 0x24a401e85150d8a 0x18c4f140b98172) (w 0x1972031c783105e 0x2e601e80b906e2 0x19aa079c2950f6d 0xf20a3c37706e2))) (q (q (w 0x163c44f418f86e2 0x6840c7865c832f 0x199a05cc0b90cce 0x2e4362406f80de) (w 0x120201ec03d0a2a 0x6f42a982370666 0x13d401e81dd0a16 0xe1c15b40b98ae2)) (q (w 0x15c427a83330a9a 0x123c05c873d0a5e 0xfac0a388ad0922 0x2e6334803d03de) (w 0x1b2414a89f31139 0x15540c7c1470a16 0xfac45682ef0172 0x6ee01e81ef0832))))))) (q (q (q (q (q (q (w 0xe1c0dd857d1199 0x22b417782b70a62 0x3ca0ddc4190e6a 0x116c16388a702ba) (w 0xf40f787650312 0x15541f5818e81e7 0x7bc07984190172 0x93c08340b9807a)) (q (w 0x25c0ee873b0426 0x1de408a81ed02f6 0xbc424987b70266 0x22b40dd80b904fe) (w 0x13d40ee850b0832 0xdc41f5814706ee 0x238204bc03d03de 0xa2417687b70176))) (q (q (w 0x125c04b803d03ba 0x25c0dc86d3115a 0xf40f783eb0cba 0xf40f7840e812f) (w 0x21fc44482b68173 0x50c15484b305d6 0x20ec1eb816302be 0x23bc3e3828311ce)) (q (w 0x1ad4087886a81e7 0x7ac28b872f032a 0x99c35080950126 0x25c2858727056e) (w 0x22342b088c301e6 0x13dc0af85470832 0xf40f788ef0432 0x258c45340938f8e)))) (q (q (q (w 0x8640af809304c6 0x16243e3803d03de 0x229a049c8ef012e 0x8640af88ef118a) (w 0x2563e3803d03de 0x41e14984b30aad 0x2c44c81eb0a71 0x290c04a81070f2a)) (q (w 0x9d412182190d86 0x10643e388ef0126 0xf40f7850b09ee 0x187420b84d28127) (w 0x14944778631089e 0x77421485150cd2 0xc6c01e80970cce 0x25605c814b0cb6))) (q (q (w 0x253c509887105d1 0x29c04a85190af2 0x197401e865b0126 0xecc1d2874c812b) (w 0xf40f787910432 0x3cc04a809309f2 0x22b414680668127 0xddc1bc866d0c8e)) (q (w 0x19e04b80930cce 0xde4033859d0cbd 0xf404b80930cce 0x19e04983710cba) (w 0xe640ee871d096d 0x19ac20c84f7014e 0xde433c803d06ee 0x25c049866706e2))))) (q (q (q (q (w 0x19e433580a70f02 0x199c1b8837706f2 0x25601e80970126 0x2e614a88e10f6d) (w 0x254062803d03ba 0x1c7444e40f38126 0x3ce01e81dd01e6 0x4540ee86d50425)) (q (w 0x31403380970cce 0x3cc051809d012a 0x2e444e4067807a 0x77404a80c500ce) (w 0x1ada01ec093007a 0x24e49680678c32 0x77425d86290bb5 0xb9c07d82ec812b))) (q (q (w 0x25e1f18459094a 0xd8205cc2170ca1 0x126a065c32f0196 0x212079c86107ea) (w 0x21601e850907ba 0x159426085230ea5 0x41e24c89b081f7 0x84a0a3c31b029d)) (q (w 0x640a384cb07d2 0x180437d80390f0e 0x194201cc399000e 0x135c4b641478c22) (w 0x1b841d8835e829f 0x57e496820682bb 0xdcc0b1c9330815 0x94c1574189874a)))) (q (q (q (w 0x1f9c4f389f507a6 0x63e292852b0f86 0x19420cac0a7005d 0xfdc35f40b7816e) (w 0x6ee2c487408373 0x7ae3ff84e90929 0x11aa0f4c1e90ca1 0x91c32841ed8042)) (q (w 0x47e08f865083f3 0x19420ffc1ff0ca1 0x804328412b8256 0x81610286508403) (w 0x19420fec1fd0ca1 0x2cc32842178a0a 0x91628086508167 0x1942123c5070ca1))) (q (q (w 0x79c3284125824a 0x906120865083cf 0x1942093c1270ca1 0x4bc328412d825a) (w 0x8660f78218825f 0x4c210dc1ef0435 0x1c0c328413183de 0x9a6379865084cb)) (q (w 0x194213fc76f0ca1 0x1f5c32842878fa6 0xa3631a86508513 0x1942149c7750ca1) (w 0x7bc46842a9922a 0xb1e4318650855f 0x1942169c9cd0ca1 0x58432842bd857a)))))) (q (q (q (q (q (w 0xb9e371865082c3 0x1942174c7590ca1 0x8c432842f18bba 0xcc60f783ea8463) (w 0x1942199c7f90ca1 0x1eac328433f8a6e 0xd1e3cc86508683 0x19421c4c62d0ca1)) (q (w 0x82c32843c3906a 0xf7621586508417 0x19420f7c1ef0bf1 0x2b432843e98cae) (w 0x10e0218650815b 0x2a1f5c7430675 0x19ba027c32b009e 0x285a205c673007a))) (q (q (w 0x10641e8440f8182 0x81c17083d4882f 0x36a215c5250aba 0x21144ee44438c32) (w 0x202a226c1dd0426 0x944226444f8146 0x113608c81170e76 0x143c2b786130ad5)) (q (w 0x102c0d0867a88b3 0x15d41b680968817 0xdb442a40978a42 0x79c120820488d7) (w 0x123e14687228903 0xb1c1a084ed0e15 0xccc15182ab007e 0xa261448422807f)))) (q (q (q (w 0x2622163c26f0d65 0xebc1ad43418222 0xad44cc435b924e 0x15641ad43af8272) (w 0x63a1adc0c50e92 0x133c3fd418f92b2 0x124a24dc20f0927 0x4e43c1820f04f2)) (q (w 0xf7e19683de8927 0xe6419e863f09c9 0x1c1c27244a58a4a 0x250c15b44b38eda) (w 0x4e424d44b790c2 0x130609384208937 0x1cea16fc2df0555 0x71425581a70356))) (q (q (w 0xbd449f41a78896 0x6ae47a84c30c72 0x1c2a261c4cb0a81 0x99c02c801d03de) (w 0x15447b82b6803b 0xca4157800b0fc6 0xd0c13782cf09da 0x2020f7c2670a06)) (q (w 0xadc157800b0602 0x17ba040c2670656 0x1c2a137c2b70602 0xeb413780810d66) (w 0xabe13381ef077a 0xeb4157801d05bd 0x2a00ec26703de 0x1ddc276826f0462))))) (q (q (q (q (w 0x140c05b86e50e16 0x76133801d0666 0xadc16b89d90c81 0xda4203810b0c72) (w 0xadc05b833e83df 0x26d431d426f84ce 0xe3c137810b0c72 0xc040f7864506d2)) (q (w 0x7417a83150616 0x18e41e68640855f 0x101416b879d0dbe 0xe3c194895f0136) (w 0xc0418a81ef055e 0x741b482f50616 0x7be180830b056e 0x257c0128131016d))) (q (q (w 0x4c2157c407071e 0xe3c4af826f004a 0x199c21d84e30dde 0x19a4228845b0962) (w 0x235c51089190d52 0x99c28181ef0832 0x7414c83010616 0xe3c4d3895e804b)) (q (w 0x235c0f7c1150dde 0xb3c4948680859f 0x19a4228845b009e 0xaf4510891911da) (w 0xa641b482670a06 0x49a027c025003a 0x7be228802503de 0x26c31d87330e95)))) (q (q (q (w 0xe3c202898d0216 0xa664ec83cd12b2 0x18e4085891b0121 0xadc27381df0532) (w 0xda428181ef083a 0xc04185831505ea 0x45400e804f04ce 0xada027c025024e)) (q (w 0x19a4180830b05ae 0x86c137404f809e 0x7be1bb8565070e 0x1bbc203810b0c81) (w 0xffc4df81aa84df 0x2461e280908357 0x9bc04881ab0809 0x5a40b7813303de))) (q (q (w 0x114425c84b1096a 0x1c7c21084e7056e 0xc5417a804f1136 0x9415083010616) (w 0x13e00e836904ce 0x12fc010810b0c71 0x1304152841c8123 0x99c281845b144e)) (q (w 0xf3416b86988357 0xe3c0d58681056e 0xc2c17a8407080a 0x13c04880250602) (w 0x197c00e8369062a 0xdcc1858301111e 0x152c00e4025803a 0x1044257877c809f)))))))))) (q (q (q (q (q (w 0x1e7c03b817a8123 0x1de24483f905e6 0x10820d5c7e3056d 0x1c820f7c45f025a) (w 0x1d3c36d843d085e 0x94c1cd8393137e 0x3141e689a50dde 0x9bc321864c84df)) (q (w 0xf3422d8451093a 0x1ef40bf81548533 0xa6402741558272 0x26c37380b68533) (w 0x45416a888f12be 0xda424e89950e42 0x11240aa42a1803a 0x1f0c10382530542))) (q (q (w 0x156424941559432 0x81e3c182790746 0xabc2718243111d 0x13c33d89950832) (w 0x741b4845f08ba 0x90c22482068487 0xf3c42c83ff0bce 0xe4c4e8815507fa)) (q (w 0x1924377838f0736 0x741b482990d02 0x116c22e8451009e 0x9dc4f8847882ab) (w 0xe4c1cd852503ba 0x2dc13242078dde 0xffc14580928487 0xa82049c3cf10b2)))) (q (q (q (w 0x24c0af87c308fa 0x8dc1218277040e 0xe3c1cd839313a2 0x741b486810dde) (w 0x116c22e8451009e 0x1274137409382aa 0x556027809308a2 0x1d3c36d842f0d21)) (q (w 0x5540628929137e 0x13c22d8093079a 0x1d3c28d84a68127 0x28c1e680c5137e) (w 0x1b9c0a5865d02ab 0x13c00e83690982 0x99c0498421022a 0x55c3d3843482bf))) (q (q (w 0x19ec22481578272 0x11241d742078c92 0x4dc4554243818a 0x186c3a783c70db6) (w 0x90c3488525124e 0x8432280c5079a 0x105408a815f040e 0x24c20e89190842)) (q (w 0x741b482670a06 0x1982049c04f004a 0x1914012826702ae 0x149c34841378336) (w 0x84c1e3842d05fe 0x131c26780c50eb6 0x24dc20e8451099a 0x4dc26784cd082a))))) (q (q (q (q (w 0x8402782670a06 0x1d6c1ff8352826f 0x26fc10984d10352 0x12bc2b74157818a) (w 0x193c30182570d76 0x57c09c866082bf 0x117c333845102ae 0x1fac38f842109ce)) (q (w 0x99c09b81151136 0x84049804f004a 0x212c0998156826f 0x2464333866908a2) (w 0x941338503026e 0x960108093009e 0x1972027c4e11099 0x9409bc01d06d2))) (q (q (w 0x12241fc804e804b 0x945228256809f 0xada027c04f04ce 0x1fac210804f0122) (w 0x291412b84e709c2 0x7c2027c267004a 0x49c0ee8115020e 0x1e3c35b86670123)) (q (w 0x26341c780c5024e 0x45409386e70136 0x941338093009e 0x19a2027c1370042) (w 0x202027c04f0126 0x8ac50d40818652 0xe3c0488691027e 0x884099884b12be)))) (q (q (w 0x23cc3c781f10346 0x45401086e70136 0x2040ee80930cd2 0x94460871f024e) (w 0x314281804f0fc6 0x122c0b04025826e 0x941bb8664809f 0x148c29f401d803a)) (w 0x4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,257516917532217056534332588038),(3,66527433515093),(4,1040455223477985427),(14,1974485),(16,139102516093015),(17,123703179010133),(18,137997098778716),(19,1121518367771648213),(21,76171181955672715442585733),(23,3394583758416938008596),(25,141304224686200),(26,468430992672440327),(28,2535600811265737796467859264962582),(29,8523377665533124206727),(30,2040039),(31,972894631460634676),(32,8322211925),(33,73753219712566050313175092),(34,9076798001593970188423),(35,140203907670151),(39,9445881516150320627764),(40,1475820599486753849348),(49,1842190506357235744),(50,572024230469156911),(51,218257219297284),(52,1216014784571498502),(53,7674638256168252833927),(55,14362312789),(58,77380661380305079072579744),(59,77078097883998748285649068),(60,113260906021007),(63,53198897996225465208152199),(65,7674638251220450508936),(66,9445881520549575532763),(68,936845489315389572),(71,631423777828923345248166854816),(73,132505446375545),(74,4611956266294424485929),(75,9408979020254428274903),(76,14899929301),(80,50583239565331),(82,126451958226985),(84,46732801286149),(85,14967038078),(86,9408839364679943987252),(88,16980295892),(89,10000310324),(90,572014334193319983),(91,14295408692),(92,136901614182452),(95,9076883578784056729766),(97,47831507533831),(99,572013784035156009),(100,47832111587335),(101,1108007568621101203),(103,9335137992517053178016),(113,1747420847360221188),(115,563011532180086869),(117,75566055071195379434840196),(118,932341890627543176),(119,66800826099900788803485832),(120,1013429777422925957),(121,65894427130824865577353361),(124,999917878961037335),(125,42540468488705584999568901700238418012),(127,1076487318427402390),(129,972890230192488593),(143,95119098552372),(146,92919806599220),(147,11342749748),(149,101166680678452),(150,11611185204),(151,11074052148),(152,774711505958502453),(163,9002857885867223064628),(167,1130524467044843668),(170,4685909891718393954325),(173,1148541614467727558),(174,999917878962077828),(176,140199410892852),(177,8302034753247485034656),(182,1148554810285105367),(187,220455974060076),(190,38387859393796452441759781),(192,68725651152941),(196,1013431976714739872),(199,38388006967750141697253460),(200,1315097823993462788),(202,3394583758416938180640),(203,27808430148951555226779652),(206,69825900986415),(208,16979255381),(210,490942942622818324),(211,4464621016579626623017),(212,68726725247027),(213,1099010815397937358),(214,9298239993615932465205),(216,88255421988844984502124548),(217,9445872510601608790190),(220,9445881518900375117996),(221,76776087826073665461289176),(222,77380661434359821083853020),(223,5172633493308612027649046307143830),(228,508963935249285137),(230,4685936918816468164630),(232,132503634845841),(235,136905372737751),(237,9408970011955728621740),(239,68723436593188),(240,549493036447866899),(243,12550823988),(244,12013690932),(245,9408947481861890367663),(246,16979533911),(247,132504305901620),(252,12684992564),(253,3320765255823652986886),(254,846777896022474804),(255,9002857885867223318580),(256,9002857885867223187508),(257,138544975421525),(258,9002857882567748780084),(260,8302034752147771941024),(261,8892402629997194043444),(264,279247368904425476),(267,2007092),(268,12416516149),(269,16644513845),(273,4094124054),(274,4612172457768168833068),(275,30829748429675369062522886),(277,216057591799814),(278,1153061708514320556),(279,309519165554809363059594805252),(280,15167692852),(281,17114800353),(282,626473226486808366750536974510),(288,12685107252),(289,572023680042459177),(290,16980549684),(291,16443416628),(292,139104396001444),(293,16980090932),(299,17114325164),(301,222652312633348),(308,1153060609606778932),(310,119861063303365),(313,38085775467803340633202741),(314,134156593717453),(315,69827377405997),(319,12685000756),(323,1022420481855488052),(324,9002893914663302627380),(325,3557031941),(326,14429610036),(327,1040453574210543748),(328,8486475169086804394118),(329,77380587498732847335899188),(331,112710680453255),(334,1139544861982810300),(340,140204713058356),(345,15053106176229332672544),(346,69826438160422),(355,990910679572717702),(360,138554573168781),(361,1112492474402897972),(363,17114554581),(365,69827377635407),(371,1112492474402766900),(372,139102516609076),(374,1076479072627450006),(376,139100570148916),(382,2140020493476518051844),(387,88253540411941717050294276),(388,936836693155217543),(391,1085491219885859022),(398,53332421550148),(399,25692736087560076143017988),(400,68725651234869),(402,14757823148216879308818),(408,139103723774005),(416,1153054010859307213),(418,990910679573102740),(419,132506319167540),(421,1103503968993730758),(422,9261364524272049627284),(424,131956831363177),(426,140752589643984),(429,127002116743255),(430,999917878962077875),(431,999917878962077846),(433,1761493),(434,140202229817479),(442,139104932864213),(445,418881500093194260),(446,68725852823612),(447,123709420413013),(449,441403896880578610),(450,127008694296791),(452,10000318516),(453,1148538315932745878),(464,9664471073),(465,544996034964144169),(466,15101288661),(467,1139547610023682263),(472,118207634522244),(474,139103322218702),(475,136354543091924),(477,139103053717710),(481,846777894948618292),(483,53332421566486),(488,134155586535557),(490,3542202753600629358668),(491,15503909030),(492,866596112242166784197556568142),(493,9445818456959310586071),(494,1130504672546816052),(495,137454054760663),(496,1108009217821393103),(499,140202833862860),(500,132506654711860),(501,382843355278901268),(505,572019281995571222),(517,9335088446873300566118),(518,9372080965826292457557),(519,2751627271),(520,1153061708849963198),(523,134155922079877),(525,1139537163924217958),(528,15839297700),(531,572014334193344553),(533,38388006891177951707627582),(536,14646976032443782733845),(540,42374213577181429352227435052864430230),(542,69827377619015),(543,130857387475110),(545,218254400356356),(550,571986292485963813),(551,29140413915141),(555,4132561606655657492524),(556,631424382291869186307911303358),(561,932333093527847048),(562,77078356138419077612617814),(565,1040455223410819208),(573,558479892254334998),(575,218256615145495),(576,1098981124422664244),(578,1085494518219399334),(579,139102583955577),(583,123709487611956),(586,1148555360443424943),(587,1144046262788219086),(588,563000534513369133),(589,468430990793490473),(594,314474553042857115393682931732),(595,4685932413567103205380),(598,224853684822022),(601,37783064348007571168526356),(603,8892312547008456523912),(605,562979093835259945),(609,68726724984883),(618,504463086280081412),(622,9335178530961013309619),(633,53332152754193),(639,2147663877),(655,140754200232120),(679,626472622282310627746025013436),(681,46733271146546),(691,9445881521099197178046),(693,1153061708313116862),(694,4169459613796068098093),(697,1121517267924459716),(711,342311506039324676),(712,213856219611140),(713,216055242866692),(714,218254266122244),(715,136905037201604),(716,213858904293420),(717,216057927548972),(719,405366852517666820),(721,3318031),(722,1318928),(724,132506655056079),(726,3318049),(728,3252517),(730,3136315798696392441860),(731,3186983),(733,3252519),(734,117655865196629),(735,1842020079102066708),(736,14430150790),(737,217707194990636),(738,1139533865389334624),(739,222105241501740),(740,224854020571180),(748,4021822604766240997454),(749,4026966036),(751,3219781),(752,3318085),(755,3252551),(756,3285319),(757,3318087),(758,1013431976446238880),(760,14647120165776485146642),(761,217709342736460),(762,26643054691),(763,27381252195),(765,50583239294995),(766,140202699604172),(767,14942295096402295554124),(768,563003285574426692),(770,5838544903),(771,3318111),(773,1153054009718055057),(774,572019281996005417),(775,572024227046481959),(778,3136320334185749331972),(779,1148557008704381135),(780,26642407428),(781,563017030140936269),(783,69825498669118),(784,74357129228999522687541286),(785,62128917282833),(786,2535603291679361968734769584087060),(788,2140061028622279188501),(789,1837530776884428881),(793,16980336855),(805,15101255893),(809,69825095983126),(810,563017031214661709),(812,986405429000274068),(824,9371959417022582866041),(845,1139548160517644476),(846,46732801212438),(847,51682885672982),(849,563009333223923780),(850,38387564160312983222321196),(851,5704745013),(853,5838733332),(854,1153061708313116883),(855,222656809050118),(856,51682885394454),(859,4161183766),(860,1819524072674279468),(862,9408839395470833500310),(864,563003285440004149),(867,141303955308668),(870,1139547611097399511),(871,1153060608063275196),(872,16980222097),(873,140204713124056),(875,1040450275608510614),(876,1121520016703504534),(877,572017632124526614),(878,139102651064525),(879,53329065574417),(880,122060287959175),(883,3557064724),(885,6308945939),(886,8486515701484524347494),(887,69827377856604),(888,118210855846020),(890,1139529467276443796),(892,14832804046),(893,53332153114644),(894,1153060607593439420),(895,53332153114677),(896,1108004270019068039),(898,25692699171557777468342276),(902,54431530385428),(903,69827377725500),(904,9298258023415256064196),(905,134155586904269),(906,1085498366040318128),(907,1085498365838753873),(908,136905708208312),(909,4026966052),(911,15168348324),(914,31133160660864922755940356),(915,9298258023415256023236),(916,544992182982221832),(917,490925348289355796),(918,57181517258799),(920,405366852517289988),(921,572025875709927444),(922,16980394189),(923,124259109470341),(924,76473634987712128386293907),(925,4161183782),(926,16980091054),(927,12818202662),(928,140754200477912),(930,74357129242571351646634134),(931,1153054011731607725),(935,69825498636358),(936,62128917299217),(938,67626139820052),(939,103912238432348),(941,5839142982),(942,5839167558),(943,9371954865036054929461),(944,4132561614353581309996),(945,81919790981188),(947,5704687652),(948,50583239565348),(949,495453140528119846),(950,563009333223923732),(952,68725651431484),(953,563000536661000252),(956,46732801359908),(958,9408965512754617868478),(959,1148553160883396798),(961,2751725575),(962,572019281593229344),(964,468412297619251205),(965,12818104342),(966,140203236384913),(967,3557081110),(969,1121517267790217412),(970,9076838540038333137031),(971,56630687875113),(973,16980435149),(977,563017031214342189),(978,4649007398023202455628),(980,140754200477921),(982,1013430876867526816),(983,37783101318059662709833774),(986,572024230469492830),(988,38386900045993434027507756),(991,57181517570055),(992,495453140528185385),(993,69827377872990),(994,9445746394417134698656),(996,1108012517093523543),(998,1153060609002856636),(999,8855473099851636269140),(1004,9408852906269715513494),(1006,30830929165428868816117799),(1007,1071978770998018193),(1009,134156593676493),(1010,131951059410985),(1011,69827377872958),(1012,14429642884),(1013,16174915748),(1014,507923),(1015,9445881518899099713708),(1016,1085486271211012232),(1017,572010485097603104),(1018,1153061709319692478),(1021,468430992672604201),(1022,68725181653069),(1024,122609976590540),(1025,14967038156),(1026,127008492937429),(1028,936845490254913669),(1030,1067415241476603984),(1031,508960089911697440),(1032,4685981960860727042128),(1033,274751466596843564),(1034,567488191557648428),(1035,567488191758975020),(1036,1139531666433941652),(1038,9408965508355497582782),(1041,1148557009375387855),(1042,9408979020803647135934),(1043,118760544469125),(1044,631425591586668718407550746814),(1045,1135029716073300092),(1046,9408974517205159870566),(1047,46731995906053),(1048,3837386691975785865248),(1049,9408924972110761820336),(1052,141295700902000),(1053,15973802199),(1054,140203907670231),(1055,572024229395554336),(1056,468396903785209861),(1057,127008023158934),(1058,69822545518633),(1059,69826370846779),(1060,1837521980522930254),(1061,140203907670182),(1064,9335151509363248971948),(1065,131400163344478),(1067,1824027674583752780),(1072,119861197504711),(1075,972891332254245000),(1078,118761216065669),(1079,567487091509133334),(1081,468430989316923428),(1082,633902378359595187678180262094),(1083,8117490733720645304465),(1084,75264524615086170844102863),(1085,9445881521099734130863),(1086,1148554810553671895),(1089,3394606280263768612942),(1090,31131979902594524645572612),(1091,10847144909993683369990),(1093,2576175538829833489089161882615852),(1096,1153045214162182304),(1097,572025879736934494),(1098,932340241360101512),(1099,882795695307456572),(1101,16577495204),(1103,3394583758416938303494),(1105,122609976647877),(1108,123709823819924),(1111,15503892517),(1112,572019281391935567),(1113,14765711573),(1114,16711868600),(1115,52232909922324),(1117,990910679573217428),(1119,7674566190327542120583),(1121,140203236540623),(1123,76171329727817776872530084),(1125,1013430876867518624),(1126,1153060609606951132),(1127,9445881516150522241214),(1129,1842023930479697924),(1130,2140029502325107499012),(1132,15839436964),(1133,5839044627),(1134,139104932995158),(1138,140204444623064),(1140,9076798001593970114695),(1144,1153045214564942040),(1145,5838979125),(1148,118761685901447),(1149,15101255815),(1151,572025879736934462),(1152,141304224686176),(1154,1148557009375518910),(1155,118761551200403),(1157,459414994304696340),(1159,1013431976446263501),(1160,1135039063399170237),(1163,558479892791279653),(1164,134156258173124),(1166,558480992504234021),(1167,1108005919353659542),(1168,571991791386394668),(1169,140204713058524),(1170,9335178535360133562461),(1175,14765695123),(1176,563003285440069692),(1177,15101280465),(1179,47834259144711),(1181,51682885386247),(1182,110621398472192531379150926),(1188,218258896773124),(1189,14430150804),(1193,631423777755100336306609701014),(1194,1148554810553540792),(1195,4686036006804967399511),(1197,69825498636373),(1207,139102651064468),(1210,4094124070),(1212,5838635016),(1215,5838782483),(1216,563017029335531597),(1218,1148555359436914863),(1219,9408852905719624155286),(1221,53332421533776),(1222,1022438075987951764),(1224,30829305680793252013326340),(1226,963887429252333654),(1228,495453140527923222),(1229,495453140527947798),(1230,69825901010991),(1232,38388006877664403509452853),(1233,563003285440184340),(1237,56629010014249),(1238,46732801130504),(1240,567488191758958631),(1241,56628405936150),(1242,56630687735849),(1245,68723436593172),(1247,6308945958),(1250,1787996129121157170),(1252,1153054011731837073),(1253,68726725238869),(1256,69827377856572),(1259,9445881521099398504638),(1261,31131979916107522685370389),(1266,16980304085),(1267,8523726907),(1272,68726724976693),(1275,563017029469773901),(1277,558479892791279660),(1279,563017030140862524),(1282,468400752277233669),(1289,15101305038),(1290,38084373326078362148765718),(1292,8523595835),(1294,626471413061253009550160543838),(1296,140203907670214),(1303,12027628455864977121286),(1304,77380661294670157846200361),(1305,140203907670055),(1306,16980353230),(1307,4649011904371877314631),(1308,175377205469188),(1309,9445746395516713402528),(1311,7231862348606625349765),(1312,7231862329362822791216),(1315,563000534983155748),(1318,14965989461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa040c0af120d 0x99c1b983a51266 0x16fc06184ac8123 0x13fc11740af8566) (w 0x41e1e686da8187 0xf3423880c50db5 0x55e2bd88ce826f 0x21da0afc12d0409)) (q (w 0x24cc204419b877a 0x8dc2a9824a840f 0x8be2ad8a1d0996 0x3da132c53507bd) (w 0xfaa02ec05d0166 0x107420f825d022a 0x4ec40940f7814e 0x4ee0608223042a))) (q (q (w 0x88e19e82bb005d 0x812137c7630409 0xf2c01c42998136 0xe602080c50d3e) (w 0xa86129860f0e75 0x1db207dc38f01f5 0x3042c842a58732 0xc444342af817a)) (q (w 0x16dc157878f135a 0x1ae20c8c1910b5e 0x1a0a159c25304ee 0x56a15dc6770342) (w 0x7740c842bd8506 0x49e09386448323 0xb3e29785750a91 0xb7e3be85fd0add)))) (q (q (q (w 0x139c29880cf0355 0x160427e83b9119a 0x5bc32240cf8222 0x6ae1e28a1882df) (w 0x102179c01702a5 0x112c00342ff8c02 0x1a34049866c8603 0x5ae0b586448127)) (q (w 0x142185c221108d 0x36406f80bd0182 0x196129806480a3 0xa62194c4531021) (w 0xe64498833d046e 0xcae01e86608533 0x102a042c5790109 0x43c14b43338836))) (q (q (w 0x1d62bd8074852f 0x7aa19fc9f70081 0x14440dc41eb8a22 0x10e12380428373) (w 0x20a2123c2170511 0x39c0204289807a 0xd0e01e845881cf 0x10e2047c3f1011d)) (q (w 0x43c08143538a1e 0x74e0e986448207 0x19120eac1d50c89 0x47c32241218242) (w 0x7660ec8644823f 0x19120e7c1cf0c89 0x154322405b80b6 0x496092864480ab))))) (q (q (q (q (w 0x19120a1c1430c89 0x48c3224145828a 0x4a609486448247 0x191202cc0590c89) (w 0x59c32240b98172 0x5960b2864482cf 0x5220b4c1690c89 0x52c09841498296)) (q (w 0x8760a5821c8263 0x63a0a5c14b0431 0x24cc151418f800e 0x11440d4421986da) (w 0x85c0938422870f 0x5260db8148874b 0x7d20dbc5030849 0xeb605180db0022))) (q (q (w 0x97a1d7c4d10e09 0xd0a160c33b0582 0x5821a1c2590922 0x4ac1ee83df892a) (w 0x17ec12d43dd8166 0xa541b0425b8d5e 0x2374333429586ce 0x73c0bd43eb8cc6)) (q (w 0x9ac01543f183aa 0x119c2a743f98252 0x102e1f2866a87fb 0x3143ad842d0f1d) (w 0x26340db441d899a 0xcc40108332836f 0x21b40054333869e 0x106424b82eb0f2a)))) (q (q (q (w 0xbae14185131076 0x19b2212c14b1169 0x10b604d80a71296 0x1a242258a210d0d) (w 0x1cfc40e442f807a 0x1f043fd846f099e 0x4a439b44358272 0xf1444944398832)) (q (w 0x116613187f08877 0x117600d80190dcd 0xd5e1ac82dd06ad 0x11e64118a351245) (w 0x2fa090c12102d1 0x4e43b540bf8286 0x122e3e6824888fb 0x1312014c0290261))) (q (q (w 0x1082098c45f03aa 0x1d1c0ed41d5824e 0x1ab44c341db9066 0x854138846f0176) (w 0xf8c09c8a3108fa 0x124e00e866288bf 0x48c02f81d30331 0x11a4091841e8333)) (q (w 0x64c0b7412389fa 0x16f432d418d831a 0x95c257881c8327 0x7540f784e70372) (w 0xe0a0dcc3f7074a 0x69415241d58702 0x6961cc80a70ed2 0x21c030806d056d)))))) (q (q (q (q (q (w 0x33c333406180d6 0x1b620882b680d7 0x1d2043c57b02ae 0xadc182848901f6) (w 0x15ec088834104ca 0x59a03ac51107c6 0xd42c740cf8266 0xd6229845d099a)) (q (w 0x12ca07dc45d0679 0x38a0b3c1dd0932 0x29c06c828b055e 0x38e35387670306) (w 0x1cec0e9813302c9 0x6fa0b2c24f04ae 0x14ec297847b0176 0xcf42fd8034860b))) (q (q (w 0x199c1cc876d1346 0x18dc02d8165060a 0x198c07181090216 0x1a9c053866103ba) (w 0x59a01ac767022a 0x127423c86670732 0xd441fb803481c7 0x86c28880a701c6)) (q (w 0x11fc06c40358a2a 0xd601a865e81c7 0xf820b2c9330f59 0xe3c50983390632) (w 0x232c13282b6860b 0x4441f1836d0bda 0xd40538511060a 0x69433340358cb6)))) (q (q (q (w 0xedc182c0b10cbe 0x66201ac0350a2a 0x9ac51f419988d2 0xd601a865a8707) (w 0x18cc0b08495056d 0x144412586d10332 0xa1447443e18a5e 0x7fc0fe84f10712)) (q (w 0xd9c0758744850b 0x4c1c7833b0632 0x37c028802f001a 0xbc05d838f07fa) (w 0x20c2006c51501b2 0x14400680130e1a 0x36102809b01be 0x8c400580cd0529))) (q (q (w 0x13c40f48051874a 0x91400640eb89de 0x95a006c0eb024e 0x43c2b48875112a) (w 0x139c274805083d3 0xfdc288828d03d2 0xd1c03b405180b6 0xe2c14d84ed056e)) (q (w 0x2c0ae80cd06ce 0x6e4135828d0de2 0x144409387eb07ee 0xb84406854e80ef) (w 0x5761c783910f4a 0x3431182fb0ea2 0x1c28a880f0156 0x197c1258245093a))))) (q (q (q (q (w 0x42c1f08636801b 0x14bc2888555001a 0x3633086670cbe 0x188c31b849d00a1) (w 0x3429d858d0732 0x3632f8515093a 0x6e4075825d0531 0x2ac2888127042e)) (q (w 0x3433182a90cce 0x64c01a85550cbe 0x14602c83f8801b 0x107c12e84ef04dd) (w 0x1144075c2170842 0xd2c1ae82048373 0x123c1c48209024a 0xf8c47d82650222))) (q (q (w 0x7ac15b412586da 0x44409285ed04fe 0xd41b683e304ca 0xd42006c193001a) (w 0x1de01a800d00ee 0x4961cc87711345 0x64e3b9825d112d 0x197c22280e70071)) (q (w 0x1dc00686610cba 0x1fac1f3804e8073 0xc442bd81270262 0x8c37684450cfa) (w 0xd400680770072 0x3ec0c8400d8cb6 0x6e201ac399014e 0x8ec46a4039846e)))) (q (q (q (w 0x13e2ed86e71376 0x203c202815d080d 0x4a420b40778a2a 0x5ec19687390016) (w 0x1cd427e8123056e 0xf5c0a181450832 0x15442b182348263 0x10fc26c84ef0d9e)) (q (w 0x1cf4297850f0882 0x13c411a85508287 0x93c05d835309b6 0x50c099873b0f1e) (w 0xfdc2978a35056e 0x199a0a1c6330e7a 0x10640d288c30262 0xc14006865f0a1e))) (q (q (w 0xcbc01d800a82bb 0xa0c15e87d901e2 0xedc0d2c36d070a 0x576006851502ba) (w 0x4c20dcc0a70549 0x7a628784191186 0x108c228825d0d45 0x10640938217083e)) (q (w 0x79e0f381fe83d7 0x2a0f4c1e90019 0xf5c10b8417028a 0xd0c14687ef023e) (w 0x7a42c6882b023f 0x3428785550a2a 0xe640f5414582ba 0x16341fb811e83d3))))))) (q (q (q (q (q (q (w 0x143c28a81450a76 0x58208fc15d001a 0x143c20c83e9017e 0x3408f815d017f) (w 0x58424882de823f 0x1064091873504ae 0x34333852f0a1e 0x57400681e902ba)) (q (w 0x1d6c51b87c88247 0x10640f58395073a 0x19e42e2868b0636 0x3428785550246) (w 0xf9a08fc11f02ba 0xed416781bd08ce 0x143c2ba82450c2e 0x48e08f815d001a))) (q (q (w 0x3d407488c3056d 0x24440f5838f0222 0x107c21182d1059a 0x3420c8127042e) (w 0x47c091866702ba 0x196c0ae800d017e 0x2fe3688636801b 0x6fc2d280a70dbd)) (q (w 0x26cc12780bb0156 0x14bc2aa86611356 0x340d0865d0a22 0x13a4138843481eb) (w 0x47e288836106be 0x113c05e80c10b69 0x144431081dd014e 0x112c1fb81391366)))) (q (q (q (w 0x114c2c74123801a 0x103c19e85fb028b 0xe6405381b9089e 0x3407a81230d22) (w 0x51419e412383ba 0x29c0dc844f0182 0x19ec1cc89b30142 0xc040ee81230cce)) (q (w 0x197c33180f5001a 0x2ec1b6811e81eb 0x112407a83e31366 0x8c32e8661001a) (w 0x53437340f581ea 0x48e29489fe823f 0x1e340a141458472 0x1b4415b41438506))) (q (q (w 0x1b7c31b86330f1a 0x199c00680f5014e 0xbe406a819482bb 0x7140d3815905ee) (w 0xbf439d878f102a 0xe640a284bb0142 0x774225855502ba 0x56632f800d0152)) (q (w 0x18f41fb89850285 0x1a5429780a70dbe 0x56434380f5001a 0x50c29d81ac8287) (w 0x3d20a1c1590d0e 0xc0432e8143034a 0x2a07ac663001a 0x118c184814380ae))))) (q (q (q (q (w 0x12540acc16100be 0x18dc2d286d1056e 0xa3431982f505f6 0x112c288855500ee) (w 0x341a782450a5e 0x56203bc0f50496 0x1b4415b84950606 0x23a20acc6330a5e)) (q (w 0x16d20aec00b0de2 0x35406b821303ca 0x4e4394804d0096 0x42c0ac86368097) (w 0x87403b82f10212 0x144407a800d0a2a 0x65a03bc6670cbe 0xbc4178783013e))) (q (q (w 0x100c20382d905f2 0x128c112402f8732 0x3440e281c71336 0x4e431089a30096) (w 0xe6422585110cc2 0x3407a8077005e 0x4b4142402f87ee 0x85c1a1816104fe)) (q (w 0x14440068515043a 0x197c1fb80f5005e 0x85c0fc815e805f 0x14d4104815a8097) (w 0xf7a03bc3e309d2 0x99424782b70256 0x17b403b8511043a 0x3407a851506da)))) (q (q (q (w 0xf0a03bc02f07c6 0x44403b409f8712 0x15c1c1402f805e 0xbc3314077825e) (w 0x3562f682b6805f 0xbc00683010cb9 0xd5c46985e281af 0xae42cf825f0796)) (q (w 0x97437d87270032 0x85c20c80e7066e 0x1a1c22483990d1e 0x1c020831b0342) (w 0xbc06b867d0046 0xbe32d800d01ea 0xabc06985af0361 0xffc32a40d79082))) (q (q (w 0x13406187250996 0x1e5c4df897f0426 0xf1c09c87bf0e52 0x2052061c44b018a) (w 0x39e10a821303c6 0x1c5207ac4650ccd 0x1144105412b8e26 0x56614485230a7e)) (q (w 0x155441c87f50ccd 0x10432e824f093a 0x29c0b3415b805e 0x173c11e415f8732) (w 0xcf208ec11d0b62 0x84a0cac789140a 0x952045c1e50116 0x24c42a282c31472)))))) (q (q (q (q (q (w 0xab43fe83d8832f 0x175c2ef860704be 0x272c35182550ba2 0x6426a41a7830e) (w 0xe6409289310a8a 0xa9426a833c835b 0x13540d441b18732 0x34c18f8213066e)) (q (w 0x26c408e81530362 0x6b4110815f0732 0x6c0098152823b 0xcf400782f28027) (w 0x47440981350026 0x57c1cc81ad0442 0xe642aa8196801f 0xd3c1cc8555034e))) (q (q (w 0x24c2009c17102e6 0x1a8a00dc1250032 0x6c0c382a50032 0x12742aa800f0026) (w 0x56c1cc800d005e 0x4e1448660801f 0x163c3fe8401078a 0x14fc0d485230192)) (q (w 0x6b44d884d512fe 0x93c017849d0aaa 0x1c224853b0732 0x3437d82ff0032) (w 0x9ec26580c88037 0x97c1ab8359067e 0x174c2ef85e91292 0x5c412a85d10baa)))) (q (q (q (w 0x112400c801b02e6 0x1c18d86fb05fe 0x15540ad800f0cba 0x1d7433c400f801a) (w 0x1a14217883d04e2 0x326017800d0892 0x1f8a007c00f0cbd 0x14d415b84e709ae)) (q (w 0x15ec28883e30ad2 0x21a08ec02f02ae 0x76c4eb40878682 0x496188857b0906) (w 0x197428883e3010d 0x21e017857b0046 0x1bb2007c24f001e 0x34224811d024a))) (q (q (w 0x2ec4a9411d805e 0x126c10a846f04e2 0x496288813908fa 0x2094092882d0ad5) (w 0x12742aa883907ee 0xbf209ac00d005e 0xe6439d81450142 0x198424181588143)) (q (w 0x197c1cc81950142 0x14ec006802f024a 0x4961fb800f026a 0x11e42580470291) (w 0x4d601784790ccd 0x4e406986211345 0x11c33040d38e52 0x144401780d30293))))) (q (q (q (q (w 0x844055800d026a 0x155409a8399032a 0x197c0068125001e 0x1972055c0070cba) (w 0x14fa069c007026a 0x4a092c543030e 0x19741fb80138a76 0x148c10781390292)) (q (w 0x34c1cc81250996 0x1c01780ab001e 0x21a055c65f001a 0x3c006845f0292) (w 0x2ac2bd80070cba 0x20f40174087805e 0x6a44c084568157 0x340528086826b))) (q (q (w 0x3c519873a8293 0x83a0a9c02f0292 0x85c0998919070e 0xbfc1cc825d1096) (w 0x54c055865d0082 0x3c01780c90292 0x294006400f810e 0x4740238148814b)) (q (w 0xbc0068087001e 0x2840cf8814801f 0xe640c080a9028a 0x13440f18134810f) (w 0x205c09140a18996 0x1cb4050820f102a 0x19841cc81810272 0x3c017849d0aaa)))) (q (q (q (w 0x286069865f001a 0x6426a81a9041d 0x197437d82ff0036 0x6e05280a08033) (w 0x135c09540a18156 0x20ac3bf8289056e 0x106402385a9120a 0x3c0e1800d0aaa)) (q (w 0xbc00d84830a1e 0x34e02380f4814b 0x6c214802f014a 0xada052c00d000e) (w 0xf141f684010e2e 0x1144012801281eb 0x16a4023820b01ea 0x6c24184290386))) (q (q (w 0x1554043865d0732 0xbc006800f014a 0x28433c4013800e 0x170a003c0070026) (w 0x10a406940138886 0x6c0178041107a 0x2ac00c4025801a 0x127401283990302)) (q (w 0x1c0a8801b005e 0x1c064800d001e 0x1c035802e800f 0x3c0e18074801b) (w 0x1c011865d001a 0x264003c65b005e 0x3e30c878e801b 0x6628a821d05d1)))))))) (q (q (q (q (q (q (q (w 0x22ea006c3f70019 0xa8c01d82c9058e 0xda419382831086 0x245c2ed401b84c2) (w 0xc2c4fd40258dce 0x7d408b823e8077 0x24740fa404783e6 0x13ac26e406b83e6)) (q (w 0x123438982b680eb 0x18cc26284bd09ce 0x21e0e7845b119a 0x2664308867056d) (w 0x13b409483b106c1 0x98c23387350842 0x209a050c6e10a1a 0x228c2b940a580b2))) (q (q (w 0x106422d80f68157 0x9d414e82b68193 0xa42cb40d388b6 0x116c46684e70492) (w 0x1b4407982b68053 0xa2079c3710c66 0x160c1ed40298afa 0xf8c10340f5861e)) (q (w 0x1d02042c579010a 0x29207bc50d06e2 0x1b84050800b10c2 0x29612681988143) (w 0xf42042c36f0109 0x139c08bc4f70252 0xdbc1f28206823b 0x48e33383a70afe)))) (q (q (q (w 0x214204887901e9 0x2161b7857907c6 0xf94088863302c5 0x4ae18887ac81eb) (w 0x2ae32d838f0155 0x2ac09ac2030cbd 0x139c38940ab8d9a 0x200c2308549098a)) (q (w 0x6cc0bc8029039e 0x51601984f5071e 0x5140a4c1350cb5 0x21a055c0ab06d6) (w 0xe3c0d981790052 0x9c0a4803309ea 0x200a013c38f0156 0xf143a886370da2))) (q (q (w 0x32c31980a08053 0x198c2868029084a 0xce08180988053 0x9c1b880290cbd) (w 0xe3c4598148804f 0x103433b4027804e 0x9e01386648053 0xe32043c4771115)) (q (w 0x3a4005832d023a 0x44447d81650196 0xe3c050c36f0a1a 0x2ae013866507ca) (w 0xe3426b814b0a39 0x4440b280e9065a 0x2902074c36f0a1a 0x7e13582ab003e))))) (q (q (q (q (w 0xdbc00f82f50955 0x48c21d80e8803f 0x2ac33486610cc6 0x9c3328085007a) (w 0x9c33281d7071e 0x21602c8120804f 0x2ae2e388570805 0x3a611c823b0b85)) (q (w 0x29c3aa80a70c49 0xee41b680f48207 0x8e411d80aa81eb 0x18da055c5db133a) (w 0x16431986230066 0xdc437080cb0016 0x42c05f40338a1a 0xcc1e288030806))) (q (q (w 0x14340dd40338cbe 0xce01980bf86e2 0xea4005886101e1 0x23ec2f680a10196) (w 0xdc4286811107ca 0x199401380330143 0x74c04240338cc6 0x84c18b846d0266)) (q (w 0x108435e82cb0176 0x9ac155827d09da 0x16441381170252 0xfdc1b280cb0016) (w 0xdc4369816d0a1a 0xce332803303ba 0xf2442b862b0651 0xcc2128664810b)))) (q (q (q (w 0x1cd420a84328067 0x197a08bc471088e 0x247c25b411d83ae 0x1a7415c80490176) (w 0x2ae05380ab01be 0x12dc40487e9123d 0x16c0ec831508b2 0x2ac084810b0c6e)) (q (w 0x1434013801d0cb6 0x19a401e866106e2 0xd3c019849d07d6 0x8ec08140ab8cca) (w 0xd3c24e83eb0d82 0x9c055801d0cb6 0xcc08e86650066 0x19941b888e50cca))) (q (q (w 0xf4c3e140278066 0x77450a403388ea 0x135c1a640ab818a 0x40e0f0888481bf) (w 0x19a208ec0270cb9 0x197c33386d3026e 0x199432e83770656 0x1974020865b004e)) (q (w 0xada090c663004e 0x13b438841238606 0x13e413382ab0f26 0xdd4333412986ee) (w 0x10432d86650242 0x1c92090c0270cba 0x3143a783ad078e 0x4de1e686eb03ba)))))) (q (q (q (q (q (w 0x16602c80550015 0xa9c14882810df1 0x99c04080590252 0x19940138377007a) (w 0xcaa040c1210a76 0x1994040811d136a 0x4a63af86768103 0x47404086ff0cb5)) (q (w 0xe743dc87b4828b 0x8e411d83390a4a 0x52e18d85db133a 0x196a0a2c1450cbd) (w 0x8cc33440818102 0xf433081210296 0x19940a2865d014e 0x9e3318081004e))) (q (q (w 0x196a040c3cd0399 0x5160138121803a 0x6840a5c1350671 0x51408e80a70636) (w 0x2244509841282a3 0x9c08883790622 0x52a0a8c1510cca 0xc6c05381510b06)) (q (w 0x9c33281450342 0x5544854027823a 0x5d40a08974823b 0x17342c9823f0b72) (w 0x60c23d82af017a 0x170c113800e817b 0x38430c85a6801f 0x94411483c90d6e)))) (q (q (q (w 0x1c6c00b852d1432 0x3860ee81f3013a 0x274442818502f9 0x77438d81f3002e) (w 0x5fc2b64017804e 0x2160428892828b 0x52e23a83cf0ab5 0x1a420a8c0e10129)) (q (w 0x3424341538836 0x20540334155804e 0x77419084990b86 0x4e4dd801280cf) (w 0x19ea0abc4c303e5 0x3220acc693001a 0x3434040c989fa 0xac449e415b8d32))) (q (q (w 0xc820afc5f1064a 0x19720b1c9f10bb2 0x1a320b2c669001a 0x33a0b6c679001a) (w 0x87c4ba811507e2 0x77401281f30dce 0x33e11c80e0804b 0x55a070c1dd13b5)) (q (w 0x1f20abc23b0e56 0x2a0b8c4a10946 0x200a0b9c439125e 0x1a920bac8050dba) (w 0xcec19e839707fe 0x64422e828b063a 0x279432d8179814e 0x5e4402867482fb))))) (q (q (q (q (w 0x5f441d849705de 0x5f6013800d093a 0x26c24283bb1031 0x1e3c129806b0266) (w 0x210c05d81dd0d6e 0x326064865a80d7 0xada035c66300d6 0x20141fa83ef0036)) (q (w 0x13241ff88528037 0xa2c19d833d1076 0x11ec06080bd08ba 0x19d405386a70ece) (w 0x5f403581dd0036 0x6ac4fd406b8cc2 0x132418c806506ce 0x11741d6833b0176))) (q (q (w 0x196c05386a70322 0xa0c28981dd02ea 0x198c0ba80c880cb 0x2ec36b406580ca) (w 0xcec0248319135a 0x24cc053825d08d6 0x192c1c2865b0432 0xa0c032868b06da)) (q (w 0x1d12024c66100d6 0x4c43cd831907ea 0x30405e845d0676 0x1d9c43786330176) (w 0x6c33b80a70d4e 0x144c006815b03ba 0x1974013804902b2 0x12419986668093)))) (q (q (q (w 0x60c2ed4049804e 0x25bc33740658dce 0x1a44032809b014e 0x29c00d865a80d7) (w 0x126024806b00ca 0x1ae0a983310cb9 0x12633380270092 0x2f61eb81330899)) (q (w 0x2f4237803b0e35 0x12433088451076 0x9c00686688193 0x25bc32d40c98192) (w 0x324032809b014e 0x48e18681228193 0x34e27e85a901a5 0x6c33a80bd0ecd))) (q (q (w 0x1a44013834f02b6 0x9c03580490192 0x1e3c08f89788093 0x124333406b818a) (w 0x5c0a2803a8093 0x77405a847113ce 0x9200bc027088a 0x145410d865b014e)) (q (w 0x279400b8663004e 0x59402481dd033a 0x9c0f6865d004e 0xbb43ef8640802f) (w 0xeec36f886107ea 0x252c459809b0756 0x109c34183690dba 0x8422489b30176))))))) (q (q (q (q (q (q (w 0x5c0248155004e 0x17341108046804b 0x19dc15780a70d4e 0x26ac4d98427089e) (w 0x9c003844903ba 0x5e0248017004a 0x11c433189010915 0x67411b81150076)) (q (w 0x774353876700ca 0x964f2865b014e 0x29c1d783070ef1 0x96c04682c08077) (w 0x16bc2d985910bc2 0x196a01dc0a70076 0x171432e80230042 0x59401380250043))) (q (q (w 0x5c0138021069e 0x18200bc6670092 0x86404800b00a6 0x262c3e184a10ddd) (w 0x134c2f883250726 0x16c408d85f50006 0x1ccc4dd80e902ee 0xa842ed86e703ba)) (q (w 0xc43c740258a4a 0x26ec00780130c32 0x2712023c5db01d2 0x189c023800302be) (w 0x3a42cd8177004a 0x176c0ee87331376 0x5e4012c5250542 0x1ccc01284a50e66)))) (q (q (q (w 0x252c32e4025802e 0x29c32d80250136 0xea012c11d004a 0x6c33b802901f6) (w 0x9c00b853b001a 0x265433540298182 0x1b9c08a8017006a 0x176c032886f0052)) (q (w 0x9c01281dd02b2 0x3400d86768053 0xa4053865d004e 0x36013802502b2) (w 0x24ec06e83ff00cd 0x1e3c0d189910c0a 0x23cc06280a3013a 0x9400681dd1216))) (q (q (w 0x1c33b400d802e 0xa602c8168804b 0xd601384450109 0xd433184a50241) (w 0x67407085c90b8e 0x594067827703ba 0xd60068017004e 0x14941e6861b026d)) (q (w 0xe6c0fd86aa8077 0x9cc03383cb07fe 0x4fc0ee83ad078e 0xec062878f027a) (w 0x3600b800d006a 0x55c29282a1008d 0xee00b828b006b 0x592023c0f1051d))))) (q (q (q (q (w 0x1bba01dc0270076 0xe043e1806902e2 0x1cec2f883250562 0x16ec0a084d3021a) (w 0x542fb85a30b5a 0x5dc00180010022 0xd42e485c70b86 0x14940ee86e70542)) (q (w 0xa2024c9bb02ae 0x40408280e500f2 0xf1403d824f0386 0x22c4086873b0952) (w 0x21c29e82d505b6 0x16b42dd81410176 0xeb419e833b1342 0x4542e385c30002))) (q (q (w 0xa8401a845d0092 0x14940ee85db0dce 0x9c0b289bb02ae 0xec00680170212) (w 0xb8c17287c28053 0x59c4d082db00fa 0x134c08681cb02be 0x18bc2fb85ad0b96)) (q (w 0x5dc0018011002a 0x17242e385c30b32 0x176c37382a1006a 0x26ec0ab852503ba) (w 0xec014802702ca 0xbaa001c00d002e 0x6c33640098012 0x11a008c6850cf2)))) (q (q (q (w 0xe14141836d0816 0x197433080110c96 0xe00180a7001a 0x83421b843d04f1) (w 0xacc00083ad0bd6 0x23fc0ee819d009e 0x594013844508e2 0x24c0134001804e)) (q (w 0x56325865a8023 0x197a008c5550022 0xe3c07181090256 0x7740ce81670b86) (w 0x197400889bb02ae 0x9c0b280010cc6 0x46325842c8003 0x29c32e80150859))) (q (q (w 0x3400b80030002 0x1bbc1c781728003 0x3c1e9802d0f5e 0xa8412884a70ca6) (w 0x1a1433688f3018a 0x1e8c48580a3014e 0xe3c0c440038a4a 0x1ebc06e86ef0212)) (q (w 0x3c1e283d30062 0x196c25386530f1e 0x23cc06282a104a2 0x29c00185250f46) (w 0x34000890b0146 0x17fc2d94003802e 0x1c6c2a0811b08a6 0xe0426487a30156)))))) (q (q (q (q (q (w 0x68c4c88067126e 0x77447980c50f1e 0x27405180a70006 0x5c00680011216) (w 0x242c05381208007 0xe00080030cc6 0x9dc12883ad0205 0x23cc062841d133a)) (q (w 0x176a007c52503ba 0x58a00ac1570156 0x182412a839f055a 0x29c11584ad0ba2) (w 0x4f403381d5002a 0x10741d6878f027e 0x3c0ee88f3018a 0x3400b80010006))) (q (q (w 0xe325865c8003 0x4cc09c83d70cdd 0x360ee81f5089a 0x2864128837d0855) (w 0x274404a8543058a 0x10c4074400f8a4a 0x340078239002b 0x149433582770542)) (q (w 0x534226400d87f6 0x4e3b3800f8026 0x29c0ab80a90542 0x40018525001a) (w 0x21140094003802e 0x3605381570152 0xe3c08a8451036d 0x4e19081df13e2)))) (q (q (q (w 0x560a880cf0029 0x9dc422800f0dcd 0x19e2007c1dd089e 0x211400780150022) (w 0x34336401184ee 0x170c218800e801b 0x211413b800d019e 0x5c00180010022)) (q (w 0x9dc12886288007 0xc479806b108a 0x594001c0170002 0x132c3d1400d804e) (w 0x26c035400f8976 0x9400083b31152 0x9c001800d0046 0x9c00381288023))) (q (q (w 0x340088493002b 0x48c010401b8006 0x1c6c45786848043 0x3c00a80ab136a) (w 0x3441ff86b0804f 0xa60fb81f1148e 0x34400982fd0f1d 0x99c035809b013a)) (q (w 0x3c05780290232 0x4400a801b004e 0x5c000800d0006 0x4400780aa8023) (w 0x400680030036 0x21b41d84001802e 0x4ac1d4886106be 0xf9447d8111121e))))) (q (q (q (q (w 0x22001c31106da 0x66c15b400986da 0x92c34d400d8cb2 0x1c4401f400f8002) (w 0x106410b826706e6 0x226c38040118002 0xc9c13385c106d2 0x199c2438001024e)) (q (w 0x4c00080188027 0x2e438c40138cce 0x4c33240158002 0x3c02183448027) (w 0xefc05b824b0dea 0xefc05b80df0002 0x2dc1a4400f8002 0x99c01f871109da))) (q (q (w 0x4c1bb800e802f 0x12040bd400f8cce 0x66143841e8027 0x53c24882590acd) (w 0x3413686f904fe 0x11b2006c00105ae 0x2dc025898d077a 0x4277800f0a76)) (q (w 0x49c13388d90e3e 0x6e2498001093a 0x25fc46d8357145d 0x3142f385950646) (w 0xa615f8760804f 0x1f72016c3630cb9 0x1d3c1e682b50c36 0xc629280c5020e)))) (q (q (q (w 0xd600080910d09 0x112c01a835b031d 0x194c24980330062 0x6c0078243018a) (w 0x71c0734031805a 0x4e44cd84730186 0x32019c44b018a 0x18dc3c685a5016e)) (q (w 0x3c29d86690b1a 0x13cc01986610002 0xfec007802d0036 0x360188493093a) (w 0x16aa002c0010009 0x36c026810d004e 0x25fc0e480050d56 0x112c06281390f7e))) (q (q (w 0x1984008865e800b 0x3c29d8335000a 0x124c016800d093a 0x5a002c6650036) (w 0x4007853b042e 0x160028377003a 0x410b892501d5 0x116c12484e70496)) (q (w 0x3e01c86ee801b 0x21ca008c0010326 0x3c4ff40178892 0x21040458592801f) (w 0x133413c83390bca 0x1f0421983cf006e 0x11c409c860d07e6 0x13bc025401b8896))))))))) (q (q (q (q (q (q (w 0x6200ec001068e 0x5bc10b818b031a 0x3200cc001024e 0x572006c001024e) (w 0x119c05982b707ea 0x153c37e829309be 0xa34319824b04d2 0x9e2c58001042e)) (q (w 0x3b407781b50025 0x218409187df00e2 0x28d41e080a5021e 0x16c09382170c66) (w 0xf2401440138002 0xa641f8403080e 0x199a016c0050cb5 0xb41cc800d801a))) (q (q (w 0x4292800e8063 0xb40938031001a 0xfec0a4400d8002 0x1cc406c400f800a) (w 0x3f2018c82f107e 0x11bc12781c100fe 0xc41ff822f0abe 0x1cc31b85a503a2)) (q (w 0x1fa400588510dbe 0x51c146812d0136 0x197410e81ff0402 0x154403a85230a66) (w 0xe5c007845b0496 0x256c10b838f0722 0x3e000800d005a 0x42c23789c90c6d)))) (q (q (q (w 0x248422880290fce 0x14944ff81250dde 0x1c1fd86670b0e 0x4002802d093a) (w 0x11451a4029801e 0x4bc27880750016 0x26c0fe820105ce 0x101c1e283cf0446)) (q (w 0x414682170806 0x5c0e180888063 0x3ac3308115025e 0xa3422d80d3062a) (w 0xc408586370002 0x256c32e821d0496 0x116c007800d005a 0x1c33480010052))) (q (q (w 0x1e240f5400d800a 0x127c251889f0b2a 0x1f9c09d85f30cc2 0x24843f6861f11fe) (w 0x149422a84530296 0x199c331870f0dde 0x1c1fd8669026a 0x220a007c001000a)) (q (w 0x101c40783cf0c2a 0x20bc3c187f30806 0xb4006800e802f 0x1401380b0801f) (w 0x1c1fd838f004f 0xa60008127000a 0x18dc51a83f50025 0x2c43318623004e))))) (q (q (q (q (w 0x49c002800707f6 0x572009c0290002 0x4bc14684df1006 0x9c2a686fd08ce) (w 0x85c058858b0a9e 0x9e000824b000a 0xa642480630be5 0x14003838f004d)) (q (w 0x33407f403187f6 0x198404f88610fbe 0xadc1fa821d0c6e 0x92c01383c10002) (w 0xfec00d80010c66 0x5c08486230342 0x3400980310cc6 0x3c002802d000e))) (q (q (w 0xb400781a10cba 0x199400280070cd2 0x1b8447c8800801b 0x85c3f182310016) (w 0x8b4036400f8002 0x85c3f1834704ae 0x1041f540138002 0x79a00bc00d005a)) (q (w 0x81200dc0010482 0x2c09780b30eae 0x3c27784ed0e02 0x42928217051a) (w 0xdc443e86690732 0x401682170a1a 0x9e0628080801f 0x26c30583a101b1)))) (q (q (q (w 0x40f7801d0536 0x584273887a803b 0x15dc00e80010026 0x9c334850911ca) (w 0x1984007865d018a 0x198c00b800d007a 0xa7c1c48246801f 0x4e000812700aa)) (q (w 0x4bc13580570055 0x16241b2800b0712 0x407b8371051a 0x760008076802f) (w 0x640b581af02f5 0x85c00d801302de 0x4e38c8001024e 0x58200cc0530285))) (q (q (w 0x17c14087df036a 0x6414b88bf056e 0x6e000810f015a 0x6c1c4801d0015) (w 0x408780ad0042 0x405c80128037 0x7612585888027 0x1972010c5090025)) (q (w 0x2e445a806f12ae 0x142433440278002 0x1982009c00d0026 0xb401e8013004e) (w 0x72009c00d001e 0xe44014401d8002 0x3ca013c785072e 0x42c31b805d0fd2)))))) (q (q (q (q (q (w 0x741c780270212 0x1bc07b849d0b12 0x42aa83fb005a 0x9e000828c803b) (w 0x9c00c86330131 0x45c00e86230c6e 0x1bc07b83710b12 0x1554016849d07f6)) (q (w 0x2fc32e401d8272 0xfec063801d0a76 0xf43308555093a 0x1bc36380f6803b) (w 0x6e091801a804f 0x293400d878b011d 0x5c2d2865d018a 0xfec33486370a12))) (q (q (w 0x188c29d849d007a 0x7401383990272 0x34009832b005a 0x410b400d801e) (w 0x4e000812e801f 0x8c200bc00105a5 0x4059401b8002 0x9e000848e803b)) (q (w 0x49a014c0010171 0x41ee402b8002 0x600080d68063 0x138400b88c71135) (w 0xd61bd83388067 0xc01bc00d0cbd 0x4441aa8a3a8007 0xde43d484e10fc6)))) (q (q (q (w 0x3c1db85830622 0xe01b8003000a 0xe6330803d076d 0xf52001c0030cc5) (w 0x22dc16e84cd006a 0x11c430683a30866 0x4e41f980010896 0xdc07a86668003)) (q (w 0x441c788f0806b 0x155400285850cb6 0x11c43e183c50a76 0xdb40508003093a) (w 0x19840158035006e 0x1554001849d0012 0x3e44cc4011806e 0x102c09c87c106da))) (q (q (w 0xee1a7866f0f9e 0xec330844b0001 0xd3c24e800d000a 0xc01b80110896) (w 0x127401b85550012 0x1b62000c6650006 0xb4418980190106 0x10840e187e509da)) (q (w 0x4c135801f0036 0xf9447d80cb0016 0x111c000850d06de 0x14ec008849d08e2) (w 0x601b8003006a 0x127400080090cc1 0x601b85550006 0x401b837f0059))))) (q (q (q (q (w 0x5c2bf88c68023 0x5428f84e11136 0x3c33983790052 0x5200bc02b000a) (w 0xac00780290066 0x660088664802b 0x6400ac3790029 0x4400b806f0a76)) (q (w 0x401b8003093a 0xe406283f28023 0x401b80110cba 0x19ca000c003000a) (w 0x5b43444011804a 0x6607a815a802f 0x6e013801d00a1 0xc24e80190a76))) (q (q (w 0x25c00d401d8002 0x1a5c0d28003093a 0x3400b801d0002 0x1c34140178002) (w 0x400280170cfe 0x1c011868c802f 0x6c1db86888037 0x440068017069e)) (q (w 0x1a32008c0050002 0x4008800d0042 0x255415d8014802f 0x4401480170142) (w 0xc24e8005001e 0x1c338400f8002 0x1a3401786888023 0x44c2c287c4802b)))) (q (q (w 0x4e40e486410626 0x241b6853b02b2 0x3c003844b0032 0xc24e8001002a) (w 0x1e1a78005001a 0x444132803101a9 0xf8c1b680cb0016 0x2c00988fb0a22)) (q (w 0xdb447d80cb043a 0x1c34b851107c6 0x12740008015001e 0x1e002800d0006) (w 0x127400a80110cc9 0x4002800d0006 0x43344003800e 0x180370466)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h32 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1337,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z401,(R u100 Z1798 100),(R Z2832 u53 53),Z4131⟩,⟨(R u79 Z773 79),(R u100 Z2043 100),(R u121 Z2979 121),(R u79 Z773 79)⟩,⟨(R u21 Z1080 21),(R u37 Z2281 37),Z3304,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1449 21),(R (R u114 Z2590 114) u116 116),Z3800⟩,⟨Z469,(R u100 Z1862 100),Z2862,Z469⟩,⟨Z921,(R u57 Z2076 57),(R Z3104 u116 116),Z921⟩,⟨(R u21 Z1133 21),(R Z2353 u14 14),Z3351,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u78 Z1532 78),(R Z2644 u116 116),Z3917⟩,⟨(R u27 (R u12 Z520 12) 27),(R u37 Z1910 37),Z2909,(R u27 (R u12 Z520 12) 27)⟩,⟨(R Z959 u17 17),Z2152,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z959 u17 17)⟩,⟨Z1180,(R u78 Z2375 78),Z3519,Z1180⟩⟩,⟨⟨(R u78 Z288 78),(R u100 Z1749 100),Z2793,(R (R Z4072 u32 32) u96 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1972 37),(R u121 Z2936 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1026,Z2219,Z3239,Z1026⟩,⟨(R u57 Z1245 57),Z2413,Z3639,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1352 27),Z2482,Z3749⟩,⟨Z405,Z1808,Z2840,Z4138⟩,⟨Z777,(R u100 Z2048 100),(R u121 Z3026 121),Z777⟩,⟨(R u85 Z1103 85),(R u101 Z2307 101),(R Z3314 u96 96),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1470 u157 157),Z2594,Z3821⟩,⟨Z479,(R (R u100 Z1869 100) u116 116),(R (R Z2883 u64 64) u184 184),Z479⟩,⟨(R u114 Z925 114),(R u121 Z2096 121),(R u57 Z3112 57),(R u114 Z925 114)⟩,⟨(R u21 Z1143 21),(R u78 Z2359 78),Z3449,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,Z1544,Z2656,Z4024⟩,⟨(R u27 Z532 27),(R u101 Z1933 101),(R u57 Z2924 57),(R u27 Z532 27)⟩,⟨(R (R Z983 u81 81) u91 91),Z2167,Z3205,(R (R Z983 u81 81) u91 91)⟩,⟨Z1201,Z2385,Z3525,Z1201⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u100 Z1753 100),(R u114 Z2797 114),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1986 101),(R u121 Z2940 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1038 u116 116),(R u100 Z2251 100),Z3260,(R Z1038 u116 116)⟩,⟨(R u121 Z1271 121),(R u79 Z2417 79),Z3647,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2486,Z3756⟩,⟨(R u65 Z434 65),(R Z1817 u97 97),Z2850,Z4152⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z2054 100),(R u121 Z3037 121),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1108 85),Z2330,Z3318,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1490 85),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z495,(R u37 Z1879 37),Z2888,Z495⟩,⟨(R Z930 u81 81),(R u121 Z2109 121),(R u121 Z3137 121),(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),Z2367,Z3491,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u27 Z1566 27),Z2753,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u12 Z566 12),(R u101 Z1941 101),(R u57 Z2928 57),(R u12 Z566 12)⟩,⟨Z996,Z2181,Z3209,Z996⟩,⟨Z1218,Z2394,Z3608,Z1218⟩⟩,⟨⟨(R u79 Z335 79),Z1765,Z2811,Z4120⟩,⟨(R u78 Z718 78),(R u101 Z2000 101),(R u121 Z2944 121),(R u78 Z718 78)⟩,⟨(R u21 Z1044 21),(R u100 Z2257 100),Z3291,(R u21 Z1044 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3663,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1441 u76 76) u91 91) u96 96),(R u121 (R u114 Z2516 114) 121),Z3774⟩,⟨Z455,(R u100 Z1849 100),(R Z2855 u117 117),Z4167⟩,⟨Z897,Z2064,(R Z3099 u116 116),Z897⟩,⟨Z1128,Z2341,Z3323,Z1128⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2639,Z3908⟩,⟨Z505,Z1905,Z2901,Z505⟩,⟨(R u27 Z945 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u27 Z945 27)⟩,⟨(R u85 Z1167 85),(R u78 Z2371 78),Z3500,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u79 Z1599 79),(R (R Z2778 u50 50) u53 53),Z4049⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 Z1960 37),(R u121 Z2932 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1227,(R Z2408 u15 15),Z3612,Z1227⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1787 u33 33) u36 36),Z2823,Z4124⟩,⟨(R u79 Z755 79),Z2025,(R u121 Z2975 121),(R u79 Z755 79)⟩,⟨(R u85 Z1060 85),(R u100 Z2266 100),Z3296,(R u85 Z1060 85)⟩,⟨Z1317,(R u79 Z2428 79),Z3670,Z1317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1338,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3745⟩,⟨Z402,(R u100 Z1799 100),Z2837,Z4132⟩,⟨(R u79 Z774 79),(R u100 Z2044 100),(R u121 (R u114 Z2980 114) 121),(R u79 Z774 79)⟩,⟨(R u21 Z1081 21),(R u37 Z2284 37),Z3307,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1452 21),(R (R u114 Z2591 114) u116 116),Z3810⟩,⟨(R u12 Z473 12),(R (R u100 Z1865 100) u116 116),Z2863,(R u12 Z473 12)⟩,⟨(R u114 Z922 114),(R u57 Z2080 57),Z3105,(R u114 Z922 114)⟩,⟨(R u21 Z1140 21),(R Z2354 u14 14),Z3388,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1533,(R Z2645 u116 116),Z4017⟩,⟨(R u12 Z521 12),(R u37 Z1911 37),(R Z2910 u116 116),(R u12 Z521 12)⟩,⟨Z969,Z2164,(R (R (R Z3181 u58 58) u64 64) u190 190),Z969⟩,⟨Z1182,Z2376,Z3521,Z1182⟩⟩,⟨⟨(R u78 Z290 78),(R u114 (R u100 Z1750 100) 114),Z2794,(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1973 37),(R u121 Z2937 121),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1029,Z2220,Z3246,Z1029⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2414,Z3641,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u27 Z1353 27),Z2483,Z3752⟩,⟨(R u1 Z408 1),Z1809,Z2841,Z4139⟩,⟨(R u12 Z795 12),(R u100 Z2049 100),(R u121 Z3027 121),(R u12 Z795 12)⟩,⟨(R u85 Z1104 85),(R u101 Z2320 101),(R Z3315 u96 96),(R u85 Z1104 85)⟩⟩,⟨⟨Z87,(R u85 Z1475 85),Z2604,Z3822⟩,⟨(R Z484 u14 14),(R (R u100 Z1870 100) u116 116),(R (R Z2884 u64 64) u184 184),(R Z484 u14 14)⟩,⟨Z926,(R u121 Z2100 121),(R u57 Z3117 57),Z926⟩,⟨(R u21 Z1144 21),Z2361,Z3471,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u78 Z1545 78),Z2665,Z4030⟩,⟨(R u79 Z551 79),(R u101 Z1934 101),(R u57 Z2925 57),(R u79 Z551 79)⟩,⟨Z989,Z2168,Z3206,Z989⟩,⟨(R Z1204 u32 32),Z2387,Z3545,(R Z1204 u32 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u114 (R u100 Z1754 100) 114),Z2799,Z4114⟩,⟨(R u78 Z651 78),(R u101 Z1987 101),(R u121 Z2941 121),(R u78 Z651 78)⟩,⟨(R Z1039 u116 116),Z2252,Z3261,(R Z1039 u116 116)⟩,⟨(R u121 Z1280 121),(R u79 Z2418 79),Z3649,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2487,Z3757⟩,⟨(R u65 Z440 65),(R u100 Z1845 100),Z2851,Z4153⟩,⟨(R u79 Z812 79),(R u100 Z2055 100),(R u121 Z3039 121),(R u79 Z812 79)⟩,⟨(R u85 Z1109 85),Z2332,Z3319,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1493 85),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨(R u78 Z502 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2893,(R u78 Z502 78)⟩,⟨Z936,(R Z2112 u97 97),(R u121 Z3138 121),Z936⟩,⟨(R u85 Z1158 85),(R u78 Z2368 78),Z3495,(R u85 Z1158 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u27 Z1571 27),Z2767,Z4039⟩,⟨(R u12 Z567 12),Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z567 12)⟩,⟨(R (R Z1010 u28 28) u148 148),Z2188,Z3210,(R (R Z1010 u28 28) u148 148)⟩,⟨Z1220,Z2399,Z3609,Z1220⟩⟩,⟨⟨(R u79 Z343 79),Z1782,Z2813,Z4121⟩,⟨(R u78 Z720 78),Z2009,(R u121 Z2945 121),(R u78 Z720 78)⟩,⟨(R u21 Z1046 21),(R u100 Z2260 100),Z3292,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2425,Z3665,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1443 u76 76) u91 91) u96 96),(R u114 Z2586 114),Z3793⟩,⟨Z459,(R u100 Z1855 100),(R Z2856 u117 117),Z459⟩,⟨(R (R Z906 u17 17) u50 50),(R u57 Z2067 57),(R Z3100 u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨Z1129,Z2343,Z3325,Z1129⟩⟩,⟨⟨(R u65 Z116 65),Z1518,(R Z2641 u116 116),Z3911⟩,⟨Z512,(R u37 Z1906 37),(R Z2906 u116 116),Z512⟩,⟨(R u27 Z953 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158,(R u27 Z953 27)⟩,⟨(R u85 Z1168 85),Z2372,Z3501,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1601 u91 91) u96 96),(R u114 Z2790 114),(R (R Z4068 u32 32) u96 96)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1961 37),(R u121 Z2933 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1235,Z2409,Z3613,Z1235⟩⟩,⟨⟨Z353,(R (R Z1788 u33 33) u36 36),Z2824,Z4126⟩,⟨(R u79 Z756 79),Z2031,(R u121 Z2976 121),(R u79 Z756 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2272 u76 76),Z3298,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1328,Z2435,Z3690,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1339,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨Z403,(R u100 Z1800 100),Z2838,Z4134⟩,⟨(R u79 Z775 79),Z2045,(R u121 (R u114 Z2981 114) 121),(R u79 Z775 79)⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),(R Z3312 u96 96),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),(R u114 Z2592 114),Z3816⟩,⟨(R u12 Z474 12),(R (R u100 Z1867 100) u116 116),(R (R Z2880 u64 64) u184 184),(R u12 Z474 12)⟩,⟨Z923,(R Z2086 u33 33),(R u57 Z3106 57),Z923⟩,⟨(R u21 Z1141 21),Z2356,Z3417,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1536 78),Z2652,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u37 Z1913 37),(R Z2911 u116 116),(R u27 (R u12 Z522 12) 27)⟩,⟨Z972,Z2165,(R (R (R Z3184 u58 58) u64 64) u190 190),Z972⟩,⟨Z1189,Z2382,Z3522,Z1189⟩⟩,⟨⟨(R u78 Z291 78),(R u100 Z1751 100),Z2795,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1974 37),(R u121 Z2938 121),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1036,Z2221,Z3258,Z1036⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u79 Z2415 79),Z3644,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R u27 Z1358 27),Z2484,Z3754⟩,⟨(R u1 Z421 1),Z1810,Z2842,Z4140⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z2050 100),(R u121 Z3028 121),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1106 85),Z2325,(R Z3316 u96 96),(R u85 Z1106 85)⟩⟩,⟨⟨Z88,(R u85 Z1484 85),Z2610,Z3823⟩,⟨(R u78 Z491 78),(R u37 Z1873 37),(R (R Z2885 u64 64) u184 184),(R u78 Z491 78)⟩,⟨(R u114 Z927 114),(R u121 Z2102 121),(R u57 Z3118 57),(R u114 Z927 114)⟩,⟨(R Z1154 u151 151),(R u78 Z2362 78),Z3473,(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z155 12),(R u78 Z1546 78),(R (R Z2670 u36 36) u50 50),Z4032⟩,⟨(R u79 Z556 79),(R u101 Z1937 101),(R u57 Z2926 57),(R u79 Z556 79)⟩,⟨Z992,Z2169,Z3207,Z992⟩,⟨Z1214,Z2388,Z3598,Z1214⟩⟩,⟨⟨Z333,(R u114 Z1755 114),(R Z2803 u117 117),Z4115⟩,⟨(R u78 Z702 78),(R u101 Z1996 101),(R u121 Z2942 121),(R u78 Z702 78)⟩,⟨(R Z1040 u116 116),(R u100 Z2254 100),Z3262,(R Z1040 u116 116)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2420,Z3651,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2488,Z3767⟩,⟨(R u65 Z449 65),(R u100 Z1846 100),Z2852,Z4163⟩,⟨Z883,(R u100 Z2056 100),Z3052,Z883⟩,⟨(R u85 Z1111 85),Z2335,Z3321,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1496,(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨(R u78 Z503 78),(R u101 Z1895 101),Z2899,(R u78 Z503 78)⟩,⟨(R u27 Z941 27),Z2117,(R u121 Z3143 121),(R u27 Z941 27)⟩,⟨(R u85 Z1159 85),Z2369,Z3496,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1577 u15 15) u32 32),Z2768,Z4041⟩,⟨(R u12 Z570 12),Z1958,(R u121 Z2930 121),(R u12 Z570 12)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1221,(R Z2404 u15 15),Z3610,Z1221⟩⟩,⟨⟨(R u79 Z344 79),Z1783,Z2814,Z4122⟩,⟨(R u78 Z721 78),Z2011,(R u121 Z2973 121),(R u78 Z721 78)⟩,⟨(R u21 Z1050 21),Z2261,Z3293,(R u21 Z1050 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3666,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R u114 Z2588 114) u116 116),Z3794⟩,⟨(R u12 Z462 12),(R u100 Z1857 100),Z2859,(R u12 Z462 12)⟩,⟨(R (R Z908 u17 17) u50 50),(R u57 Z2070 57),(R Z3102 u116 116),(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1130 21),Z2346,Z3327,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1521 u14 14) u32 32),(R Z2642 u116 116),Z3914⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 Z1907 37),(R Z2907 u116 116),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u27 Z954 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3178,(R u27 Z954 27)⟩,⟨(R u85 Z1170 85),(R u78 Z2373 78),Z3505,(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1712,(R u114 Z2791 114),(R (R Z4069 u32 32) u96 96)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1969 37),(R u121 Z2934 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1017,Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1017⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2411,Z3632,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z376 u136 136),(R u100 Z1796 100),Z2826,Z4129⟩,⟨(R u79 Z771 79),(R Z2033 u36 36),(R u121 (R u114 Z2977 114) 121),(R u79 Z771 79)⟩,⟨(R u21 Z1077 21),Z2276,Z3301,(R u21 Z1077 21)⟩,⟨Z1335,Z2437,Z3701,Z1335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1340,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3747⟩,⟨Z404,(R u100 Z1801 100),Z2839,Z4137⟩,⟨(R u79 Z776 79),Z2046,(R u121 Z2982 121),(R u79 Z776 79)⟩,⟨(R u21 Z1085 21),(R u101 Z2304 101),(R Z3313 u96 96),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),(R (R u114 Z2593 114) u116 116),Z3820⟩,⟨(R u12 Z475 12),(R (R u100 Z1868 100) u116 116),(R (R Z2881 u64 64) u184 184),(R u12 Z475 12)⟩,⟨(R u114 Z924 114),(R u121 Z2093 121),(R u57 Z3111 57),(R u114 Z924 114)⟩,⟨(R u21 Z1142 21),Z2358,Z3445,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1543 78),Z2654,Z4023⟩,⟨(R u27 Z528 27),(R u101 Z1932 101),(R u57 Z2923 57),(R u27 Z528 27)⟩,⟨Z981,Z2166,Z3199,Z981⟩,⟨Z1195,Z2383,Z3524,Z1195⟩⟩,⟨⟨(R Z296 u69 69),(R u114 (R u100 Z1752 100) 114),(R u114 Z2796 114),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1985 101),(R u121 Z2939 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1037 u116 116),Z2222,Z3259,(R Z1037 u116 116)⟩,⟨(R u121 Z1268 121),Z2416,Z3645,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2485,Z3755⟩,⟨(R Z429 u137 137),Z1811,Z2849,Z4150⟩,⟨(R u79 (R u78 Z805 78) 79),Z2051,(R u121 Z3036 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1107 85),Z2329,Z3317,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),Z2613,Z3825⟩,⟨(R u78 Z492 78),(R u37 Z1875 37),Z2887,(R u78 Z492 78)⟩,⟨(R u114 Z929 114),(R u121 Z2106 121),(R u121 Z3132 121),(R u114 Z929 114)⟩,⟨(R u85 Z1156 85),(R u78 Z2365 78),Z3488,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1553,(R (R Z2671 u36 36) u50 50),Z4033⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 Z1939 101),(R u57 Z2927 57),(R (R Z562 u76 76) u91 91)⟩,⟨Z993,Z2170,Z3208,Z993⟩,⟨Z1215,Z2390,Z3601,Z1215⟩⟩,⟨⟨(R u79 Z334 79),(R u114 Z1758 114),Z2806,Z4117⟩,⟨(R u78 Z715 78),(R u101 Z1998 101),(R u121 Z2943 121),(R u78 Z715 78)⟩,⟨(R Z1041 u116 116),Z2255,Z3263,(R Z1041 u116 116)⟩,⟨Z1288,(R u79 Z2421 79),Z3661,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1435,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3769⟩,⟨(R u65 Z450 65),(R u100 Z1848 100),(R Z2853 u117 117),Z4166⟩,⟨Z894,Z2061,Z3085,Z894⟩,⟨(R u85 Z1112 85),Z2340,Z3322,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1500,(R (R Z2619 u59 59) u179 179),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u78 Z504 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2900,(R u78 Z504 78)⟩,⟨(R u27 Z944 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3144 121),(R u27 Z944 27)⟩,⟨(R u85 Z1166 85),(R u78 Z2370 78),Z3498,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u79 Z1595 79),(R (R Z2776 u50 50) u53 53),Z4048⟩,⟨(R u12 Z576 12),(R u37 Z1959 37),(R u121 Z2931 121),(R u12 Z576 12)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1224,(R Z2406 u15 15),Z3611,Z1224⟩⟩,⟨⟨(R u79 Z346 79),Z1785,Z2815,Z4123⟩,⟨(R u78 Z723 78),Z2019,(R u121 (R u114 Z2974 114) 121),(R u78 Z723 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2263 100),Z3295,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3668,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1447,(R (R u114 Z2589 114) u116 116),Z3795⟩,⟨(R u12 Z463 12),(R u100 Z1859 100),Z2860,(R u12 Z463 12)⟩,⟨Z920,(R u57 Z2074 57),(R Z3103 u116 116),Z920⟩,⟨(R u21 Z1131 21),(R Z2351 u14 14),Z3328,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1524 u14 14) u32 32),(R Z2643 u116 116),Z3916⟩,⟨(R u12 Z516 12),(R u37 Z1908 37),(R Z2908 u116 116),(R u12 Z516 12)⟩,⟨(R u27 Z956 27),Z2148,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u27 Z956 27)⟩,⟨(R u85 Z1171 85),(R u78 Z2374 78),Z3517,(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1735 u33 33) u36 36) u50 50),(R u114 Z2792 114),(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1970 37),(R u121 Z2935 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1023,Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1023⟩,⟨(R u57 Z1242 57),(R u79 Z2412 79),Z3633,(R u57 Z1242 57)⟩⟩,⟨⟨Z400,(R u100 Z1797 100),(R Z2829 u53 53),Z4130⟩,⟨(R u79 Z772 79),(R u100 Z2042 100),(R u121 Z2978 121),(R u79 Z772 79)⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3302,(R u21 Z1078 21)⟩,⟨Z1336,Z2439,Z3703,Z1336⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
