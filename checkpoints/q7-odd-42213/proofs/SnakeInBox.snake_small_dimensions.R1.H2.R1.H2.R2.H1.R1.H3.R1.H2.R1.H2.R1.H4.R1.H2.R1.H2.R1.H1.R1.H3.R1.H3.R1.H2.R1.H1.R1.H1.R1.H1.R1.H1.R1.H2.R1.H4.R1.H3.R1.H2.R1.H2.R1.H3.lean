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
private def s2596469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683734) (lf 57349) (lf 57349)) (lf 4228243471) (lf 121510599237781) (lf 8389615707)) (node (lf 13758472325) (lf 12416622761) (lf 69825498701915) (lf 9482770506747171700960)) (node (lf 2214780949) (lf 1614019) (lf 62129454243881) (lf 3260747)) (node (lf 3154436103) (lf 14832738445) (lf 508967238012370992) (lf 16107462768))) (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 62125695639569) (lf 15101272277) (lf 68727664902236)) (node (lf 2951695233922430500872) (lf 68723570860085) (lf 1144037465621479630) (lf 3244315)) (node (lf 14698373275) (lf 56630687948871) (lf 68727060930605) (lf 3244383)) (node (lf 468396903785332744) (lf 14966972615) (lf 1007715) (lf 139649252048936))) (node (node (lf 4764803079) (lf 8855234388183685070992) (lf 14698569883) (lf 69826438225983)) (node (lf 3025491222364862709779) (lf 139100905971885) (lf 1153045214430691536) (lf 3260711)) (node (lf 999903581216882830) (lf 118761216065732) (lf 62129856897103) (lf 3260783)) (node (lf 1433773) (lf 16174948559) (lf 2056419) (lf 1597526))) (node (node (lf 1140924423) (lf 99517816152213) (lf 139103053766869) (lf 141304358969585)) (node (lf 14295408787) (lf 17248542905) (lf 57731273252903) (lf 3309887)) (node (lf 10773132750418740527108) (lf 1925327) (lf 140203773452495) (lf 15771762704)) (node (lf 11879686309) (lf 5704933395) (lf 16443416757) (lf 14227783764)))) (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 8117540287063797563540) (lf 17114833147)) (node (lf 9731956871) (lf 136351858458792) (lf 69825364451415) (lf 3227907)) (node (lf 2147663892) (lf 1613893) (lf 1621361843598311464) (lf 3211601)) (node (lf 96218610196615) (lf 5436465223) (lf 132507192107185) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 17046683755) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 136354476007636) (lf 141304224653533)) (node (lf 114908697059469) (lf 12685107381) (lf 53332689952801) (lf 3211553)) (node (lf 14832607373) (lf 15503843527) (lf 16980517101) (lf 3342687)) (node (lf 101716705222823) (lf 14966972559) (lf 811059) (lf 12080300084))) (node (node (lf 4765048839) (lf 3557187603) (lf 68725987057755) (lf 69826371108926)) (node (lf 14161207443) (lf 8523341883) (lf 15906660517) (lf 3244331)) (node (lf 319523) (lf 118761216065672) (lf 69826438291535) (lf 3252619)) (node (lf 1433763) (lf 15101206733) (lf 1859763) (lf 15436636262))) (node (node (lf 9740061023700435124228) (lf 6936804533563976614036) (lf 139103322218709) (lf 17249067249)) (node (lf 14295670933) (lf 17248526513) (lf 495453140528414758) (lf 3195205)) (node (lf 12148088997) (lf 1679437) (lf 8855513644349823500462) (lf 139647641436176)) (node (lf 11611185293) (lf 14698586323) (lf 2039929) (lf 15772319828)))) (node (node (node (node (lf 1335431) (lf 15435915366) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 9003002018649834291348) (lf 17114816699)) (node (lf 11745222791) (lf 8254890043) (lf 12913288357382577635406) (lf 3326211)) (node (lf 1269787) (lf 1679557) (lf 876643) (lf 3227987)) (node (lf 783718705347707014) (lf 7449731143) (lf 141303419347121) (lf 11274993704))) (node (node (node (lf 11074117765) (lf 139654083887216) (lf 11074117765) (lf 11074117765)) (lf 11879686313) (lf 8255152219) (lf 9445872513900345131196)) (node (lf 936828446616682632) (lf 16980091067) (lf 53332622835744) (lf 3326241)) (node (lf 120958896783500) (lf 1035941177349128326) (lf 139104396091565) (lf 3342691)) (node (lf 828755251310133384) (lf 62128917192783) (lf 2056437) (lf 15772057652))) (node (node (lf 10134610055) (lf 12148170899) (lf 68725987057741) (lf 9445881521099733975230)) (node (lf 5704425491) (lf 17114325179) (lf 129757540286628) (lf 3178801)) (node (lf 1368227) (lf 745551) (lf 110621361578709332567638062) (lf 92368640737296)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 2040053) (lf 16107044931))) (node (node (lf 9731907717) (lf 9002857884217955877012) (lf 16980386013) (lf 17249050873)) (node (lf 188435) (lf 140750240579768) (lf 131407143297191) (lf 3211591)) (node (lf 12148056197) (lf 6241755205) (lf 62129856946281) (lf 1597603)) (node (lf 8707709976289488437388) (lf 51132995624981) (lf 1153058410315284696) (lf 139652204838996)))) (node (node (node (node (lf 873787397950718084) (lf 138553901154406) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 51682885648406) (lf 68727732019293)) (node (lf 1187857) (lf 12550824091) (lf 15101321423) (lf 3178765)) (node (lf 1269907) (lf 14295867589) (lf 1925347) (lf 3277149)) (node (lf 57727112241189) (lf 14027448519) (lf 1085498367919390896) (lf 15771959336))) (node (node (lf 7231862348606289805445) (lf 11879653521) (lf 14967087323) (lf 9445872510601273245884)) (node (lf 936845489248239752) (lf 1548461) (lf 1013431976714764496) (lf 3326245)) (node (lf 104463940632718) (lf 14564253833) (lf 15906480301) (lf 3309933)) (node (lf 483373) (lf 62128917192721) (lf 2056439) (lf 139650057355316))) (node (node (lf 13355901063) (lf 32988906012692) (lf 12839492372788973043788) (lf 141304359002361)) (node (lf 5704687637) (lf 17114325179) (lf 1892455) (lf 3309885)) (node (lf 29140078370853) (lf 1679555) (lf 132507192058031) (lf 9664380944)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 16980549845) (lf 16912449603))) (node (node (lf 1207006484530044932) (lf 4161159206) (lf 16980353229) (lf 141303956250849)) (node (lf 712727) (lf 565315) (lf 1108012517094375590) (lf 3342663)) (node (lf 56628003282983) (lf 15906513101) (lf 62129722499121) (lf 15033720928)) (node (lf 7449485359) (lf 46734747664404) (lf 1153058410315055288) (lf 1925206))))) (node (node (node (node (node (lf 155653) (lf 126458870415456) (lf 155653) (lf 155653)) (lf 7449600047) (lf 134704738771093) (lf 8389615675)) (node (lf 918828891648401540) (lf 16711622837) (lf 53332690001999) (lf 3162371)) (node (lf 1543675913) (lf 1630403) (lf 66527500754985) (lf 3293515)) (node (lf 6912598055) (lf 15906480269) (lf 508966138500743216) (lf 16644333688))) (node (node (node (lf 2483134469) (lf 16644923512) (lf 2483134469) (lf 2483134469)) (lf 11215841098488869093392) (lf 136904298930389) (lf 68727664902204)) (node (lf 2951695242168969052172) (lf 68723570810925) (lf 1843297) (lf 3293467)) (node (lf 14832328853) (lf 56630687883271) (lf 68726792233005) (lf 3277151)) (node (lf 468400752277372936) (lf 16040714439) (lf 1007699) (lf 12080144436))) (node (node (lf 2617368583) (lf 1466419) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 10134659219) (lf 16980091061) (lf 1859683) (lf 3309863)) (node (lf 6509830161) (lf 972891882010476680) (lf 62129856897071) (lf 3285391)) (node (lf 1417379) (lf 14027448465) (lf 2056403) (lf 15033172035))) (node (node (lf 2751537159) (lf 103916265447589) (lf 14832853205) (lf 141304358969569)) (node (lf 117110136283283) (lf 17248542897) (lf 56631493189671) (lf 3326271)) (node (lf 99517413531813) (lf 1794243) (lf 140203773452463) (lf 131951059927056)) (node (lf 12685025453) (lf 6107619411) (lf 17114800375) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 136354475212896) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 9003002018649834406036) (lf 16980599003)) (node (lf 113809185431687) (lf 1531963) (lf 69825364418639) (lf 3252619)) (node (lf 1476558856) (lf 46734412128261) (lf 1925227) (lf 3244369)) (node (lf 127005338443943) (lf 6376005711) (lf 141303419363537) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 11879702673) (lf 1794139) (lf 141304224653501)) (node (lf 114908697059465) (lf 1548475) (lf 53332555735073) (lf 3244321)) (node (lf 103364428988556) (lf 13893165191) (lf 16175177933) (lf 3162467)) (node (lf 101716705222821) (lf 16040714383) (lf 679987) (lf 123157382692916))) (node (node (lf 10134560903) (lf 483379) (lf 68725718605909) (lf 141304358887647)) (node (lf 14161240211) (lf 8523341871) (lf 15906414757) (lf 3260715)) (node (lf 417827) (lf 118761216049288) (lf 69826438291503) (lf 3187075)) (node (lf 1532079) (lf 16174948557) (lf 1728691) (lf 1925187))) (node (node (lf 92918464454791) (lf 9002857885867424759972) (lf 15101305045) (lf 17249067233)) (node (lf 117110136283269) (lf 17248493745) (lf 468430992672604198) (lf 3227973)) (node (lf 11342749829) (lf 5436448837) (lf 9372026984762365821102) (lf 11275624488)) (node (lf 15906218149) (lf 14295916691) (lf 141303956299993) (lf 131955623329876)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 52232641470535) (lf 16846119099)) (node (lf 13892706439) (lf 4228341787) (lf 140202833862875) (lf 3350935)) (node (lf 155035032051730) (lf 1745093) (lf 1007723) (lf 3277139)) (node (lf 1035923583015338118) (lf 7449862223) (lf 132507057660081) (lf 123156577386536))) (node (node (node (lf 11074183301) (lf 138555109113976) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 6376087635) (lf 9445872513900345000124)) (node (lf 7674638247921714299016) (lf 12685058221) (lf 53332488618016) (lf 3178789)) (node (lf 120958896734348) (lf 14564253893) (lf 132507057627309) (lf 3211625)) (node (lf 828759099802173576) (lf 53331750412305) (lf 2007267) (lf 131953475846196))) (node (node (lf 11208351879) (lf 1482805) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 46732801122323) (lf 1564847) (lf 134155586797732) (lf 3211569)) (node (lf 1466531) (lf 876635) (lf 110621361574202983892762670) (lf 98965710602256)) (node (lf 1417261) (lf 16175079633) (lf 16712114389) (lf 16107724912))) (node (node (lf 11342520453) (lf 9002857885867424645268) (lf 139103053717709) (lf 141304224686305)) (node (lf 5838659603) (lf 140750240579760) (lf 1108016365720846534) (lf 3227975)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 62129856946257) (lf 14228414548)) (node (lf 1433647) (lf 51132995510293) (lf 1153058410315284664) (lf 15033172054)))) (node (node (node (node (lf 1089541) (lf 139653412798566) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 47834259308566) (lf 68727732019261)) (node (lf 26940249612297) (lf 16845856923) (lf 17114603743) (lf 3260685)) (node (lf 1532059) (lf 117111747289221) (lf 2056427) (lf 3293533)) (node (lf 26940786663433) (lf 14966989007) (lf 9445818464107209818288) (lf 131952670539816))) (node (node (lf 1105927) (lf 16174686377) (lf 16846135515) (lf 2089087)) (node (lf 1204243) (lf 16980091053) (lf 1153045214564942040) (lf 3162407)) (node (lf 122058542629014) (lf 14564335813) (lf 9298240007368015970476) (lf 3342701)) (node (lf 483375) (lf 12396644407632502292496) (lf 2023651) (lf 14227767363))) (node (node (lf 13356032135) (lf 29140413874196) (lf 123709890978005) (lf 141304359002353)) (node (lf 46732801122309) (lf 17114325167) (lf 57731273482279) (lf 3211583)) (node (lf 24741763391493) (lf 1794253) (lf 140203907735759) (lf 123154966773776)) (node (lf 4094009381) (lf 1728595) (lf 16980549813) (lf 16913031292))) (node (node (lf 9731940485) (lf 4161159190) (lf 9298167940976811344076) (lf 17249018097)) (node (lf 5838659603) (lf 581699) (lf 1108016365720617126) (lf 3162443)) (node (lf 2751782919) (lf 14832738501) (lf 508967238281003088) (lf 15436374118)) (node (lf 4228243495) (lf 50583239688212) (lf 1153058410180837560) (lf 16107044950))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 4058562945784431820814) (lf 134705007206549) (lf 8523833435)) (node (lf 1171471) (lf 136901614280873) (lf 69825498701911) (lf 3187075)) (node (lf 2214780937) (lf 1728707) (lf 66528037642281) (lf 3342667)) (node (lf 6912532487) (lf 8707854109071898083468) (lf 141303419363565) (lf 16912769148))) (node (node (node (lf 2483200005) (lf 16912449643) (lf 2483200005) (lf 2483200005)) (lf 11216124826914795126824) (lf 16711885013) (lf 68727664771132)) (node (lf 2951695242168969052168) (lf 1423171021246464044) (lf 53332690051153) (lf 3326235)) (node (lf 14832328845) (lf 12027664488512300269574) (lf 13429734148749316948012) (lf 3293535)) (node (lf 468400752277356552) (lf 13893165199) (lf 1007667) (lf 13087703092))) (node (node (lf 2617434119) (lf 434227) (lf 1810525) (lf 69827176546366)) (node (lf 14161191059) (lf 16980091053) (lf 13060772241828601151522) (lf 3162411)) (node (lf 158336117121040) (lf 114362498449544) (lf 69826572574799) (lf 3309935)) (node (lf 1532077) (lf 132506252353743) (lf 2056371) (lf 15033983072))) (node (node (lf 2751537157) (lf 101716973625493) (lf 16980353243) (lf 17249067257)) (node (lf 12147925125) (lf 12685090993) (lf 61029808136231) (lf 3350935)) (node (lf 11611218085) (lf 1925339) (lf 131407143362735) (lf 136349106503696)) (node (lf 15906250925) (lf 5839151123) (lf 16712130791) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 138553498501216) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 9002984002601856041108) (lf 16980598971)) (node (lf 11745239183) (lf 4228358203) (lf 12913153249393756520526) (lf 3260675)) (node (lf 2147663880) (lf 1459208065340948484) (lf 893035) (lf 3342673)) (node (lf 127004935774343) (lf 7449747535) (lf 141303419363505) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 136355548954736) (lf 11074084997) (lf 11074084997)) (lf 16174686383) (lf 6376104027) (lf 139104127525053)) (node (lf 97316510998665) (lf 16980091067) (lf 53332622934096) (lf 3277089)) (node (lf 120956615032972) (lf 15503777927) (lf 16175177901) (lf 3228003)) (node (lf 828759099802173604) (lf 8781650092566125265038) (lf 67076786634802) (lf 126455917625396))) (node (node (lf 11208302727) (lf 417811) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 1220629) (lf 1432213954964701230) (lf 134156258132164) (lf 3309867)) (node (lf 811043) (lf 647245) (lf 69826438094895) (lf 3219847)) (node (lf 1925295) (lf 14027432081) (lf 9224480056518695862450) (lf 1597547))) (node (node (lf 9731907719) (lf 9002857885867424759956) (lf 139103322218701) (lf 141304224751857)) (node (lf 954862087049461892) (lf 104466222612656) (lf 495453140528185382) (lf 3293509)) (node (lf 12148121765) (lf 6241787981) (lf 9372022478413690945710) (lf 12080930868)) (node (lf 15906349229) (lf 981901281160872082) (lf 141303956299961) (lf 136353669906516)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 52232641372183) (lf 9372081034554964132026)) (node (lf 13892968591) (lf 4501284810151336230938) (lf 15101321435) (lf 3178761)) (node (lf 155037179535378) (lf 14295801989) (lf 1941739) (lf 3178845)) (node (lf 1384489) (lf 6375989263) (lf 1153054011731837136) (lf 126455112319016))) (node (node (node (lf 13221666949) (lf 139654620758136) (lf 13221666949) (lf 13221666949)) (lf 11879686289) (lf 8255168603) (lf 9445872513899808129212)) (node (lf 936845489248256140) (lf 1548469) (lf 141302345490653) (lf 3227941)) (node (lf 12819062935) (lf 13356277897) (lf 16980484301) (lf 3228009)) (node (lf 828759099802157192) (lf 62127843434513) (lf 2007251) (lf 136351522422836))) (node (node (lf 13355835527) (lf 33538661720085) (lf 12839366271999406669900) (lf 9445881518900173848766)) (node (lf 3556941829) (lf 17114325167) (lf 1099008066618687652) (lf 3260721)) (node (lf 1859747) (lf 12175328519692063703106) (lf 140203907735783) (lf 13087408144)) (node (lf 3288703013) (lf 15101206673) (lf 16712114357) (lf 16643981379))) (node (node (lf 11342585993) (lf 4228276263) (lf 14832804045) (lf 17249050865)) (node (lf 188423) (lf 140750240546992) (lf 1108016365720846502) (lf 3260743)) (node (lf 1368103) (lf 7315628109) (lf 62129856946225) (lf 704547)) (node (lf 3288719399) (lf 50583239802948) (lf 9445854497302812229816) (lf 15435874390)))) (node (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 62125695688721) (lf 51682885550102) (lf 68727731888189)) (node (lf 44532435656713) (lf 9224227824150620029082) (lf 17114587355) (lf 3293455)) (node (lf 1794203) (lf 14295801989) (lf 1941613) (lf 3342685)) (node (lf 216195324652584968) (lf 16040730831) (lf 1153054011731607728) (lf 136350717116456))) (node (node (lf 1543577607) (lf 132503030800529) (lf 14832853147) (lf 69827243663455)) (node (lf 1543675923) (lf 2072765) (lf 1153045214564942032) (lf 3211559)) (node (lf 122058542629006) (lf 14564237449) (lf 1957999) (lf 3211631)) (node (lf 876603) (lf 12396716465226540220432) (lf 2023635) (lf 14228676692))) (node (node (lf 7305658333200028598407) (lf 32988905898004) (lf 139103322218715) (lf 141304359002337)) (node (lf 10182981059645083369476) (lf 12819341489) (lf 61029942616135) (lf 3244351)) (node (lf 29139809902597) (lf 1925325) (lf 140203907735727) (lf 126453501706256)) (node (lf 7315234853) (lf 5839167571) (lf 2007253) (lf 17046683715))) (node (node (lf 11611021453) (lf 3355754518) (lf 1826911) (lf 17249018081)) (node (lf 5838659591) (lf 680003) (lf 9076870067985174806694) (lf 3195211)) (node (lf 6912548903) (lf 15906480325) (lf 508967238281003056) (lf 1335403)) (node (lf 3154436111) (lf 117112149942421) (lf 2056315) (lf 16643981398))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772418144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 9003002018649834406084) (lf 8523833403)) (node (lf 1216014783430647814) (lf 16711622825) (lf 69825498701903) (lf 3195139)) (node (lf 2214764553) (lf 1859779) (lf 1621357445551800360) (lf 3178833)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 132507192107217) (lf 17046986878))) (node (node (node (lf 4630683653) (lf 16913358972) (lf 4630683653) (lf 4630683653)) (lf 11879702697) (lf 16711950553) (lf 68726725247036)) (node (lf 2951695242168969035784) (lf 1423205656064114732) (lf 53332690051105) (lf 3178785)) (node (lf 12684796045) (lf 12027736546106338197510) (lf 13429788191944845393964) (lf 3318163)) (node (lf 101716168335525) (lf 16040845519) (lf 811091) (lf 116560312827956))) (node (node (lf 4764917767) (lf 3959857203) (lf 53332555817045) (lf 69827176415294)) (node (lf 10403111059) (lf 1564735) (lf 1892579) (lf 3195179)) (node (lf 303139) (lf 118760544960648) (lf 69826572574767) (lf 3342703)) (node (lf 1925293) (lf 132505178595473) (lf 1859795) (lf 15435874371))) (node (node (lf 2751602697) (lf 103915996881045) (lf 123709890928845) (lf 141304358904033)) (node (lf 14295408773) (lf 17248526521) (lf 495453140528414790) (lf 3178821)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 140203773255855) (lf 138548129792016)) (node (lf 12684992677) (lf 102157552558725185994768402) (lf 17114783975) (lf 14227955796)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 9003002017000365523092) (lf 17114816731)) (node (lf 13892722831) (lf 4094124083) (lf 12913288357932669026382) (lf 3293443)) (node (lf 2147647496) (lf 14295867589) (lf 909419) (lf 3162451)) (node (lf 127005338427527) (lf 6375989319) (lf 141303419347153) (lf 116559507521576))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 6241869907) (lf 9445872513900345131228)) (node (lf 792713258540826760) (lf 139100906021045) (lf 53332622934048) (lf 3293473)) (node (lf 120958896783508) (lf 127007486173319) (lf 139104396091597) (lf 3309923)) (node (lf 792726454291169416) (lf 1712209) (lf 2023669) (lf 12080472116))) (node (node (lf 13355786375) (lf 12550840499) (lf 68725987057749) (lf 9445881521099734106302)) (node (lf 3556941843) (lf 1564859) (lf 134156258132132) (lf 3326251)) (node (lf 1351843) (lf 745549) (lf 110620845065368920025317422) (lf 10939924496)) (node (lf 1925307) (lf 132506252353741) (lf 16980582645) (lf 1925315))) (node (node (lf 11342520455) (lf 9002839869819446395028) (lf 15101305037) (lf 141304224751841)) (node (lf 1237015) (lf 1153025970829459632) (lf 127008828350631) (lf 3342661)) (node (lf 11611185285) (lf 7315529805) (lf 1974385) (lf 1335363)) (node (lf 15906218125) (lf 1744981) (lf 136905775325369) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 51682885648454) (lf 2072701)) (node (lf 927837190414786694) (lf 12819341499) (lf 140202833862863) (lf 3326217)) (node (lf 155037179789339) (lf 1613957) (lf 1958123) (lf 3244381)) (node (lf 22542605918217) (lf 7449731087) (lf 1153054011731837104) (lf 11275165736))) (node (node (node (lf 13221798021) (lf 139654889193596) (lf 13221798021) (lf 13221798021)) (lf 16174686381) (lf 4501428942933745877018) (lf 9335178535360133824700)) (node (lf 936845489248256136) (lf 16980091061) (lf 9445746397716005191888) (lf 3309861)) (node (lf 14966546583) (lf 14564335815) (lf 16980484269) (lf 3178861)) (node (lf 385069) (lf 62128917192781) (lf 2007219) (lf 138550545711156))) (node (node (lf 11208417415) (lf 32988906012708) (lf 12839492374438441861196) (lf 9408965512754617893054)) (node (lf 5704425477) (lf 2089151) (lf 134156257886372) (lf 3178813)) (node (lf 1351717) (lf 1695949) (lf 132507192058063) (lf 116557896908816)) (node (lf 4094042157) (lf 16174948497) (lf 2072821) (lf 16644595832))) (node (node (lf 1155085) (lf 4228177943) (lf 16980353237) (lf 17249050849)) (node (lf 5838659591) (lf 140750106329264) (lf 1071983720075411622) (lf 3293511)) (node (lf 3154452519) (lf 14832771277) (lf 62129856716849) (lf 1335382)) (node (lf 4228259887) (lf 50583239802900) (lf 1121531563521802424) (lf 876630)))) (node (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 423386199232135190) (lf 68726792364093)) (node (lf 2951623176328392572936) (lf 1548349) (lf 17114587343) (lf 3277077)) (node (lf 12550627475) (lf 1630279) (lf 68727060930637) (lf 3211615)) (node (lf 468400752277372964) (lf 14027448463) (lf 1153054011597390000) (lf 138549740404776))) (node (node (lf 2617319431) (lf 16174686353) (lf 14967070875) (lf 69827243532351)) (node (lf 5570207763) (lf 12685058221) (lf 1153045214564909264) (lf 3227943)) (node (lf 122058542596238) (lf 14564335753) (lf 69826572574823) (lf 3244399)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 2023603) (lf 704579))) (node (node (lf 1122313) (lf 101716973740197) (lf 15101305051) (lf 17249067261)) (node (lf 12147925139) (lf 12819308721) (lf 61029942616103) (lf 3277119)) (node (lf 10773096719422698307588) (lf 1695939) (lf 132507191861423) (lf 9664552976)) (node (lf 7315365933) (lf 6107603027) (lf 2007221) (lf 17047249022))) (node (node (lf 13758505101) (lf 4161060886) (lf 53332690034775) (lf 17248952545)) (node (lf 10134634630) (lf 811075) (lf 66528037642343) (lf 3244363)) (node (lf 56627600613383) (lf 15906611405) (lf 508967238280806448) (lf 1925283)) (node (lf 7449468967) (lf 134705007239381) (lf 8523849851) (lf 16912449622))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20e61908483082d 0x9ca41dc4770c6d 0x59c134c2690b6e 0x17fc323427381ca) (w 0x20f61ee84188b6f 0x20fe31085a307e9 0xb44420c2d503a1 0x210e2d1864685a3)) (q (w 0x18d631c85b10c69 0x91431cc0d904b1 0x13ac2d4827c908b 0x13442d984d6908f) (w 0xb2c0bb827889a3 0x1acc364815f037e 0x1a0c34486850d16 0x85404b44d7800e))) (q (q (w 0x16fc2e484f49093 0x213607c81089097 0xd9a427c5a504f5 0x1062428c499092a) (w 0x38400c48538b56 0xd6203840b006a 0x102620885b50811 0x9ea208c5c30815)) (q (w 0xf741fb4855848a 0x46406f812a90af 0x3ac18a840c90b3 0x1b063a186c090b7) (w 0x21763d985290f6d 0x203242fc2850bed 0x742430c6710cfa 0x1e9a431c2cf05a6)))) (q (q (q (w 0x18ca432c7b5084a 0x20da433c6090cbe 0x17e2434c6650ce2 0xa1c2fcc5fb0b5e) (w 0x21ae3a686fc8bf7 0x21b615b85db10cd 0x17c2437c3dd082d 0x19ac25d48718ba6)) (q (w 0x13fc2c048738936 0x20cc32f883490eb 0x14a4266487790d2 0x21ee2d1864290f3) (w 0x18c243ec30f080d 0xa142fc487f8c12 0x220e2df826c9103 0x9e2442c23103a1))) (q (q (w 0x10220fec20103fa 0x8ec17b4887861e 0x222e122825a9113 0x2236222851d0c6d) (w 0x1eda447c5e31001 0x18d2448c5d50b9e 0x17643f648938a52 0x17643d348958b9e)) (q (w 0x5a413548978bb6 0x226e29f88749133 0xd5436687270e05 0x944136489d837e) (w 0x9a2450c0e3113f 0x15742cb48a382c6 0x176c15b8632914b 0x6fc34986ce914f))))) (q (q (q (q (w 0x22a616b813e8d9f 0xadc0b182d105dd 0x22b630681d09157 0x22be23b85d90815) (w 0x22c6231847506cd 0x1f5e3c187d70031 0x22ce23c852f0c69 0x12c245ac3dd07f1)) (q (w 0x172c20748b7890a 0x17840b4831304e2 0x178c32c85f29173 0x22f614285f29177) (w 0x6c245fc23b0369 0x191a460c14f02a2 0x1b340df48c38c0a 0x23162f185f48d9b))) (q (q (w 0x6ca463c43d0975 0x11c445348c9831a 0x10e41bd83669197 0x233625f84c10742) (w 0x233e29882330b3d 0x6ca454c49b1151 0x22c401a48d18476 0xc3c0738408806b)) (q (w 0xfac1b3801908ea 0x221a458c03507d2 0xfa41b3888788ea 0x2356189840c91a7) (w 0xd2a46bc51d099d 0x189246cc3af00be 0xde426648db8bfe 0x237e2e885f691bb)))) (q (q (q (w 0x14ea470c24504ad 0x10fc25048e386fa 0x239609f81390742 0x234a473c31309a5) (w 0x10940a8803501d2 0x109446a40358ba6 0x109445848d38ba6 0xd54435873c9163)) (q (w 0x55c26748e98a9e 0x182432648eb833e 0x23be3a4868891db 0x1332478c0070d92) (w 0x7ac29d48f38612 0x74247ac4cd09a6 0x1bfa157c2af0582 0x23be1aa800711de))) (q (q (w 0x110a47bc485082d 0x14d426648f9823a 0x23f6122827891f7 0x74247fc16d04d5) (w 0x133a158c2b1058a 0x1a4c34842c582d2 0x7942c888e28d23 0x5a426781b509a6)) (q (w 0x235c3104591850a 0x1a14373830c8d27 0x238e1aa86fb11af 0x227a480c0c701fd) (w 0x17fc310489f81be 0x24160ab825a9207 0x241e0d3833309a5 0x1744484c2870be5)))))) (q (q (q (q (q (w 0x644486c5e51217 0x243e02d8151041a 0x96a488c5d10be1 0xfdc489c0d90b56) (w 0x113c2698157122b 0x21bc3d4491781b2 0x17cc19989170506 0x243c32785b10be2)) (q (w 0x13c42f2831f08fa 0x14cc1b3486f89de 0xc0c2ce85970732 0x17cc4838190921f) (w 0x19542d8820d0be2 0x5442f2886f0c9a 0x21be27784f100b6 0x241e2ce81e50b29))) (q (q (w 0x17c248bc5d10be5 0x246e2e98919884a 0x5d413f491d8fc2 0x1072490c0f9123f) (w 0xb1c32a892388fa 0x247418f80f91242 0x64248ec5e509e2 0x24720d4c2070352)) (q (w 0x18440e8486f90de 0x248621287e0923b 0x1072492c5e50be2 0x24a6242892781f2) (w 0x10943f8492b863e 0x10943c7492b9256 0x17c44958924925b 0x249643785d10bca)))) (q (q (q (w 0xbdc17a82b910c5 0x24be1dc84b09257 0x22f2498c5970f65 0x168c1fb48bd8baa) (w 0x24d62f289089267 0x1a263458689000d 0x1a2e0ab85d10d25 0x96a49bc5d10999)) (q (w 0x24cc06c82450d16 0x1a2e06c844f09de 0x147449b4939924a 0x81c179493b8c42) (w 0x46c09d493d841a 0x250614f8624927f 0x1ea44a1c3dd11ed 0x19c0864945863e))) (q (q (w 0x252607c841a928f 0xc7c400894b87ba 0x3240658140929b 0xd6c25086150b9a) (w 0x97c0b8853b0032 0xcdc26684d30b3a 0x128c18183290666 0x83c10682070c2e)) (q (w 0x6440e081cb039a 0x17c42f9894d128a 0x249448689390ba2 0x16c0a885e510de) (w 0x1882064c4ef09e2 0x1cdc292461586e6 0x1cde1aa86fb0d0a 0x4c2437c18b03a1))))) (q (q (q (q (w 0x364445490d8236 0x23c647881be924b 0x245249cc37f0265 0x1b240df494581b2) (w 0x253e2d482788d93 0x18824a8c2c70cad 0xd524a9c3f70b46 0xaa40e846ff8dfe)) (q (w 0x168c3124955857e 0x9c24acc3f512af 0x23e24adc8a70b8a 0x133a4aec60f093a) (w 0x36412d495f8a72 0x173c338890892c3 0x258e03e81f09213 0x18da4b2c24304e1))) (q (q (w 0x14dc26749678a6e 0x1a14341800692d3 0xf7418f89488d0b 0x1a0a4b6c7ff12d7) (w 0x215a341c00711ae 0x25be22788d781b2 0x24724b8c30907e9 0x113c257491d8a36)) (q (w 0x25d624e865692e7 0xccc49d49778c1e 0x24ce22789329277 0x24ea4bcc0670eb1) (w 0x19942fb88010bfe 0x113c27785e50506 0x25ac34587a90ba2 0x432064c96d0192)))) (q (q (q (w 0x19c4064468b81ea 0x25ae1ee841a9277 0x6a24b6c6090c9d 0xb1c13f41a982a2) (w 0x64415e893c92f7 0x32449d81511212 0x20c2064c05b0bca 0x91413e4909890a)) (q (w 0xc0c19480349277 0x10942fb403580b6 0x25fe2d5827c92fb 0xc7426949818836) (w 0x261607c89809307 0x3240ba831f0fc2 0x261e06a810e8193 0x22c24c4c119025d))) (q (q (w 0x174c02d81510606 0x262e03e80b49163 0x263612c85a50c49 0x10942fb81a7099d) (w 0x22c40e685150322 0x13bc02d81510bca 0x32606483290ba6 0x1022277c31d081d)) (q (w 0xc4c20348b1863a 0x434077813e931f 0x1e4424287a09323 0x4f4480813e9327) (w 0x265616c86569203 0xfda4cbc11d025d 0xa642e64999819a 0xa8c31142998536))))))) (q (q (q (q (q (q (w 0x21ac38f429b8a42 0x1246248886b86aa 0x25a4cac6111329 0x113c259499b841e) (w 0x267e1dc84b2933b 0x109c4d0c9850fe5 0x5d42d885f1063e 0x269621389109347)) (q (w 0x249c3f949a78bca 0x268c326847d134e 0x179427880c9063e 0x268e21385f089e3) (w 0x179427889a5101d 0x3e413e44f18192 0x5d44d5c8011353 0xdf426749ad848a))) (q (q (w 0xd24d8c4d3135f 0xd64d687b91056 0x1fc24d6c51d0af9 0xd2a01ac035129a) (w 0xc7c4d0494d805a 0x13c401a866302ea 0x174c4be40358192 0x16741bc859689e3)) (q (w 0x268621385f692fb 0x26ce20d85a709cd 0xbd4178822b12a9 0xbdc11a82d0936b) (w 0x78413549b785e2 0x26e60f286310b8a 0x190a4ddc08d016d 0x131c27c49bd8a7e)))) (q (q (q (w 0x158c0e849bf8bca 0xadc41389549383 0xaac15c81d09387 0x271e24d8650938b) (w 0x17ca374c74d0dd1 0xe8c2b549c98bca 0x15242a5889c8747 0x27362d384ea9397)) (q (w 0x13b24e7c5d10f69 0x274e29f89d182fa 0x13024eac22d05e9 0x276623689d78792) (w 0x190a4edc51d0c61 0x1ec442849dd8bfe 0x8dc43148518f4a 0x13024efc2f105ee))) (q (q (w 0x179446f49e188de 0x218c10382f493c7 0x218a4f2c2b312aa 0x279e17882f7046a) (w 0x218c115808d042d 0x279c159895513ca 0x27a633e89c893cb 0x27ae0ba831f09f1)) (q (w 0x106a4f4c5d113d1 0xf4c2ce49cd939a 0x27be238863293db 0x13ca4f8c11b0539) (w 0x46c09749f38a7a 0x27de28e84d493eb 0x1f924fcc5290c61 0x232a4fdc7eb0a7e))))) (q (q (q (q (w 0x13c27c49fd8cee 0x28062e0864e93ff 0x280e2d985c904d5 0x133a502c5e709f1) (w 0x17241374a079406 0x1a440034a098b66 0x282e2f384f48d23 0x283641882210ed1)) (q (w 0x15f2507c089016d 0xc40994a118a7e 0x285604783ac9427 0xbd250bc91d0c9d) (w 0xc7c4f94a1990c6 0x286e2eb863093e7 0x17e250ec5ff0c89 0xc7c1a14a1f884e))) (q (q (w 0x19442ae891c9443 0x147c4714a238caa 0x26544208a22944b 0xbda420c5e70aaa) (w 0x1942513c2b3046e 0x28a648e81d105b2 0x194e32985b90ca9 0x266a32ac3ab1091)) (q (w 0x145c2b6484980a6 0xcc618183308adb 0xfb22b4c5170ad1 0x5440c843ed860a) (w 0x64e0a881928323 0x14ea2b5c5170ad5 0x53c0b9453b8a2a 0xe8e28b83a282e7)))) (q (q (q (w 0x149a4cdc679143d 0x143429245278a1a 0x61e0a481868a4b 0xc321f3c2fd07cd) (w 0xbec192430d85f2 0xc9e17d8326864b 0x154a2a8c50f0aa1 0x143c2a745538a1e)) (q (w 0x131628884c48a9f 0x5820afc14702bd 0x1bc4644161828e 0x239e2ee88e69193) (w 0x260a4b4c5d712d1 0xb044dc49838bba 0x233618088cc9373 0x2892487c1c7121d))) (q (q (w 0x143c4e54a258a1a 0x22ae0a788aa9397 0x274a2c8c5d50b21 0x51c26b49d38a02) (w 0x135e3478006828f 0x1a343c687000d 0x1b140df40078d1a 0x1a3e36381be8d1b)) (q (w 0xd520dfc6cb037d 0x1bf41aa46c58df6 0x1b2e38083548d8f 0xd5237dc70306a9) (w 0x1c441f343558e0a 0x1c0638983e68dfb 0x13121f3c70f07cd 0x1cc426247038e5a)))))) (q (q (q (q (q (w 0x1c3e39784c48e0b 0x1aea262c72b0989 0x1d2c34646bb8e96 0x1b163a586c48d1b) (w 0x13121f3c74b07cd 0x1d3434344c58e96 0x1a3e3a6868e8d0f 0x1ad2363c74d0d8d)) (q (w 0x1d2435f46b58e92 0x1bae3a486ea8d7f 0x1cd2379c7490de5 0x1d2437e47118e92) (w 0x1c0e3a487028dfb 0x1a6a389c7430e81 0x1d0c36a469b8e86 0x1bd63a186f48dab))) (q (q (w 0x6fa003c743000d 0x1d0c36541bf8e86 0x1a76393869c8d97 0x1aba351c7270d45) (w 0x1c9c37646af8e4e 0x1bde39386f68ddb 0x1c9238dc7270e35 0x1c9c26b47258e4e)) (q (w 0x1bee39386fa89af 0x1ae2371c6e50dc5 0x1b9435246b98dca 0x1a5e37286968d4b) (w 0x62358c6e50d61 0xd7c00c46e58f9e 0xc16182801886bf 0x62180c3010031)))) (q (q (q (w 0xc0c00c47278f9a 0xc1e18380188607 0x621acc3590031 0x1e3400c436386c6) (w 0x1cb63de80188e57 0x62397c7db0031 0x1f4c00c47318fbe 0x1d063e080188e6b)) (q (w 0x623a1c7c90031 0x1e9400c47498f8a 0x663aa80188e97 0xd9a00bc01706cd) (w 0x341b3474d8ee2 0x4e0098366801b 0x1b921b3c77f0e99 0x1df439346e58efe))) (q (q (w 0xc1e0aa83068e4f 0x1c3a382c14d0e09 0x534262470f829a 0x5360a68702898b) (w 0x1cb2381c76b0e55 0x1e14397472b8ee6 0x1cbe3c387308e5b 0x1d02398c7810e69)) (q (w 0x1dec3a147358eee 0x1d0e3bc87488e83 0x623a4c76d0e95 0x176c4dc40198e9e) (w 0x1d3617c8a248e97 0x1f5a3a7c2811155 0x208c0068013002e 0x1dc612282588eab))))) (q (q (q (q (w 0x1e360b4825104dd 0x1eb23d2c5550b2d 0x9ba3dec7b30a7e 0x62c48e416782ce) (w 0x1e9432784f50a5a 0x1e9626385e70aaa 0x1f0611080670349 0x1f1603f83cd0171)) (q (w 0x9aa3e4c24304f5 0xf7c47747cd8066 0x79445647cf87c2 0x23c23e9c6350c66) (w 0x19420bcc17902fe 0x14f42be417f8c12 0x55c0ba819e8fb7 0x8d411581d08fbf))) (q (q (w 0x22b607886889157 0x230a477c2c705d9 0xedc1aa48c38902 0x22342c148f18762) (w 0x93c4f8488d8966 0xbcc455860d1373 0x1434287857c944b 0x208c45587649457)) (q (w 0x40413d4a2d8f06 0x4043e48270945f 0x1ce429347c9819a 0xdcc1fd45278df6) (w 0x28ce126827a9463 0x111c1fa4a3581e2 0x111c24084ae946f 0x28ee2d5827a9473)))) (q (q (q (w 0x2d251ec60d0c65 0x1c34f4a3f811e 0x1a7e0be84ea800f 0x18ca520c0e90815) (w 0x3ac2054a4386fe 0x291e2d28278948b 0x1514303844d1139 0x230c3248647095a)) (q (w 0x292e0bd827c9493 0x20ac00680130e5d 0x293e03880b8949b 0x197c0bf4a5180f6) (w 0x283e0368a0e94a7 0xbca52ac44507ed 0x14fc2734a5785ae 0x296e1e180b894b3))) (q (q (w 0x297603d8071001a 0x12ca52fc07d015d 0x143c2bd4a61876e 0x3d44564a638a1a) (w 0x299629f857a915b 0x143428986231049 0x29a636b82a494cf 0x29a2148c2910d1a)) (q (w 0x6fc36f4a6b8d8a 0xa42536c28d059a 0xa4631386210a26 0x1882537c2c705e5) (w 0x92c2d64a718a26 0x29d6301862494e7 0x29de5288a0f0fad 0x191242dc5e110b5)))))))) (q (q (q (q (q (q (q (w 0xfd253cc1f703f2 0x21fa53dc2fd05f2 0x218c1794a7d8cbe 0x7d45238a7894ff) (w 0x19a452b4a4783ee 0x1c1e36287069503 0x9fa4b2c15712c9 0x29c20fac1f703ea)) (q (w 0x75c3134a718a1a 0x1e00380dc9507 0x43a06ec04709d5 0x372542c06501ae) (w 0x1e404f40dd808a 0x1e1c4158a7e813f 0x2a1e2aa859c94ff 0xef61a8834f0779))) (q (q (w 0x1a2438c80d108b1 0x218a544c6ff0d96 0xadc4ad4a8b8a62 0x143c3214a8d8bb6) (w 0x181c3234a8f8a26 0x209443688289523 0x197c33a88309527 0x20bc3348836952b)) (q (w 0x176c4ad4a95952a 0x2a5e2aa865292b7 0x190a54cc5e10fdd 0x2a6e24384b1071a) (w 0x1a2a54ec0370601 0x940d0468b80c6 0x2a0e0ec8a82953f 0x2a62550c19704f9)))) (q (q (q (w 0x1e144e14a998bb6 0x3a420749c3856e 0x2a760a78a9c9547 0x20c2552c4870c8d) (w 0x1912553c769047e 0x14c443f4aa98c0e 0x20fa160c5db0582 0xbca555c36b06de)) (q (w 0x19a416b8a23046e 0xbcc545859e955b 0x2abe2aa84f49517 0x5c00680130e69) (w 0x170432b4ab18ff2 0x178407188d49567 0x2ade0ba81a0956b 0x288a55cc3df07e9))) (q (q (w 0x285a55dc66905a2 0x19a411b822d05a2 0x2af611f82f2942f 0x19d411f83d71515) (w 0x285c2aa897c9517 0x1d5255fc6690aaa 0x2d2560c3c10796 0x18343184ac380f6)) (q (w 0x2b1e0098a9c958b 0x2b2632685c109e5 0x2b2e24384810df5 0x2b3624384810dfd) (w 0x293251bc3df146d 0x21fa526c82b002e 0x154c2be4acf8cb2 0x26d4109895495a3))))) (q (q (q (q (w 0x7424dac9e713ca 0x9aa4f2c237045a 0xb42569c153029e 0xad456942c18582) (w 0x5c009873095ab 0x38c1814ad7903e 0x2b6e300862095b3 0x64256ec06d0691)) (q (w 0x2b7e27c84f30422 0x9b2570c0e30819 0x5f40cf47cd8f9a 0x2b3a572c15715c7) (w 0x1fc0994a439486 0x8bc04680b4959f 0x157416d864e95cf 0x2bae1ce856a95d3))) (q (q (w 0x149418686ed0e71 0xfdc0ef80270ddb 0x2bb60c2827c8e73 0x1b3436484d7115a) (w 0x13cc01a84f495df 0x2bc62f1863b006b 0x17e2579c67b0bf1 0xefc25f4af5884a)) (q (w 0x277257cc49915ef 0xe841984afb8a7e 0x2bfe2e9840c95fb 0x285e2f38555142d) (w 0x27fa580c51d09a1 0x14ac2cf49ff809a 0x2c1600687029607 0x29f2462c6651189)))) (q (q (q (w 0x157415882ef0b12 0x197c4b6458992da 0x173c33885f494fb 0x2c1e1dc85828beb) (w 0x902584c53f0c91 0x4c5824b0b8416 0xb441784b05802e 0x28242694b0d944e)) (q (w 0x16bc2dd84d2961f 0x2c4e1f4840e9623 0x133a58ac16d04d1 0x103a58bc52d02da) (w 0x172c31b8b198996 0x13d258dc26d0b8a 0x133a064c4f30192 0x131c49b4b1d898e))) (q (q (w 0x2c860b88702963f 0x17ca591c3130811 0x12c0594b258cda 0xb0616085888167) (w 0x162615588ab1255 0x2c9e15e847710cd 0x322594c2190af9 0xfda595c5e5098e)) (q (w 0x15143214b2d81b2 0x16262c489e6965f 0xbc4329820b1389 0x2c92598c92b05ae) (w 0xacc47f4b258b9e 0x2cce45582ec91ff 0x263a59ac6650ca1 0x10845914b378842)))))) (q (q (q (q (q (w 0x2ce61e9859e9647 0xfda59dc3d3097d 0x252259ec42d0866 0x224a59fc2fd05f6) (w 0xa044444b418cea 0x2d0e33e84ba9113 0x18ca53dc44f14f5 0x9142d64b45857a)) (q (w 0x2d2617f82fd168f 0x4fa5a5c55d0ca5 0x1efa5a6c653042a 0x175c3194b3f967e) (w 0x22c607388b0969f 0x2d462ec8313081d 0x15845a9c32909e5 0x2d5e2638b558bce))) (q (q (w 0x2d662f385550c99 0x2d6e17e82fb11ed 0x2d7617e82fb0835 0x2d7e29485d70c5d) (w 0x1e325b0c4970ca5 0x177446a478d8bbe 0x2d8e0f5817291ab 0x1a7a5b2c2bd0c69)) (q (w 0x2d125b3c2ff05f6 0xa041344b698bae 0x126c3294b6b82d2 0x2dbe24f865296db) (w 0x176441d4b718ab6 0x182415d86309077 0x57a5b9c5370bae 0x131c4734b758d6a)))) (q (q (q (w 0x2de618984d096ef 0x21325a8c47716a1 0x19bc4f74b7b81b2 0x2df629a863493df) (w 0x17c25bfc28304d9 0x3e420f4b818bca 0x10225c1c2fd05f6 0xe9c2b54b8588ce)) (q (w 0x2e1e27c84f3031e 0x24425c4c529099d 0x5a41374b8b8bca 0x2dfe2ea8b7e971b) (w 0x17e220fc47d083d 0x3e413d4b8f8506 0x2e4e2f189109723 0x16725cac3130999))) (q (q (w 0x50c4974b97847a 0x2e6e18783409733 0x2daa5cec3c10695 0x11ac5914b9f856e) (w 0x10fe21f88c69743 0x2872463c3c90971 0xad45b54ba38a7e 0xf4c25e4ba5819a)) (q (w 0x2ea615a812e974f 0x167a5d5c49b0979 0x177c5c64bad8476 0xfac2054baf8486) (w 0x2b162948ac49763 0x23525d9c1ef0a75 0x131c2694bb587d6 0x2ee624c84b8976f))))) (q (q (q (q (w 0x2c9a4fcc5d713f1 0x183c2214b278bb2 0xe743294bbb8926 0xfa45dd4bbd8736) (w 0x2efe19483409777 0x6925e0c3130681 0x7b429d4bc382c2 0x2f1e22f8442978b)) (q (w 0x1f0a42fc5d510bd 0x11142594b5b96b6 0x2f2e03f80b89793 0xa0c2f94bcd87a2) (w 0xb0c4fc4bcf8baa 0xf042ce4bd18c12 0x2f561ce859697a7 0x131c2664bd78b3e))) (q (q (w 0x43c46c84b297b3 0x2f6e23e84b091b3 0x101a5eec44f07e9 0x2d8c2664bdf8bba) (w 0x2f862da85c709a6 0x12f25f1c3d30695 0x224a5f2c47d075e 0x17642034be78ce6)) (q (w 0xbec52c4be988d2 0x7a40b94a5985fe 0x2fb6038834297d7 0x1caa5f7c85304f9) (w 0x1fa4009800d002e 0x2fce16c89b897e3 0x9aa5fac20b0ad5 0x22125fbc169049e)))) (q (q (q (w 0x179c2794885844e 0xdd4216835497f3 0xb24165889c97f7 0x21c6211887097fb) (w 0x79c5ffc03702e5 0x18bc2e084cf126e 0x300633685291126 0x28525c6c0cd1719)) (q (w 0x19d431a4a158786 0x36c3484c03857a 0x113c4ac4c0581a6 0x16f432e89c692b3) (w 0xf240094c078b86 0x214c13d4c09877e 0xa5c0e84c0b81f2 0x3036319862f03da))) (q (q (w 0x2b5e40f800d15ad 0x188c012869117f5 0x303e12b862504b2 0x304623a846315ad) (w 0x1352609c2a30c49 0xaf43184c158a72 0x21f6233887c982f 0x1ad407e8a4b02bd)) (q (w 0x306636686c909ae 0x15a260dc1dd0c4d 0x95a60ec2150756 0x106a60dc2a31836) (w 0x307e07e827d0092 0x215a610c4851079 0x3ac0b34c23819a 0x50c25841678bc2))))))) (q (q (q (q (q (q (w 0x309e23e8418984b 0x43a43dc87b0831 0x172c1374c2980ce 0x226615b88989857) (w 0x26a2616c0f91079 0x25a20a4c14b0292 0x171c473414b82da 0x15542f3896c9353)) (q (w 0x281e0b48a06985f 0x194a618c21905d9 0x287a619c53d08fa 0x5243ba4c358cfa) (w 0x17fc24289bc8293 0x17fc24286428eeb 0x30e63328bce986f 0x215a61dc0f91841))) (q (q (w 0x179c3284c3d889e 0x310628184e8987f 0x2ad2621c05f0341 0xaa45fb4ab587d6) (w 0x2752622c2810bbe 0x2c34513895505a2 0x2c360a184ae93ab 0x311e18985dd081d)) (q (w 0x13e25e9c55b17a5 0x96a624c18d065a 0x19942f84c4b819a 0x31362e984250bc6) (w 0x313e2e98425131d 0x2bc2628c665122d 0x8e40d94c538aaa 0x315e222897098ab)))) (q (q (q (w 0x298262cc67316bd 0x33412e4a61889a 0x11dc3194c5b853e 0x317e2e1840e98bb) (w 0x130262ec60918b9 0xdb422c4c618736 0xf4c21084c098c7 0xe242d188f698cb)) (q (w 0x113c4c64c679536 0x167c1ce856c98d3 0x11e43174c6b8b2e 0x31be15e89f898db) (w 0x532387c2ff0e1d 0xbfc382414d85fe 0xbfe17f84c48e0b 0x2dca262c3831765))) (q (q (w 0x196c6174b738cbe 0x30be2f18c389767 0x32261cc23f1501 0x177459b40c98bca) (w 0x2cd62f18b34966f 0x2912562c5d71589 0x196c5e84a458bc2 0x2fee2868bfa97a3)) (q (w 0x290a5fbc5df17ed 0x177c5034a438c12 0x1d3e32f874e940f 0x2afa293c50d0a4d) (w 0x19a44ea4abf8bce 0x30062e88c0093ab 0x13ea160c6690581 0x290a27bc4f70b76))))) (q (q (q (q (w 0xd7455f44fb8cb2 0x2aae2298aaa9487 0x2892160c5db0581 0x1d43b24a25857a) (w 0x1bc3eb4abf8f3a 0x11341aa4c718f3a 0x170c58c4c73888e 0x11dc319863512b6)) (q (w 0x2b1a4adc0e90586 0x1c142d64ac7802e 0x1a0e0a486829633 0x9f263ac65d11d9) (w 0x11944534c7782fa 0x3cc20d4c798c16 0xa3c13c4c7b87ca 0x253c2744c7d851a))) (q (q (w 0x42a0fbc1f903ee 0x197c61f494f81f2 0x3cc20c4c7f8c12 0x108423584c09903) (w 0x123a641c67f07a6 0x20a4642c6c70e3e 0x3ac56c4c878fba 0x103c199840a95b3)) (q (w 0x112c1fa4c8995b2 0x524348868306aa 0x3ec126827c9917 0x114c30a83f4991b) (w 0x32460ea8160991f 0x2702649c5630cad 0x27062f384fd0a2e 0x4c00680170031)))) (q (q (q (w 0x318425d4c958ec2 0x325e32c88ec98c3 0x32661e7846f0979 0x326e21784330959) (w 0x12f2597c5a3165d 0x271a64ec3bf092e 0x76429349c785ae 0x1c0264fc57b0b02)) (q (w 0xc545f647018866 0x1814244864297db 0x328e42786449943 0x2272652c6f9064d) (w 0x329e0a484890916 0x103a654c2470c71 0x12ba655c5b30b8e 0x272a656c4b106da))) (q (q (w 0x52452449cb8292 0x5e60a481789493 0x1a1a342c1490d09 0x5243e746878292) (w 0x1a460a486908f9f 0x135a344c1490d11 0x52436644d78292 0x1b3e0a486ce8d9b)) (q (w 0x1a32364c1490d91 0x524347468d8292 0x6fe0a481be8d1f 0x2272148c1490521) (w 0x524544489d8292 0x1e0a480069513 0x22b2536c14914d9 0x52457748ad8292)))))) (q (q (q (q (q (w 0x2ff60a48bfc95df 0x3012607c149181d 0x52460c4c058292 0x135c36181868293) (w 0x32be36587189833 0x2ddc3fa4c6398c6 0x32ce344873e9963 0x166265ac5bd131d)) (q (w 0x1a5265bc1eb03c2 0x1ada34ac0690d0a 0x325a65cc15f09ae 0x12142574c978bc6) (w 0x192624286489977 0x32f62f185e51035 0x5c00680130e85 0x1a441aa4cbf900e))) (q (q (w 0xfec12a89569983 0x16a42744cc3889e 0x5f4663c27d198b 0x60c16588fc9993) (w 0x3336294859e9997 0x333e0f781ed0265 0x13dc437c15110dd 0x1b1438a845499a3)) (q (w 0x9640128cb899a7 0x7fc47e4cb984ae 0x112c5fe889d143a 0x335615182a108a6) (w 0x1514321838b0af5 0x120c23f86fe99af 0x17042e4829c99b3 0x27245d1881299b7)))) (q (q (q (w 0x337e1228b9099bb 0x338640f823b0f31 0x145428b83d30b29 0x145428d8a1a99c7) (w 0x339622783f69437 0x11142278635104d 0x17745ca4ce78a2a 0x33a628c8515172b)) (q (w 0x207a675c4850b6d 0x1fa2676c761047e 0x337c3fc4cef99d2 0x286a679c2c719e3) (w 0x222a67ac2dd05c6 0x16c2794cf7819a 0x146428b8cf989ea 0x173406286e499f7))) (q (q (w 0x146428d87cd04da 0xb7416f8cfb0bbe 0xc9a062ccf30f62 0x2cf467dc6ff0de6) (w 0x25ac1c88c8f1816 0x1f2c28580f9143a 0xec2ff83dd09b2 0x209c06680df0dca)) (q (w 0x1f3413687f91056 0x3142d785e70c62 0xb7c16385150a36 0x33cc3d882dd05c6) (w 0x1bfa062cce90fd2 0x5d427a47cd829a 0xb1c28c851704f2 0x31606282430b7e))))) (q (q (q (q (w 0x145428d85db0c61 0x9140be827899e7 0x18c267fc2c719fb 0x140c6704d018b9e) (w 0x19c6764ce189fe 0x5f450e81a30a7e 0xb1c10c82d71056 0x8ec3cc80c51026)) (q (w 0xb5c4158ba3103e 0x209c0628813058e 0x3144098ce119ea 0x145428d8d00818b) (w 0x146428a88ea99db 0xb5c66e882a91d7 0x17446768827058e 0x17e419d893699bb))) (q (q (w 0x208c66e881f0b2a 0xb7c17182dd018a 0x31628c85150a2e 0x2ffc141833b0bf1) (w 0x174449b84cf0b2a 0x145428b81c70cf6 0x50c25942dd8a32 0x86457284ce99bb)) (q (w 0x33843cc85190a2a 0x42a572c2dd1046 0x113c66e4cf581b2 0x165467183af197e) (w 0xd941b0835d0a2e 0xc241fd4cdd8a2a 0x55c12a8ce389a2 0x113c46d817d033e)))) (q (q (q (w 0x19fc3348cbf1056 0x1ec43f4882719ba 0x2b942ef85dd0bae 0x325416e882319c2) (w 0xd841ae8219047e 0xb763cc851506ca 0x2b962278cc307e9 0x18041fb82550c49)) (q (w 0xec457288e307be 0x195c23e84ad076e 0x2b9665f8681089e 0x34c3848b3d0d8d) (w 0x1042d38c8b0776 0x13a4321851f0716 0x28442ff858109da 0x128c335882b0a7e))) (q (q (w 0xd7428b851b15ca 0x1f2c285836506c2 0x68c0ae8827103e 0x5f43d887e9033e) (w 0x177c2ee85d10bae 0x140406282190b5e 0x90404c8799103e 0x9060e681c705ba)) (q (w 0x1e6440f850111d5 0x2b960be879891d7 0x23aa383c7070775 0xb7410c824115ca) (w 0x236c14f82f08483 0x11f461687f891d7 0x113c475882b0ca6 0x286a475c7e90a2e))))))))) (q (q (q (q (q (q (q (q (w 0x23ac4138ae5857a 0x330e28b8b6c91d7 0xad43d888d70ff1 0x337617887e9088a) (w 0x17fc2c08be50c85 0x3374661882b0a7e 0x201c17882bd104e 0x238a475c50111d6)) (q (w 0x215c65083f5004e 0x14fc3e5850b07ba 0xe2c25e84451562 0x190c28f83af08fa) (w 0x14fc2ff8a110b02 0xd841ae8cc31056 0x1e6440f850106ca 0x12045fe4be58fd2))) (q (q (w 0x190c28f85210762 0x17fc5d18a110b02 0x14043e5850b0a7e 0xfd40138c8a9987) (w 0x5f464680fd076e 0x12b41ee883910ae 0x194c23e87f9107a 0x32fc6738cc31056)) (q (w 0xb9450d882717ca 0x145c10c87e911d6 0x142c1b2836106ba 0xb7440f80c50f96) (w 0x1352120c2410f32 0x146428a88eb8626 0x14045714be58bba 0x330e21084be95c7)))) (q (q (q (w 0x9045f2815715c5 0x1e6416e881f0432 0xb7661b87f88483 0x24ea571c5211139) (w 0x339e07c8ce182fa 0x340633285e30c9d 0x33b2681c17d0345 0x190413f4d058ce2)) (q (w 0x36466a83fa9a0f 0xc243f48827108a 0xed426888e71436 0x1454285853f10ea) (w 0x133a50dc7cb0a32 0x286c415864f0b5e 0xb9414387b11046 0x86417581ab0502))) (q (q (w 0x146428a85170a36 0xd8411c8c95018a 0x8ec40f835d06ca 0x197c6794a1b8482) (w 0x33ce0e688271386 0xb1628c85150589 0x1fe407c883d19dd 0x145c329847d1a13)) (q (w 0x343615087709a17 0x3e408480cd188d 0x11f432b85bd0ff2 0x111422787e90962) (w 0x32fc1dc81430966 0x8e464a8d0b0cd6 0x207c1ae836506c2 0x145c06282410476))))) (q (q (q (q (w 0x197c5724d0b8a36 0x305a685cd0b104e 0x305e41385150a36 0x19dc65f83b910e9) (w 0xd8411c8c950432 0x207c29f835d06ca 0x342c41582410476 0x343c2eb8c169a1f)) (q (w 0xaf46824c17904e 0x305e4138c171046 0x17e421382dd197d 0x14fc1b2836106ba) (w 0x33a466e84bc85bb 0x11f41d783b9100e 0x17fc29f89bd10ea 0x342c41582dd1046))) (q (q (w 0x325411d881f1436 0xd741b283610472 0x305c10c80c50482 0x113c2428b0c85bb) (w 0x19f43f487f9197e 0xd7427f882319d2 0x1602586c36506c2 0xd7433e8cbf0772)) (q (w 0x2c3429f836506c2 0x238c014825c99bb 0x123442b88b50c3e 0x36459e86c70e3e) (w 0x33a450387e90f62 0x284443a851f076a 0x208c34084a3137a 0x14542858b0d19ba)))) (q (q (q (w 0x17fc30b853f0f96 0xb74174882b103e 0x325450d8d0b182e 0x86412082390476) (w 0x9061b2836106ba 0xb7607c896b19dd 0x24021aec5e70c9d 0x7340c88239012e)) (q (w 0x4fa0e6c0c506c2 0x11f40e6805300ae 0xc7c27b817517de 0x204c3fc80f905ba) (w 0x31628b80c50482 0x2fba0e6c31f09ed 0x19c0d1424181f2 0xd963488ca486c3))) (q (q (w 0x11142348903104d 0x112c2278706876b 0xb72383c7cb0a16 0x14643fc84f3063e) (w 0x2ffc26642dd8a2e 0x14540e38901899e 0xf942d64a078a32 0x2c360a685ac9437)) (q (w 0x29f260bc63f0b59 0x15c0c84a7d8bce 0x12943e783f4994b 0x33763e5850b090e) (w 0x3e451dca3b1291 0x342e22283f49a0b 0x2732162c5df0589 0x18824e6c32301fa)))))) (q (q (q (q (q (w 0x9aa687c6010896 0xd0a688c5af0b7e 0x1b3c3a34d138626 0x345e2a1889c9a2b) (w 0xa0c14385d1140d 0x34662ff8622940f 0x33b641382bd19d9 0x178c41587750ff1)) (q (w 0x14640648813122e 0x145c0628597103e 0x33b66768a070a2a 0x33b44038a07143d) (w 0x3243ba8812940f 0x19ec40f85190a2e 0x19f440386651056 0x1fe45038671104e))) (q (q (w 0x33b61ee83f4940f 0x227268dc4491395 0x12142564d1d851a 0x145c06285969a3f) (w 0x33c5774d218a2a 0x348440f4d2381aa 0x349645686c89a43 0x33ba693c03302e5)) (q (w 0x1d840a184b3089e 0x3142cc83af07ae 0x19fc40385150a2e 0x207e40f8675104e) (w 0x1b9605d80890dc9 0x2cb2694c0cf1981 0x1f3c1fb4d2b889e 0x91e12382569a5b)))) (q (q (q (w 0x34be24385490c85 0x1a4240fc81f1a41 0x19403180b70dca 0x1b9606287cb00be) (w 0x2b92690c8ad0211 0x19c0a24ae58cee 0x22741468a1c9a63 0x142c2258bfc9a67)) (q (w 0x17fc3128d358f96 0x34e640f85451a6f 0xfdc21b80d10225 0x1b3444e86a307be) (w 0x34e4089c28d0c3e 0x148428f8ce90fd2 0x16dc3e5850b0b06 0x17fc32185450a8e))) (q (q (w 0x207c50388230a0a 0x6940338706886f 0x142c225889d03b6 0x512351c36d0f96) (w 0x33ba383c6cd0d5e 0x1884311828d0d46 0x151c2a284370ae6 0x209c2ff85b70c86)) (q (w 0x208c282880715ca 0x10de3cc881f140e 0x55c45a81070349 0x133426787f90612) (w 0x1fa469dc5190a2a 0xa846544d3d99d2 0x1ec406c8b3d113a 0x15143f48d3d0bbe))))) (q (q (q (q (w 0x33a4290851f0a8e 0x1f2c28585830b02 0x281c411881f0a0a 0x15cc69a8a1c9953) (w 0x17fc46d86230a42 0x2b944138aab0716 0x2f0a69ac81f100e 0x1acc013810701b2)) (q (w 0x22743468ab9167a 0x34b25e1c7cb0a16 0x68c0328063020e 0x148430f8bc303f6) (w 0x142c320828d0afa 0x208c40f85050f96 0xf742464bc3940e 0x34b6387871f0b5a))) (q (q (w 0x1a8c37d86c7051e 0x151c2b98621085a 0x2aac69a8bc3143a 0xe2c2ff87cb0a16) (w 0x201c57288271952 0x207c50388230a0a 0x10de3cc843719de 0x2b944138bc31a69)) (q (w 0x1b925e1c38b100e 0xeec05c870d0062 0x69402f80670ec2 0x2f0c3f48be502ae) (w 0x2e8c28f83af0716 0x14fc50889bd10ea 0x209c2ff80c5086e 0x208c282880715ca)))) (q (q (q (w 0x10de3cc881f140e 0x188c22584531a39 0x190c2a285750c42 0x17fc3e5850b0b6e) (w 0x2f0e35881448e1b 0x1f2c46d862317f6 0x1c1a5f2c70d0bfe 0xd525fdc50b051a)) (q (w 0x15d4310842d1786 0x142c5f28bfb143a 0x1c3411085ff0f96 0x2b94413821b043e) (w 0x1fe25e1c81f100e 0x114c3104be58916 0x2f945e18bfb8a3e 0x2b9441385ff0e1a))) (q (q (w 0x207c10f821b100e 0x10de3cc843719de 0x17fc3218d390b6d 0x14840898ae5104e) (w 0x151c2db87cb0a16 0x209c2ff86430a8a 0x1a8a089c81f15ca 0x18843118583051a)) (q (w 0x281c411881f0a0a 0x2f0c28f81129787 0x16dc32185470a8a 0x207c57288270bfe) (w 0x12341ee8a728227 0x1b1c44e870f0e3e 0x142c46d842d0df6 0x2b9441385ff0f96))))))) (q (q (q (q (q (q (w 0x3641524bc3900e 0x22743468b3d0dae 0x135a68ec7cb0a16 0x16b4068870f0d16) (w 0x2a143e58433167a 0x1bec3638d2c8867 0x142c68e828f0866 0x2f0c219c5ff0f96)) (q (w 0x1604290853f0a8e 0x141457288270b06 0x44c5038823103e 0x148469b4bc3900e) (w 0x2b944138573143a 0x3472696c81f100e 0x2874696828d0596 0x2b9441385210ae6))) (q (q (w 0x1232696c81f100e 0x1a8c38f828f1722 0x10b42a386410d8e 0x34b431086230afa) (w 0x17fc3e5850b1786 0x207c2828ae5104e 0x201c0898a071046 0xe2c2a285808d47)) (q (w 0x2e445fd86a29723 0x2b9441385ff0226 0x281c4118505100e 0x1e6421b8cef103e) (w 0x34dc1468d1c8227 0x147c50e8be50d47 0x87c10d870d0aea 0x2e4640f8ae5104e)))) (q (q (q (w 0x114c3518ba30865 0x2e4466b86210c46 0x2b9441385ff0e1a 0x86c50388230a0a) (w 0x10ce403881f043e 0x142c46d842d17f9 0x287428f821f0f96 0x17fc08985750c86)) (q (w 0x1e644038ae5104e 0x94c15246a3903e 0x1c3634686d70512 0x1a8c14f828d05da) (w 0x87c10d80c50a16 0x44c2ba8a1d058e 0x207c4038ae5104e 0x190c5f28a070f32))) (q (q (w 0x2b9441385ff0aea 0x1a8e089881f100e 0x17fc311828d0e19 0x142c5038ae5104e) (w 0x3142db82c705da 0x188c14f821f0436 0x207c57288270bfe 0xf5425c470d8f32)) (q (w 0x1c3423e8ae58842 0x10cc3f486a3076a 0x10dc08982210ec2 0x44e403881f0f32) (w 0xfd41fb80d711c5 0x15cc32185a30c0a 0x142c25683b70762 0x34f21dac81f0f96))))) (q (q (q (q (w 0x208c40f85050bae 0xaf431b4433940e 0x145428d84af088a 0x146c15e888c886f) (w 0x69401f819e8d47 0x238c0ee8cdd0e1b 0x121c35183b70a4e 0x28e454285d7086e)) (q (w 0x14143e5850b0866 0x281c4118827103e 0x18dc2ed82888867 0x12b4163844505da) (w 0x1454285851b1492 0x281c40f80c50f96 0x1a2221bc113057a 0x9f4293c6c902f6))) (q (q (w 0x16ac2d186450592 0xfd408080d101ae 0x1f2c28584a707f6 0x1a8c1ba84b28d47) (w 0x12042438c9f06e6 0x87c2ba8579086e 0x44c3e584330436 0x208c40f87990a0a)) (q (w 0x20ea219c827140e 0x145428d8437857a 0x10cc3f488270d47 0x209c2eb8d3a8867) (w 0x1b94456810c9077 0x2a1447886ff14a2 0x1f2c285883b1472 0xebc2be8545018a)))) (q (q (q (w 0x160c1dc8761076e 0x207c50388230a0a 0x1814303889c8dcb 0xedc1d885770c86) (w 0x18da2bbc7cb0a16 0x12b422282bd0bae 0x209c28a851b0aee 0x207c372821f0436)) (q (w 0x1b961648aa88aef 0x15dc3b0c4850ff1 0x1a8e35187e88aef 0x44c21988270aee) (w 0x32a425944338f32 0x15cc5378a1c8aef 0x185c34080c50aee 0xa7c2b784a30c76))) (q (q (w 0x207c22783b511b6 0x15d46994577940e 0x120424385770436 0x142c22788db076a) (w 0x207c28f85210f96 0x29bc2db43b599de 0x18ec30b8681018a 0x188c14f856f0946)) (q (w 0x281c2ff881f076a 0x1e6408984330ec2 0xed60be8bee8227 0xd74409443381f2) (w 0x302c5f782c702fa 0x146c33587f901f2 0x44c41587990a2e 0x9fc0be88128aef)))))) (q (q (q (q (q (w 0x15de2bb88069077 0xb1c446c66b0ca5 0x11f4089882b0a2e 0x1882524c8070aee) (w 0x20ea5c8c601085a 0x1fe441dc5e701f2 0x146c524866b0c9a 0x11f4089882b0a2e)) (q (w 0x15de40387990aee 0x12bc258844911e1 0x5f44e088128c9b 0x10745f7831f02ea) (w 0x73c3bf81c701f2 0x1e64089882b0a32 0xaf416b82ee838f 0x209c679865f0512))) (q (q (w 0x281c089882b018a 0x1dfe07b8690839f 0x71c3fc49c181e6 0x80c0ee86cc838f) (w 0x92c47884e90b06 0x9f426b86910b52 0x194031819f191a 0x11fc07c8d0302fa)) (q (w 0x195c2f387f91026 0x142c28b851b058e 0x1414089882b0f96 0x281c41185770f32) (w 0x29260e3847d103e 0x146c16b883b0cad 0x1fe441dc47d0a2e 0x44c41581c71492)))) (q (q (q (w 0xa843114a498f32 0x114444e4bc38c06 0x9f42d2824b0c4a 0x179c40980f902fa) (w 0x20ec53682c70cae 0x145c28d848308fe 0x11f441587cb0a16 0x87c0e381cf0ff2)) (q (w 0x44c2bb8a490436 0xbca089c81f0f32 0x22720e3c845053e 0x177c26a41cf83ae) (w 0xc2445a457782d2 0x20ee0ab89248f33 0xb140ab89250f61 0x146428a85d7099e))) (q (q (w 0x209c35188270226 0x1b2c38c84568d47 0xdb41ba857a904f 0x2f9621084b89493) (w 0x22b413d4bfb875e 0x10401f89809953 0xc242bb498181f2 0x146428a842d1572)) (q (w 0x44a2bbcd090226 0xa4c08b4cdd974a 0x28d412680c1022f 0x841aa86a50d22) (w 0x215c4a784531302 0x25241c78cdd116a 0x34243e5850b01f2 0x1fe4351857707ba))))) (q (q (q (q (w 0x1a3c35e45778f62 0x33ce1b6858299bb 0x15ea2bbc57719dd 0x33be28f862106da) (w 0x1904677829b17f9 0x17fc24584891a3b 0x1a8c68487cb0a16 0x20aa696ccdf103e)) (q (w 0x337c1638d2d111a 0x201c684847d0a2e 0x61a2bbc5770ff2 0x1d84684480799ba) (w 0x250417647618aee 0x2e34084488d894e 0x16fc2d780c5111a 0x20ac140851b0cae))) (q (q (w 0x145c684847d0ec2 0x31608986a30aee 0x1b1c478851f0af5 0x139416686db0dc6) (w 0x180c13e894903f6 0x204c06285a50b46 0x146c16386570bce 0x11f43e5850b0a2e)) (q (w 0x1d84415881f0d46 0x15dc07c847f0906 0xb5c062488d9a12 0x20ac07c888d109e) (w 0x3472062c7f90ec2 0x142c2ff8481090e 0x207c3518d090f96 0x1dc40678c0e8ec3)))) (q (q (q (w 0x1f2c285829b14da 0x9f40c281fb0906 0x204c3fc80f9048a 0x11f416386570bce) (w 0x20ac28b851b1a12 0x1a8c06287b10ec2 0x306a28bc577103e 0x1b6c363868f08a2)) (q (w 0x7ec28b8603059a 0x3e4241847f04fa 0x142c3b087f9048a 0x1a8c2bb8d090f96) (w 0x1ec467880c50f62 0x16bc47940c5818a 0x1fa406c82dd116a 0xb143d88ce90ff2))) (q (q (w 0x145406284ff1026 0x208c40f81130a32 0xf7464740c5940e 0x19dc2388b648227) (w 0x26f42d084e8858b 0x1b5c15342dd8a7e 0x80c2c0450b8d1a 0x145e07e86888a2b)) (q (w 0x273228ccb750d91 0x80c274451b830a 0x113c312457783f6 0x1d860ef85828d47) (w 0x222a3d8c0db0d11 0x3dc08547cb82ae 0x1240d147e980c6 0x204e19387f98082)))))))) (q (q (q (q (q (q (q (w 0x207e1c9838b0b01 0x106a411c0290349 0x20ae4e086910646 0x2236555851f0b05) (w 0xd54186842d1571 0x10c42d648f38dde 0x25061c889dc8863 0x2c124e6c48b082e)) (q (w 0x31e45d388b30932 0x22ce06286730586 0x2dc1d280890661 0xd4422b43a5868a) (w 0x1a443fc841a88af 0x180431247f99382 0x302432a4a078896 0x12f4329811d07aa))) (q (q (w 0x126c33588a90276 0x270463948a9818a 0xfdc25384830212 0x18c0854b0587ba) (w 0x2e361638a1c96eb 0x18c20d80490341 0x1b6c1664c7981ee 0x31fe16b8c7e99bb)) (q (w 0x188a674c0f30d05 0xbe43414cf18c06 0x207268ec0f31a13 0xf541a24d2d8af6) (w 0x129c47188050ebe 0xe3c02f806500ce 0x106c0858109063e 0xc2417c837101f2)))) (q (q (q (w 0xf741fb83f9167a 0xdac2594d33985a 0x31e269acc7307ea 0x1ae43fc86911922) (w 0x1fe61a788f28d73 0x23ce60f896518f1 0x9fc13e86411989 0x177c479836502fa)) (q (w 0x10b44b2c48f056a 0x1ae4394841b071e 0x3341ee825316ba 0x2592648c0d701a2) (w 0x106c1c7830d069e 0x2d7435c87290dde 0x32441ee83f504a6 0x259606b80d1019a))) (q (q (w 0x160c10d8a830521 0x13a410182cc9923 0x9fc13e85a90496 0x1a1c1b286db02fa) (w 0x106c15a85df11e6 0x25942428b5d019a 0x34407c841b071e 0xf746168d3301ae)) (q (w 0x25961b8868291e7 0x238a5aec0210d05 0x106c085838f0042 0x129c010810e998b) (w 0xf741fc83f7160a 0x2cf407c8cc4960b 0xdc43cb878b185a 0x34ce1ee83f707f2))))) (q (q (q (q (w 0x2cf46624d3791e6 0xfdc1fc8371107a 0x34ee07c8d3987ba 0x11c44598a650f35) (w 0x2b7a459c9030f3e 0x1e842638d3d8bce 0xec19184890f2a 0x1e5c3c5868311c6)) (q (w 0xd52341c38f063e 0x35c3414d359a6a 0x20f41ee841b01a2 0x1a0e4798d3701f2) (w 0x90c13881191641 0xd54348803b183e 0xfd4222842d1752 0x35c3cb878b0d06))) (q (q (w 0xf7420d838f01a2 0x33415a80f9107a 0x1a0e47985df1a6e 0xd9438f88b3091d) (w 0x1e4c1c7878b0d0e 0x1e84481879e8e3f 0x2b7c2dc85e713fa 0xec1918795098e)) (q (w 0x169464748b3863e 0xdcc459871e93fb 0x34406b83f306d6 0x3e441e83dd0836) (w 0xd3c4798d370f26 0xf5404143f38d06 0x2a3466784bd02e2 0x4cc3cf82c50cee)))) (q (q (q (w 0xfcc1fa844508a6 0xf743c9868306d2 0x3e441e847d019a 0xfce4798d37056a) (w 0x43418684a707e9 0x336437586890082 0x2c2c179468387ba 0x2f445b98a250ca6)) (q (w 0x31416b82b50cbe 0xa940db82cc8dd7 0x1a1c26b86db0db2 0x1694301884f183e) (w 0x1bac3cf81130c4e 0x1a0c22683f506e6 0x11f41f98993090a 0x34407c883d0836))) (q (q (w 0x1e5c3b58d3701ae 0xf7412988f30f16 0x1ebc68e8cc487e7 0x16b2341c2f90fd2) (w 0x2d7428985110492 0x33a238fc10b1a72 0x1a0c38f82f90fd2 0xdc417c8b3d0fd2)) (q (w 0xfcc1ee83f707f2 0xae45114683985a 0x44c1aa471f955a 0x22ce244848b0bfe) (w 0xefc1ea800d0105 0x4cc0f785350c16 0xaf42eb8633097a 0x31433b8471058a)))))) (q (q (q (q (q (w 0x1e8c1a887f883df 0x111445442c58f5e 0x3bc07b8d1d07ea 0xe3c245841b0f72) (w 0x1ebc3d183dd06aa 0x1fe41a6848e8ff3 0xb5c39487ab058a 0x7bc3db88b30f72)) (q (w 0x1e8c3d787ab0d72 0x1a0c06680d901a2 0x30b423e83f307ba 0x35c032894e858b) (w 0xa2417842c5858a 0x1a0e16b82bd0cbe 0xa7c0a18c390ea5 0x324431384b30f66))) (q (q (w 0xdac1b986830f6e 0x1ae41aa8c7307ea 0x1ee458280d701a2 0x120c1ee87a30f5e) (w 0x17a4616847f090a 0x2dea341c2c507e6 0x1a0c06c83f7094e 0xb161ee82c5185a)) (q (w 0xb143c480d91a65 0xb6c4b643f387e6 0x22a2341c5e70ac6 0x1bdc38746b985ae) (w 0xbda3fcc3270b5a 0x2812454c2b70cee 0x8441148f3898e 0x23ce47988149047)))) (q (q (q (w 0x6924b6c01d153d 0x16b2502c01d004a 0xd52511c5130a22 0x57444546058c0a) (w 0x2a461648a90951b 0x51e1228159028d 0x17254fc53709a9 0xa34323405d8112)) (q (w 0x131c5fc4aad8c0e 0x25941fc4b0b8aaa 0x1c3c2d6496587ee 0x114c22586fe8e1f) (w 0x2f4629484d09643 0x115a123c2a1048d 0x18245b44457869a 0x324606d8a8c96d3))) (q (q (w 0x271a043c201010d 0x2a4c3d742018bce 0x80633582009527 0x288a662c5a50c41) (w 0x31bc3d94ccf848a 0x197432d880898df 0x300e2948c028cb7 0x33a6413837519e5)) (q (w 0x33a2018c03117d5 0x13a25f5c81f085a 0x19dc407417982f2 0x3ec0604ce98cbe) (w 0x5f431f8b1899e7 0xd7258cc27d04f6 0x131c5574d1d8aaa 0x14fc3874aaf8bce))))) (q (q (q (q (w 0x2cfc471463d8c7a 0x1332699c0270e1f 0x16ec2664d378b82 0x179c2b18c749a7f) (w 0x28ce07d8a329a83 0x13da6a1c53702e5 0x5f41934d458a7a 0x35260ba8aae9a8f)) (q (w 0x1eb442e85d717b1 0xb4606282d09a97 0x23320e8c0c503a1 0x31443148cd818a) (w 0x1d3e062874e90c7 0x1642495c0c51255 0x3141584591818a 0x255606289548563))) (q (q (w 0x271247ac0c511e9 0x3144ef49c5818a 0x2106062884093bf 0x28624f3c0c513cd) (w 0x3141574a19818a 0x28a60628a28855f 0x26da006c0c50019 0x31451249b7818a)) (q (w 0x1f4e06287d2944b 0x4a455c0c51155 0x31400b4013818a 0x2a2e0628a8a802f) (w 0x2aea52ec0c514b9 0x3141604abb818a 0x26d606289b48583 0x27524f2c0c513c9)))) (q (q (q (w 0x31450b49d5818a 0x2cce0628b32942f 0x2cc22c4c0c50b11 0x3146064b31818a) (w 0x22160628884981b 0x2b1a604c0c51811 0x3146684ac7818a 0x316062886e99a3)) (q (w 0x1eb2437c6f7064d 0x16b263fc7b918fe 0x29c44124d4d84ea 0x67c0ee81609a9f) (w 0x29ce3018a7282c3 0xbb40ab8219033d 0x19fc15a89de9aa3 0x355600687489aa7))) (q (q (w 0x29a2162c1950589 0xad41784d578d1a 0x356e5fe8c849ab3 0x1cb26aecc7f0f6d) (w 0x30240068d5f802e 0x1d026b0c3c9077e 0x358e00680170026 0xa0433582d71ab1)) (q (w 0xbc415488849ab3 0x359616b866b05ea 0x20226accd591019 0x22226b3c66b0cd2) (w 0xc7c20d4889856a 0x35ae59687b89ad3 0x30146b6c245183d 0x8ec5138a189adf))))))) (q (q (q (q (q (q (w 0x29844714a198cfe 0x7e41484d7185f2 0x1d34446857b1506 0x223601382f911c6) (w 0x238e0b485df161d 0xfca6b9c6031aad 0x27126bac857174a 0x8ec3298a810aba)) (q (w 0x2b8a6bbc2d70cd2 0x189c0f9860306e6 0x35e614f89c50c4a 0x1ecc6b884a91119) (w 0x1edc5ee876d1aee 0x120c23f80d701b2 0x22361f9847d07ba 0x35525eec52d05a1))) (q (q (w 0x35c600b8d558026 0x1db46bdc47d1aed 0x6ac580857c9afb 0x281c6bc41ab8432) (w 0x8c41684b01853e 0x6aa6bcc2f105ee 0xb5c32982f30a7a 0x35f43d98b011af2)) (q (w 0xfd44a48309071e 0x1edc3d5876d0cd6 0x11f444680d90f46 0xf746ba8d6b07e6) (w 0xb5c17841ab90ae 0x59429684d0911b 0x221416982f49603 0x35d66228b6b12aa)))) (q (q (q (w 0x35e6431888505d9 0xbcc28e853d1651 0xaf416b86310ca6 0x3645cf85d718de) (w 0x18241f9847d019a 0x6ae0d588570cbe 0x215e06681ef0f55 0x2e941fb4b2981b2)) (q (w 0xf741f981ab1ad6 0x1d3c12788848357 0xadc569826904da 0x5c381474f8bb6) (w 0x11c44334b9f801a 0x22126b5c5d7057a 0x28a26bfc8a9188a 0xb6c5a54ae995d2))) (q (q (w 0x220e2d788829b03 0xf743d680d11055 0x35be1ee8d6e9b07 0x95a6c2c07b0071) (w 0xe3c4a44d878b4a 0x4c6af4d8987ba 0x138c0c34d5f801a 0x363606c87b69b17)) (q (w 0x18926c7c0d90f55 0x53c1374d879b0e 0x307409f4d9182a6 0x7442f382d90ca6) (w 0xb6c5a64d939452 0x2c3e0b48b0e969b 0x324a6cac0d90f65 0x2da649c5e705b6))))) (q (q (q (q (w 0x14f43294d978786 0x2d365a68d929b33 0x35c08689811511 0x10b459f80f91b27) (w 0x120c22684a7089e 0x2cfc5824d9b8356 0x36246424d9b9b36 0x6ac229842d167e)) (q (w 0x154a6acc3f31ab2 0x7e406b80d11056 0x15ec5f583f90e26 0xdb41b887230e52) (w 0x14741c78827091e 0x229c31b865b1296 0x10b422283dd0586 0x182430b8d9b0356))) (q (q (w 0x366c6ac8b3f0bb6 0x1c4e0b48bb68cb7 0x114c64247238bbe 0xe3c0d5842d089e) (w 0x364c58248279296 0x3e421684a7089a 0x2da2582c94b071e 0x2c143d5865d088a)) (q (w 0x1e8c0d588270f6e 0x234057465b8cb6 0x2fae030810c96d3 0x6ac22787c3104d) (w 0x8a411981d09ab3 0x28cc08b8cf29b13 0x96c1fc80290d12 0xf746b682451ade)))) (q (q (q (w 0x336463981178d4a 0x10b4241844d167e 0x742352c65b0356 0x4cc097807d0236) (w 0x30141fc4c738562 0x321424783710e52 0x45c38b4c85885a 0x10b464284570e3a)) (q (w 0x2cfc08bc3dd1ada 0x196c0d58d590d4a 0x115e359815e885b 0x16b2352cb3f104d) (w 0x1a9408b47179b16 0x2cfc21684a30356 0x3340f741178cb6 0x2c144078d3b085b))) (q (q (w 0x20dc3ee81ab08fa 0x45e61681170d4a 0xd120d5c02912c9 0x6ac12d465b86f2) (w 0x221417941ab87f2 0x2e7a352c9c50236 0x27d40e848278026 0x7ec0c349658562)) (q (w 0x2c166468a3313eb 0x32b44e0838906a9 0x40406b84b11472 0x45a51cc2fb090a) (w 0xc341fa4b9f9876 0x35664e088b2990b 0x307a5b5c0cd16d5 0x34406b8691175e)))))) (q (q (q (q (q (w 0xf740668b3f1166 0x35e25d7c11707e6 0xbe469d4d6f8236 0xbe61ee8baf07f2) (w 0x1eca5d7cd6f025d 0x188c66885210ab2 0x2ebc14f89c50556 0x111413f8bfd03a6)) (q (w 0x106c024831f190a 0x35c6c18d590d22 0xfcc1ee80cd01a2 0x1b1437388b30eda) (w 0x17fc089848b0f46 0x356617c81170912 0x35e61768231175d 0xbe43d18d591a75))) (q (q (w 0x1594040800c85f3 0x4640e88cd10e92 0x4cc097811b023a 0x14843d940818eda) (w 0xa7c1738623174e 0x11145fe81d30102 0xec0248c8504fe 0x35c18f86911b06)) (q (w 0x3e44a480cd01a2 0x1b9c14087ab1a76 0xbe459f86c51166 0xfcc1ee85ff0226) (w 0x122c244847d173e 0x8e404142f9822e 0x2ebc09582ed0702 0x34ea1c0cd6f10c6)))) (q (q (q (w 0xfcc5d288b3967e 0x1edc42b8d3a87e7 0x11f45cf83f30f46 0xb2c38b42f985f2) (w 0xfce13d827d0c7e 0x222217cc2f91859 0x22140da47178cfe 0x218a42bc169188a)) (q (w 0x2b4c6bf48898462 0x21bc3614b9f8bb6 0x35c348486f830e 0x151c3224baf81a2) (w 0x33460ee8256990b 0x356633983c50979 0x2d7c29485d71a6d 0x360e0ed815e9a6f))) (q (q (w 0x1bdc2d684e3064d 0x9f413d86c30c7e 0x252c245841507e6 0x35b41228117058a) (w 0x45e61682f907ba 0x28aa17cc9e505e5 0x299c40e829f1862 0x20141408d7f1432)) (q (w 0x190c3228485058e 0x1e5c28785130efa 0x45c3d782c5022e 0x113c6b2880487e7) (w 0x144c3be850d0c42 0x11144cc874e9433 0x286454988250e9f 0x1ebc162879707ba))))) (q (q (q (q (w 0xa0408b83f31052 0x45c16287970f5e 0xfce1ee8b46858b 0x45c4ccc5110a26) (w 0x89c4e24117858a 0x28661d184f4858b 0x105a533c4c50071 0x28e61ee883d1472)) (q (w 0x80c549c1df1aad 0x35fe0b289689863 0xe026c5c04b01fd 0x228e15a82731146) (w 0x1d526c9c55909e9 0x24745f94d9b88be 0x6240d94bf383a2 0x12643aa4d9d8452))) (q (q (w 0x356624c8d589b3f 0x1d926d0c49d0ea9 0x31c442b4da3816e 0x37c1398783032a) (w 0x45c0b482b504d2 0x369e29b81d09b4b 0x2fdc501896903a1 0x6c40da8207055e)) (q (w 0x36a62b18af097ef 0x2fda6d5c68919b1 0x13da460c1691182 0x1241b24bf78416) (w 0x36be2f285f69b5b 0x36c62f186591179 0x4f26d9c6651035 0xc445e24db58232)))) (q (q (q (w 0x16ec68884d3099e 0x5a42ea89a11336 0xcf619e85909337 0x17dc0b48b0f1412) (w 0x1c4a2c8c8bd0baa 0xcf62ea84c7067a 0x150c389c18309d1 0x2b8e28f8ae29343)) (q (w 0x175413785bf0b21 0x37c3a1459182d2 0x1de442b806f00e6 0x227c037872c9b6f) (w 0x1e1415a885704e6 0x16446db8c23089e 0x9ce6d285d51336 0x1e322c8c66f143d))) (q (q (w 0xc02611c74301be 0x1e366c88b0f0f1a 0x3e461080df0e5d 0x1cc2c88c230f1a) (w 0x9cc4608db100de 0x266a139cda50baa 0x11bc00b45918b22 0x30d43da48c188be)) (q (w 0x2cd24cdc273022e 0x2cd623e8b0f85ae 0xb5c49582c505e1 0x30843dc876d0cca) (w 0x1ed407c899b0f56 0x22ea139c273022e 0x7fc32248bb8b9e 0x160c1c6857c9337)))))))))) (q (q (q (q (q (w 0x364627b88169847 0x195a6d2c55b0ea9 0xa041394db18ace 0x36e623884ba9b6f) (w 0x9cc6db82870f69 0x179c63a4273822e 0x11bc6cd4c758ac2 0x157411489ec9b37)) (q (w 0x14ac18884d09b6f 0x368624f8da09b77 0x355622f88c11aa9 0x35c26dec4c718a5) (w 0x218a6dfc45d08da 0x370631882f10a6e 0x370e1a3831f082d 0xd1c1a583990661))) (q (q (w 0xe661948bf48663 0x299c0b5831709a1 0x23d2533c16b062e 0xe3c6d64dc58b8e) (w 0xf7420d883d04fa 0x371e0ba827c9b5b 0x4ba6e4c9c505d9 0x3b209acd79026a)) (q (w 0x35e606180ff0012 0x4d2533c07314cd 0x35e4422829f14aa 0xfbc3c180d9026b) (w 0x9cc129811707ba 0x114c225889c9b97 0x12e460480fe9b9b 0x4bc09b80c7023a)))) (q (q (q (w 0x35e4422829f14aa 0xfbc6e580d9084e 0x4de139825307ba 0x55c0d7805f0215) (w 0x91413e892502ea 0x9cc06c80ef05d6 0xa1c09a4137826e 0x4dc40587791b1e)) (q (w 0x94c08b83dd07de 0xa41fc413584e6 0xb2c34686b302be 0xa841518cdf124a) (w 0x36409bc835108a 0x65408b83dd0cd6 0x25a6bcc67d04e6 0x35bc09d81390752))) (q (q (w 0x8c4113823900de 0x5d40ab82ed0362 0x337c13e8925058e 0x91407c8845053e) (w 0x35e44058779050e 0x25e1398117026a 0x45c04b88611065 0x4d60fd8a6c812f)) (q (w 0x35e666f81b184fa 0x21da4cfc143133d 0x9cc08b896f1876 0xb6449f4097812e) (w 0x24fe1e784c085b3 0x4da6e5c3cb0b3d 0x36408b819507ba 0x16f44e3413784e6))))) (q (q (w 0xf243aa860f12ba 0x327624d8c9d097a 0xeac352c6a50279 0x1e0c64e8d9b0ace) (w 0x4dc16b849b0ca6 0x4de08b8833012e 0x36409b8ce51015 0x45c419827307ba)) (w 0x2cee2138b3a826f 0x327602f831f0689 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(24,98967322140813),(26,9187586565073077551230),(46,7305658333200229924999),(64,38385920998683330909725752282154319924),(67,1216014784571498502),(75,77682781830419692210806869),(79,5435883867156147364742822828769284),(89,62870636553997930703454343),(98,1040433780048076967),(100,1121527164602957921),(110,468430992672219143),(137,563017029469773901),(139,66527433515093),(154,4649056922774018555943),(155,76171476981948816066011221),(163,21103644531929143125007023640412209156),(164,17614035677211269466238532514847277060),(165,139103388999853),(166,26643054691),(175,1315075283132653572),(176,722989930008403560089340133380),(179,7859141737249454235781),(185,810742502202318980),(188,149741855825782718108185127149784916967428),(191,9445881522749001416894),(195,10847144907794660253702),(200,95668787273862),(201,126455515504774),(212,101716705206406),(213,210474592093025682629977063430),(216,38085074311364760412979222),(223,1806001728584532012),(227,1153025970023342133),(230,130857387212871),(231,2150158270771006118243477641109550),(232,102266259734690),(247,139103322226836),(250,3288719382),(251,468430989384081446),(254,3355828239),(256,140204511650017),(288,6308945958),(291,68723436593188),(308,846777897163456660),(313,761165517469425716),(328,4612172457768168833068),(332,9076897086833086128283),(333,563017031214342189),(343,1139514621721690274),(344,139100905914530),(352,77078356160951918754439330),(354,103915728478370),(360,140200551743650),(364,140202632241302),(366,4685981958661636603942),(380,9445818437715709345954),(383,26106183779),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(390,178125984538628),(402,1468220762757849094),(403,1468229558850871302),(408,1035946674705465478),(414,77682782190776389461254313),(426,15053020595190753755202),(428,923326993851793540),(430,9445881521099197178046),(431,932334193106534532),(432,468400752277372945),(433,986377388634980484),(434,30830486412040401280090116),(435,119860593524899),(448,56826302698418751839305860),(460,9372026984762164437169),(465,1144046262788087982),(466,8486439130392838676616),(474,463922444504473622),(478,1513271053555212304),(499,14351972260597132320786),(502,119860996235410),(505,549493036448129077),(516,990910679573102740),(520,9261364524272049627284),(527,1004350551162929174),(534,139103322226709),(536,441403896880578610),(537,56631157776425),(539,139105000063189),(543,1153045214363582619),(555,1747420847360221188),(584,311992929939422362203222278210),(610,138554573168781),(616,15839297700),(619,1823994134176776196),(631,9003002017000365129861),(632,136905708183736),(635,130857387475110),(637,9408979025203169960124),(645,4575269945379467411500),(650,4169432579004298559535),(651,14647106643978392584196),(652,32038674249289998237212676),(653,57181517570055),(658,1639371844329504812),(659,2150098843603384418182525842767876),(669,1135039063399170220),(679,13503521126143398363182),(680,13503584177088541343790),(681,13503584176538181550126),(692,1080995317645164718),(693,1144046262788145326),(694,1144045712428351662),(699,468430992672546863),(708,140749837713553),(712,1121520014622892201),(731,69827377741886),(762,1139547611432943800),(764,140754200232120),(765,140754200232105),(770,123315119627687931564097602),(778,563017029805252677),(794,1153060608667254972),(796,46733271146546),(798,122106193763040056035655730),(804,572017632325853246),(806,1010196855158174857030877593632),(809,1153061708313116862),(810,131401304367238),(813,1067465824917815432),(833,1153061709319823535),(834,1751936540138848260),(835,1769950938648330244),(836,1787965337157812228),(837,2751725575),(838,1751958533056086060),(839,1769972931565568044),(840,1842008532686258180),(841,9003029011654390005852),(842,19948751844240868136501252),(843,3350793),(845,3285261),(846,3318031),(847,468430992672604201),(849,563017030140862524),(850,77379443665484592276848782),(855,3318049),(856,3350817),(858,3252517),(860,140202833838230),(861,3186983),(863,3252519),(864,3285287),(866,14352044320389790793794),(867,14499618272979467206722),(868,1783483730447679532),(869,14794766178158820032578),(870,1819512527466643500),(871,1842030525603495980),(874,3285297),(881,3350847),(882,8523726907),(884,3219781),(885,9408979010355534823586),(886,4132561606656395673604),(889,3252551),(890,3285319),(891,3318087),(893,14942340130748496445506),(894,14647120165776485146642),(895,14610298737421724516418),(896,14757823148216879308818),(897,756685010740740136),(898,27381252195),(899,32040076255883895471611920),(902,468400752277356551),(903,3911115110478942609412),(904,3252585),(905,495453140528414767),(907,132506252124329),(909,3318109),(911,77380661402831873436532898),(913,127006747828393),(914,3318111),(915,80273342496875),(917,954843394345042004),(918,1134987379439861884),(919,1143994578694602878),(920,1080944183911415920),(922,80273342496854),(923,277331515939624790701357154348),(924,277331515423093440838376136765),(928,1035908187637710950),(929,1008886589873487968),(932,810728206269186100),(933,9445872477612233072813),(934,37783101318059662709923844),(935,631425892747924207922055913554),(938,1117012568181407864),(944,4169432579004164341805),(952,4026966036),(954,4686036006804967399511),(959,15089828501747421822980),(966,73751264213555955991888004),(972,108307734503444),(978,633902378027486212865582768290),(984,119989023840511190087385094),(990,8855473082259450224692),(992,508963935249268753),(994,112711754195080),(996,73751411787505791117041685),(997,11073396756),(998,32040297801484556246286402),(999,262468981064678267941168398340),(1001,633901773675207329297907171490),(1003,1116972980930379896),(1005,1076422440597127216),(1007,752191854459879465),(1012,47831507435527),(1020,36876001003375281740070918),(1027,262474118076930293647676858374),(1033,98531291680769657035685929),(1039,508963938873499696),(1041,468412297619251205),(1043,981897982156013608),(1045,123616465476733269268643844),(1052,463924093772251215),(1053,11073658933),(1054,51682885672982),(1055,563009333223923780),(1056,77380661380308377741394082),(1057,69825297276990),(1058,5704745013),(1059,468430990793293846),(1060,113260906021007),(1061,130857387319462),(1062,5838733332),(1063,8254898198),(1064,1013432525396541492),(1065,51682885394454),(1066,4161183766),(1067,828761848581210248),(1068,103366240919692),(1069,972894631594729605),(1070,1067452076055724084),(1071,1121531561642467497),(1072,141303955292256),(1073,12819202210),(1074,977380083239649332),(1075,1148557009576755388),(1076,141303955308668),(1077,12950091770787864870978),(1078,140204712886453),(1079,30830486412029407640477702),(1080,1153058410315129045),(1081,140202833838296),(1082,4464621033075656753200),(1083,141295700902008),(1084,1139544862318411972),(1085,572017632124526614),(1086,9003024536647971258573),(1087,9445881522748867313852),(1088,1153058408301502633),(1089,1112492474403037332),(1090,102266461036706),(1091,118761551667348),(1092,105015240106146),(1093,3557064724),(1094,140754602655928),(1095,136905774579798),(1096,136905640345652),(1097,1153060609002799292),(1098,139104663568468),(1099,139104663273524),(1100,9335151480773329436841),(1101,4686017992406457778224),(1102,262470492037476332793191841836),(1103,1098981675520925843),(1104,9002970478057333629075),(1105,828761848581210260),(1106,9445881516151260184751),(1107,1153060609606779061),(1108,1139534413132374192),(1109,102266460979345),(1110,218257487486980),(1111,1139529467276443796),(1112,120960776315013),(1113,58279955439636),(1114,47834460618772),(1115,572010484829126688),(1116,8117526762519073726612),(1117,140204713124024),(1118,1153058410314768553),(1119,1085468676608786568),(1120,123709890871443),(1121,69825498669118),(1122,1148554810553467064),(1123,1013431976714764493),(1124,1040432680804884615),(1125,1153060609606820021),(1126,9445746394416664862917),(1127,9445872508950126370985),(1128,1085468676608802952),(1129,136903493566612),(1130,118761551708308),(1131,50583374045237),(1132,7969876198701979140116),(1133,69827377725500),(1134,1099002567919771844),(1135,136905708208312),(1136,4026966052),(1137,882806694182461588),(1138,9371954905175142088846),(1139,15168348324),(1140,2271904730338006202848682145497134),(1141,1099008066618826916),(1142,9445881522749001547998),(1143,103366442483775),(1144,123314603042287727034376258),(1145,9408920450365232382054),(1146,9298258023415256023236),(1147,572010484829143110),(1148,1126021967399051474),(1149,1139544861311606980),(1150,4161183782),(1151,1098979476296319149),(1152,9003074081739215569064),(1153,69827377856604),(1154,90713266470932),(1155,1153054011731607725),(1156,9372026914934182633559),(1157,140754200477865),(1158,120958897053836),(1159,77380144857956366622785709),(1160,140754200477912),(1161,46734814650404),(1162,414377898519330836),(1163,140754200477880),(1164,1153058410315284693),(1165,140754200477909),(1166,1148555905367113890),(1167,11207688214),(1168,136903760986196),(1169,122601385541654),(1170,5704687652),(1171,6308945990),(1172,69825498636358),(1173,140749837828258),(1174,1121515615501844520),(1175,508960090515308561),(1176,77380034168463832845778996),(1177,563017579896676372),(1178,1153058410180960425),(1179,136905037201604),(1180,1067465824246333580),(1181,3557081110),(1182,140750106255527),(1183,9445818456959310561485),(1184,572025878461669447),(1185,572010484829167686),(1186,50583239565348),(1187,22542136033297),(1188,5839142982),(1189,5839167558),(1190,972891881876004997),(1191,5838635016),(1192,9408965512754617892927),(1193,563009333223923732),(1194,103915996954786),(1195,68725651431484),(1196,563003285440069692),(1197,1153060609204068533),(1198,140202498285778),(1199,1099002567651074212),(1200,46732801359908),(1201,8707709976289488437393),(1202,9335043388884110295188),(1203,9335178535359059820717),(1204,139103388934308),(1205,47834460635158),(1206,468396903785209861),(1207,563003285574426677),(1208,108308070047826),(1209,563003286044188704),(1210,9408965512754617868478),(1211,1148553160883396798),(1212,79170608898057),(1213,12818104342),(1214,1153054011731583152),(1215,5570347030),(1216,5838544903),(1217,124259109470341),(1218,5839044646),(1219,29139205685253),(1220,120958896734355),(1221,936845491127328910),(1222,563000534983155732),(1223,1098999269854716114),(1224,999903580410609672),(1225,1144006670839177256),(1226,1148553160883421371),(1227,120960977436820),(1228,58829711253557),(1229,572024227046481959),(1230,563003285440167968),(1231,62128917282833),(1232,508963939410526255),(1233,1153058410315284705),(1234,140754200477921),(1235,140754200355041),(1236,14295916708),(1237,139646432854054),(1238,1067415241476603952),(1239,1099002567651270820),(1240,134155586871460),(1241,4058752127208035762198),(1242,1153022671824634001),(1243,9445881487010712273041),(1244,1126004373065261237),(1245,936845491261546632),(1246,572024230469492830),(1247,136904701427878),(1248,1842020080779714564),(1249,103915996954748),(1250,12685000866),(1251,1153061709118619873),(1252,1153058410180960440),(1253,314470321470415540720478142508),(1254,572025877991931983),(1255,134702254981172),(1256,495453140528185385),(1257,572019281995808809),(1258,1148550408480137378),(1259,1153045214430691533),(1260,1153060607929024717),(1261,9445872513900344737901),(1262,69827377872990),(1263,1153054008375967906),(1264,1153045214162190541),(1265,136904701575352),(1266,132503634845858),(1267,1153024871049216145),(1268,136904701649080),(1269,1108012517093335079),(1270,1153054011731746992),(1271,9335178538109449806012),(1272,1126004373065261234),(1273,1108012517093662791),(1274,10847144917140509089798),(1275,1099002567047020653),(1276,1153060609606951100),(1277,8855473099851636269140),(1278,562996688169050163),(1279,1108012517093875847),(1280,9445881518900173889726),(1281,1022420481855627428),(1282,468400752277233669),(1283,68725584339004),(1284,1022418282630906004),(1285,1148548762367180966),(1286,9372026932528314458153),(1287,114361021636743),(1288,4685981960860727042096),(1289,990895283188695173),(1290,1071978770998018193),(1291,1148550411634221218),(1292,628947897750357090495676924070),(1293,549493036447842323),(1294,69827377872958),(1295,140754200305848),(1296,972891881875767367),(1297,7181320242),(1298,9445872480910767833233),(1299,1153054008107507885),(1300,77380661402821424854696098),(1301,62129588469808),(1302,1116994974048518160),(1303,34088216174613),(1304,490942942623146004),(1305,5838979091),(1306,507923),(1307,53332421550148),(1308,38387305919408949462474773),(1309,47833453936662),(1310,9445872510600199241915),(1311,936862533758886028),(1312,9003002018649834406069),(1313,1148550411634450594),(1314,8117540287063797440645),(1315,8523227183),(1316,508967238012477517),(1317,27490542338055),(1318,1144034165945630846),(1319,936845489248239749),(1320,114361021636741),(1321,1148557009710989502),(1322,121501739794452),(1323,140754602655920),(1324,572019282063188035),(1325,932341889620869256),(1326,981896880765149317),(1327,792728651904958600),(1328,508960089911697440),(1329,62129588469840),(1330,4685981960860727042128),(1331,1135039058835308677),(1332,1747430194417139756),(1333,2150158270771006118243477641134124),(1334,4649056922774018572332),(1335,140750106263615),(1336,8389484636),(1337,68726054076475),(1338,68725651243067),(1339,9150521906049252991096),(1340,69827176046639),(1341,68725986992195),(1342,1148557009174192318),(1343,9445876983410548113534),(1344,140203907317936),(1345,68725651152941),(1346,46731995906053),(1347,9445881516150924902576),(1348,20605184100368234123130393486312914948),(1349,1139543209493676177),(1350,29139809763333),(1351,8523702366),(1352,8523595835),(1353,4021867623168180912174),(1354,141295700902000),(1355,9445881516150925017278),(1356,134702322122836),(1357,572024229395554336),(1358,108312969494662),(1359,9335151503864080212132),(1360,225202523840102409),(1361,9003002017000365523125),(1362,572024229395554366),(1363,1144011620587798544),(1364,69826370846779),(1365,68725181653069),(1366,69825297096763),(1367,140203907670182),(1368,119860593524822),(1369,9408947493957323702462),(1370,118761551470739),(1371,752158315127275528),(1372,50583642480708),(1373,9408947495606255190178),(1374,1153054008510218385),(1375,1116968032187777040),(1376,1117025213370474616),(1377,936845489248256133),(1378,1153060609002537147),(1379,981897982156251301),(1380,77380661402830224773333190),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1383,990904630581035153),(1384,7423673909982550660257605573017646),(1385,1098981675520925859),(1386,134152768102563),(1387,1080983771162443888),(1388,7859209291242790887558),(1389,68726725247067),(1390,972891882010058887),(1391,9076838540037124849798),(1392,73752444949314404689027219),(1393,2535581007852476998544656895000622),(1394,1013431976714739857),(1395,1085481871150817420),(1396,633902378359595188227398795426),(1397,1144046262788169902),(1398,56628204453895),(1399,2150190453584585924434242635448324),(1400,1148554810150936802),(1401,136905372663992),(1402,140754200207544),(1403,1153045214564909263),(1404,140752589619407),(1405,572025879736934494),(1406,126458804101254),(1407,9187451443338951557268),(1408,132504305901737),(1409,1153054009718317232),(1410,10847144930334648459270),(1411,4169450606599229276177),(1412,572019281996005438),(1413,140203907670214),(1414,1787996129121157170),(1415,140204511797470),(1416,16577495204),(1417,9003002020299101733012),(1418,846777897163530388),(1419,1099010815397634221),(1420,123315119501573945978855446),(1421,5132053810961823121390707389276308),(1422,134156258173092),(1423,136905037242564),(1424,119688268305299409180672066),(1425,123709823819924),(1426,1139547611433148600),(1427,17114833109),(1428,9335052399376799014933),(1429,136905171460193),(1430,50583239802933),(1431,572019281391935567),(1432,1153061707239063714),(1433,7010609527006506008721),(1434,140204511797343),(1435,123709823819986),(1436,1153054011597529264),(1437,1153058409979584734),(1438,52232909922324),(1439,67),(1440,139104395952316),(1441,1121520017173348568),(1442,1153060609606975708),(1443,67076786634805),(1444,8187830325),(1445,9445881516150320775343),(1446,77380661375799826956173462),(1447,1153060609606779068),(1448,139102516822164),(1449,1108016365720846543),(1450,140203236540623),(1451,17114652879),(1452,9445881521099398504670),(1453,123153825849411),(1454,2804215883863232159750),(1455,1153060609606951132),(1456,9445881514501254799550),(1457,1067452079008948356),(1458,140754468831452),(1459,57181517406249),(1460,792729751416569992),(1461,103366241099797),(1462,1153061708313141438),(1463,1153061708312993982),(1464,1153061708514320574),(1465,17114833069),(1466,22541464928263),(1467,15503892644),(1468,15839436964),(1469,47834460495904),(1470,1153060607593390268),(1471,1121499673456427156),(1472,1153058410180960472),(1473,6308945987),(1474,8302007727800557535380),(1475,628947897750357090497287733383),(1476,1139544862318411940),(1477,140754200355032),(1478,105011884302446),(1479,140754200232117),(1480,68726725271643),(1481,140754603155672),(1482,15839543509),(1483,9445818464105330450577),(1484,62128917299217),(1485,972894631460708550),(1486,1085486271345229960),(1487,9335065914579634004137),(1488,15101239444),(1489,572025879736934462),(1490,12148088853),(1491,1153054010859307228),(1492,120958427021460),(1493,1153061707440685264),(1494,1153054011597389993),(1495,1842018981268070406),(1496,9003002018649833898131),(1497,1148557009375518910),(1498,118761551200403),(1499,134155922342052),(1500,1013430876934635727),(1501,9408852908469007327386),(1502,1153061706366836926),(1503,1040450275138724036),(1504,118761551691974),(1505,68726724976693),(1506,1135039063399170237),(1507,9224385468831423414426),(1508,121502545084448),(1509,936861434247258248),(1510,1085480221950484616),(1511,140754200477877),(1512,139104395755684),(1513,1153061708514320560),(1514,9445818463005886242992),(1515,1153054011597381808),(1516,134156258173124),(1517,122602056712224),(1518,1148550412036989090),(1519,990910679573217476),(1520,950367285595668612),(1521,1085491219751534728),(1522,1013431976714739920),(1523,1139543211977179324),(1524,9335065929974743187652),(1525,17593662578695),(1526,7969952820925654245509),(1527,51682885287958),(1528,981901280825409620),(1529,9408686253839297642658),(1530,1144046262788145329),(1531,1040440377453437094),(1532,1148548762367180998),(1533,1013431976714739793),(1534,314468809833471633322033012780),(1535,887308094182588581),(1536,9335174030110164943016),(1537,16980517084),(1538,15089819494550180372486),(1539,1148557008301613246),(1540,123709689569415),(1541,6308945982),(1542,633901773896676362166604251298),(1543,170161456337575601869779096912309474443270),(1544,1080985420899663984),(1545,563017029805056045),(1546,9003029034199143522468),(1547,4685914399718014181426),(1548,252559716987521837668862312452),(1549,563000534513369133),(1550,131957436235919),(1551,47834259144711),(1552,572010484829167638),(1553,508966138500735024),(1554,53332622835729),(1555,122601385639958),(1556,22542136016913),(1557,9002961468658854166676),(1558,6308946005),(1559,17114800309),(1560,33551713361930227492012084),(1561,1153061705090981983),(1562,16711950520),(1563,572025879535558743),(1564,140203907317905),(1565,69825498636373),(1566,563003285574426644),(1567,9445881521098727342270),(1568,4464607518428148080678),(1569,617050326306177060),(1570,12550840489),(1571,120960574963860),(1572,1108012517094137991),(1573,81917173448740),(1574,17114800341),(1575,136903963353298),(1576,140204444663992),(1577,1148554810352263394),(1578,828755251309977736),(1579,121509256011858),(1580,1139548160853287132),(1581,103913848479780),(1582,9445881522748867125436),(1583,9261364524271848161428),(1584,1153045214430691535),(1585,2515281262251981731508037960171586),(1586,1153054010859290837),(1587,4685909891720273322016),(1588,4612122914324513988628),(1589,77380624486822979638263982),(1590,9445872513900345131213),(1591,9445872513896049147956),(1592,9150242661430939549736),(1593,9335043388883439091857),(1594,9408979015306290381007),(1595,56628204609558),(1596,3837314625581896466439),(1597,5839044627),(1598,4094124070),(1599,9335052399378812420148),(1600,51682885648403),(1601,16175079637),(1602,572024230469156911),(1603,76771438557433324471173196),(1604,604181237950603219490953248902),(1605,20771337580031890127038055711911231492),(1606,5838782483),(1607,563017029335531597),(1608,46732801286149),(1609,1148555359436914863),(1610,981897982155816976),(1611,1148557009912447198),(1612,1153054010859307213),(1613,53332421533776),(1614,114362363207689),(1615,2515298598550982996049172416266306),(1616,69826371084375),(1617,69826370846742),(1618,95668787273879),(1619,2576128491667288936085707345477676),(1620,1787965340110962692),(1621,1022438075987951764),(1622,53332622811168),(1623,12876304794493026664514),(1624,117108995047510),(1625,1652857348336697348),(1626,1112523263144820949),(1627,1085498366040055973),(1628,163426221028544491710826299398),(1629,572010485164728352),(1630,136905774579814),(1631,1008926177124515936),(1632,262470492037476332790507159556),(1633,1153045214564884688),(1634,68726725247027),(1635,495453140527923222),(1636,495453140527947798),(1637,69825901010991),(1638,1153060609002700976),(1639,7181320245),(1640,490925348289396781),(1641,262472305979671137239970709570),(1642,2576175536713549185944262510354485),(1643,4686022496006420889679),(1644,119687567288493311217205314),(1645,1022421581635739802),(1646,1765480327390117934),(1647,5838979125),(1648,56628405936150),(1649,1062939678187626516),(1650,563003285440184340),(1651,56630687735849),(1652,141304223744096),(1653,572025878663061566),(1654,50583374045252),(1655,4612235519711716900941),(1656,68726724984891),(1657,3210102791484442050579),(1658,46732801130504),(1659,9999654948),(1660,1108016365720846471),(1661,262474119257666047147430658054),(1662,56629010014249),(1663,105010273099817),(1664,1148555360645005502),(1665,468430989316923400),(1666,5839044670),(1667,572018181947047958),(1668,342311506039324676),(1669,121501739794500),(1670,68723436593172),(1671,68726725238869),(1672,1112492474403037348),(1673,972894631460651144),(1674,1652879341253935148),(1675,18777597050402363529304283675741339692),(1676,69827377856572),(1677,21104030009139818081447655068085469228),(1678,9445881521099398504638),(1679,572010485164728400),(1680,1787965338097451012),(1681,2150190453584585937947240675246101),(1682,32038969451239472898433028),(1683,810742502202318997),(1684,2150158270771006118239077111218180),(1685,563003285440184373),(1686,8854932610720404930640),(1687,572024229798355023),(1688,1297089471992569865),(1689,3911115110478942609429),(1690,8275485590897981956027835883208736),(1691,1153060609002799300),(1692,3911101603527679721492),(1693,477429394961874964),(1694,9408879933363896778886),(1695,135806062526660),(1696,9408979015306290380975),(1697,9335119953376042066052),(1698,127006881923183),(1699,12027628455864977121286),(1700,140203907670055),(1701,76471790025018299609038900),(1702,549493036112404519),(1703,16912310364),(1704,57430913236219648715071526),(1705,1085491217603928226),(1706,8302030241950336450612),(1707,3910984495093021786156),(1708,1139543211977179343),(1709,2150173131189928839054456693186604),(1710,8191165085937522491444),(1711,1135026966690889852),(1712,1135030815786934396),(1713,1035947774888738918),(1714,9408852888675247530146),(1715,141304357847136),(1716,109407246106646),(1717,17114833121),(1718,47834259169287),(1719,6936804528615570292891),(1720,981897982156111924),(1721,37783470239414393355223084),(1722,9445561727587871637652),(1723,1148550411030175906),(1724,311992929644143834490854539286),(1725,1148550407473348703),(1726,9408924944069456289844),(1727,139103388934313),(1728,1153061708514443439),(1729,1315084628981489668),(1730,7231862348606625349765),(1731,563000534983155748),(1732,1085469776657326242),(1733,10134634633),(1734,1135006070466060309),(1735,1008905279020638229),(1736,9150657026134043983974),(1737,9076883578784056729766),(1738,1080962874132307989),(1739,932341889620885640),(1740,1153061707239112815),(1742,8892159402078049992839),(1743,9150598493086273863800),(1744,1148554259388268664),(1745,74961075454353280875823120),(1746,77078171670992086292332664),(1747,1139541010336301218),(1748,1148554809681133743),(1749,2150175607069896720337864199553028),(1750,252566065287037951859268665348),(1751,1121530463137759416),(1752,77078245480477032680243375),(1753,1157562008867946598),(1754,122058542571662),(1755,9445881516150521979049),(1756,1153060607929073880),(1757,16174915748),(1758,140204444623079),(1759,9335065932723052249140),(1760,77380587633871624093499554),(1761,7969876220142590550098),(1762,9298258023414249390276),(1763,11207589910),(1764,855785096082735266),(1765,1153054011597365424),(1766,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596469,get4 s2596469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d2096c11d0259 0x5440d64d9b8546 0x18741fb4dcf829e 0xa7c16382f08c3b) (w 0x91407c884504f6 0x4dc14380971ba3 0x76c536409784e6 0x9ce13e81fb026f)) (q (w 0x330619183211981 0x2da6a2c31f1a89 0x12144054dd3811e 0x21de30b88770cee) (w 0x37566168117012e 0x110a6ebc29f0265 0xaf408e86330b6a 0xf241df87550c16))) (q (q (w 0x11c4405847d097a 0x76c2854dd99016 0x3e46ec883c9bb7 0x377608b8dd5012e) (w 0xbcc60e82270d49 0x179c32982bd1aee 0x20d4352c2d714a6 0x377e3c1847d090a)) (q (w 0x37546ee80f9107a 0x21826eac097022e 0x37766ea80970c2e 0x25c30b848510d1) (w 0x25e6168ddd1baa 0x337a6eec79909a5 0x218c1784de1858e 0x24ac44482f09bc7)))) (q (q (q (w 0xaf445d87871113 0x194245dcc2d090a 0x178c41e847d1bc2 0xa1c45d4de58c12) (w 0x379e15e88889177 0x25c2fc84270ef2 0x22ee14380971176 0x1f4a0a3c15d028d)) (q (w 0x37a649582f10412 0x13ca4f7c2bd13dd 0x2dcc1684deb9ad2 0x37be15e88669bdb) (w 0x182432783a702fd 0xbc43a588629be3 0x50c4a3474b9152 0x251e0a18c289153))) (q (q (w 0x9f449281970215 0x30a606c80f9048a 0x1e4c33885cf1345 0x109c3c94df39852) (w 0x19c45e787aa9beb 0x37cc33885cf1346 0x2ffa6f9c8bb1876 0x27e449b84cf0576)) (q (w 0x37de15b8dc097ff 0x2be44134df98506 0x3704236845d0bde 0x1e4c422829f0c66) (w 0x22ec2e78c290ed6 0x30ec6f985b90ce2 0x2be46df8b428bdf 0x109c33889d910a2))))) (q (q (q (q (w 0x1de46fc87aa9bf7 0x37ea6fcc6710b9e 0x37e43388a1f0506 0x17bc61d8df30b72) (w 0x5dc0ac8a6c8bdf 0x9f413d8845124a 0x17bc6f9c0f9048a 0x379607c8de49bf3)) (q (w 0x22ec6fc8dfd8f42 0x35c26ffc5ef0ce2 0x380616884651be2 0x3802701c671179d) (w 0x1db427d886716e6 0x19c42e78e030f72 0x38162f78e01857a 0x251c3b44dff9bfe))) (q (q (w 0xadc5bf80cd136a 0x1e1c6f987b90506 0x37fc2df85e30f42 0x37fe2f786711176) (w 0x287a4f7c5cf13dd 0x37e47024e078506 0x381607c893a9bf3 0x16e42f189ef101d)) (q (w 0x27be6ff85ef1bf2 0x1e4c30485e3138d 0x37fc4f787a10ce2 0x28e22f7c8bb0bde) (w 0xf0c1a248bb890a 0x30846f2882893df 0x1eba6f2c5ef0ce2 0x3e42f78de51c06)))) (q (q (q (w 0x17d621385f49bcb 0x1eba6fcc8050506 0x17bc6f28df91332 0x7ac3be8de29333) (w 0xadc31882831a22 0x173c1ee8b470f5e 0x16e433885110a26 0x13da2f7c5ef1332)) (q (w 0x51c12d46318aae 0x379629882d09333 0xa1c61d8df31bf9 0x380433885cf0be6) (w 0x109c3d54df39876 0x2f3c2f88df51852 0x37cc33885f3050e 0x66449245f18b9e))) (q (q (w 0x30ec65e4df39c0a 0x1eb461487949beb 0x200c50f8283050e 0x30a633885e51bea) (w 0x37cc3d9885d17fd 0x16e42e786170a02 0xa0c61486710b76 0x136c5a3485d850e)) (q (w 0x20f466f827d0c7e 0x1e843c480f9048a 0xf74141828710ba 0x31ba26dcc290bc6) (w 0x202242ec6710b72 0x20c46168427090a 0x16e442e82b713f2 0x37cc33885f90bc6)))))) (q (q (q (q (q (w 0x217626d8c290a02 0x17c433884db1ba1 0x37dc3c44bff8bde 0x19c42dc85cf0ed6) (w 0x19c43b68de69853 0x16fc2e78c291132 0x136c42e8bff1133 0x5ca26dc5f10bde)) (q (w 0x333c3d745f183ce 0xf742f28bcf10bb 0xf74141885c97ff 0x14044fc881c9853) (w 0xfcc3d78899056e 0x204461485f30b72 0x144c288867117fe 0xfce2e785ef09b6))) (q (q (w 0x1d5226dc09103a1 0x21fc433837f0872 0x29f46f885630562 0x1e0c5b982d102fe) (w 0x134a2f7c5e70bae 0x22662eb84cd1a86 0x15545d98de50b2d 0x17bc41a4b73942e)) (q (w 0xc5c0b884d28bdf 0x2ffe02b84f89767 0x27941888bd7158d 0x2f5e26784cd0c16) (w 0x2e22614cac513c9 0x53c0aa8b898bae 0x2b142e08bd698df 0x2b1629485d713f2)))) (q (q (q (w 0x2f5e3d085051061 0x37b4158856314f9 0x350e2b184f494fb 0xab415889e51149) (w 0x141440a852913f2 0x1e22156c6090ef6 0x6b2452c7b30a0a 0x5a46bf8885018a)) (q (w 0x20526bfc4c7188a 0x37963bd8505158a 0xab640d82ad0f29 0x20526f3c2811afd) (w 0x2eda6fac7950a0a 0x1e6a6fbc31702d6 0x13e26fcc76b158a 0x94c1444dfd9432))) (q (q (w 0x3762700c1951bff 0xfcc07c883d090a 0x37666ef8dd89c13 0xfcc40b8e090bdd) (w 0x377e19484f68bdf 0x30b25fbc93d17ed 0x17bc1f9887790ee 0xb3e16789b88bdf)) (q (w 0x26e61f98ce70f69 0x30b423e87830dd5 0x26e47048835032a 0x376461649b987e6) (w 0x21dc1f989b90f3a 0x33322f7c3f30bde 0x2b14404487787a6 0x141463787809373))))) (q (q (q (q (w 0x141456287b298df 0x7bc4dc4ccd98de 0x45a6eccc6f0a0a 0xcec2694df39be6) (w 0x11c46dc8265097a 0x52c6f185db1bb2 0x26e42818de5098e 0x333423e8c6f0a0a)) (q (w 0x45c61684851be6 0xbe643182f8999b 0x20c42f38ded02fd 0x11f466682ad158a) (w 0x140c2828195185a 0xab615e811718de 0x33364928d831089 0x360e1408d7f1035))) (q (q (w 0xbcc43183d3119d 0xab46fc89b90476 0x3332467cc2d090a 0x1a3445a830b0d66) (w 0x76c16582c91ab6 0x1ecc422892519be 0x1f4444482811b2a 0xab4467881d0f36)) (q (w 0x30b4244848b090a 0x2cfc42e8d3a8617 0x2ca44dcc3dd119f 0x36e6616848508fa) (w 0x1e5c3c9842d1a71 0x34ec6bf8810885b 0x2cfc216828116d6 0xc2c27f8db901f2)))) (q (q (q (w 0x121423e82ad022e 0x175c6ee430b985a 0x53c242847d1652 0xa04569442d82aa) (w 0x1dac21685db1653 0xc2e61682ad0616 0xab43c482891ba1 0x26e21f9c3f30bde)) (q (w 0x11f46ae842d81b2 0x2b14352883096d7 0x45c30b8b6b09fe 0xfcc1858c2d08fa) (w 0x9cc66f43f38bde 0x91407c8845124a 0xc2c1f9877d0eda 0x30fc6fa42738bde))) (q (q (w 0x18242b784ff1bda 0x360a1f9c7a11bf2 0x21b25b5c83109fe 0xa045628b6b0e9e) (w 0x11f408b83dd07e6 0xfcc594876a87e7 0x30b418582730bb6 0x9ce15e85ef055a)) (q (w 0x45c2828c3b1011 0x20145d28d3a855b 0x30b459f84850f26 0x19d42f78db9055a) (w 0x1ee2156c2730cee 0x2f5c3c38b6b085a 0x197c33a85ef022e 0x18c2139c2ad04e6))))))) (q (q (q (q (q (q (w 0x3bc0a042ad8652 0x7440628d428283 0xc4447d430b8bce 0x10b6232863287e7) (w 0x15642ab836703a1 0x1704305860d0192 0x26ea297c52f0a62 0x155c5a9422f845e)) (q (w 0xcec0f0859e8ab3 0xcee49b8901099e 0x17be48081e1099d 0x18c630584650c6d) (w 0x268a3a7c1751a89 0xecc25848fb8bca 0x268e3068da68767 0x95a4ddc53518d9))) (q (q (w 0x12744134b2982b2 0x18bc2e0890096a7 0x2e96031810c96d7 0x36fc25d89d910a1) (w 0x77c2be49d995f2 0x31b624e8d62987f 0xac431989a30c69 0x350e0f384d49347)) (q (w 0xe1268bc5411a2d 0xc4423c83cd00fe 0x11041f64d458a6a 0x173c27d40cb8196) (w 0x11062ef895a87db 0x2cea27dc66b138d 0x177c5d946798cf2 0x21de339887692b7)))) (q (q (q (w 0x1f3a4ddc5d71375 0x13fc50847cf85fa 0x28462818d02938f 0xd9259dc6171a95) (w 0xbec5ae436585f6 0x2ece1268cf296bb 0x2fca42bc28110ad 0xa046b24bf392aa)) (q (w 0x2e7e1408b9e99e7 0x2dca681c6671b6d 0x175c4d14b738cd2 0x32262f08c889347) (w 0x228a67dc2fb19f5 0x177c3c648a38502 0x2b8e2868ae28f1b 0x1a9217dc2fb1981))) (q (q (w 0x143c68b46a58cbe 0x7de0c181f69983 0x1c7a352c6a50dd5 0xa046ba46eb85ae) (w 0x160028b048e3f 0xcea582c5d71b81 0x1f3c645433b8ba2 0x345e59f8dac9917)) (q (w 0x9a42ed84771635 0x2d7258dc2c301d2 0xf945d940418082 0x2e7e15b8b9e96bb) (w 0x1baa2c8c2850b21 0x179459246eb8cd2 0x173c33788fa964b 0x5fc6a08c0c91f7))))) (q (q (q (q (w 0xf042af859c82ff 0x350619583449767 0x33ea6a5c4951b3d 0x158450a4d5d82f6) (w 0x48414e4d65893e 0xa7601d8cfa8243 0x96a6bac11d0275 0x125c57b4d7f82ba)) (q (w 0xcb40c789be9b07 0x43402f83449b3f 0x36b60be88149b4f 0x36c624f82db1b61) (w 0x2bc6263856115e1 0x36de52685650069 0x252413f804906c9 0x28cc1ee80d701f2))) (q (q (w 0x36fe3368b809b73 0x37063c985031005 0x374627f85030f35 0x37663c985051011) (w 0x37763d085031035 0x2072637cc6f0ed5 0x12ea6f1c7970a0a 0x2ee26f2c45d092a)) (q (w 0x122c6dc4bb9877e 0x34e661680f91a72 0xc2e6c4890f0615 0x105a6c4c29f11c1) (w 0x26041b24db989ba 0x28f40e84df98906 0x282a157c5db055e 0x5440aa87870aaa)))) (q (q (q (w 0x5c00683069417 0x16cc3194a3d8026 0x13fc3d64e098b82 0x124c56b4e0b8f66) (w 0x383e1c88cfa9c1b 0x1f8a708c24904b5 0x384e3f688fb91f6 0xcea337c66f10e1)) (q (w 0x131c6df866d0a52 0x118423988268677 0x3841f588ae90e3 0x11f42428c7e9b7f) (w 0x225448c8e1298ff 0x11dc5b24e138bca 0x385653e886696cb 0x239c44c80331425))) (q (q (w 0x385e26384770626 0x385a70cc0330811 0x8ac3e94e17857a 0x319c25847d385e6) (w 0x386e1c8836498cf 0x387603d80e70265 0x2da70fc08f027d 0x3886047813f0736)) (q (w 0x2762711c15716ed 0x7542c149d98842 0x11cc3aa4e2583ba 0x8240e84e2788c2) (w 0x38a629e887a8413 0x19ba297c52f0c65 0x5ac4c1466f8bca 0x742716c4c71c57)))))) (q (q (q (q (q (w 0x126c0bf41e783ce 0x5fe30485e70cba 0x3412717c2c713e1 0x3e4651853d039a) (w 0x30620e6c0f9123e 0x288c347491f87ca 0x61c60c86bd07ca 0x7c4c081db051a)) (q (w 0x9f44a7877103f6 0x2cfc122888b19be 0x19dc4ec4e3181f2 0x1d3e3a7887a93b3) (w 0x31fc719c92917de 0x3e426c89d90f56 0x2d124ecc2730f4e 0x11a45a2cb370b86))) (q (q (w 0x3843a44c7f8cee 0x65471889d89c6b 0xb5c6f84e3789b2 0x11842398d711c73) (w 0x1ee432f85e71c2a 0x1e9c3b688971c6e 0x136413981951c62 0x222c5508e309c6f)) (q (w 0x2764550c0f9048a 0x26da71dc4d9129e 0x38ec3dc865f14fa 0x1e243b680670ea6) (w 0x38dc144894f1542 0x2622550c4d90bd2 0xb2c48f498981c2 0x2cfc6058bef0832)))) (q (q (q (w 0x3e4719491f81f2 0x17942784e33890a 0x10641f289989c77 0x5ec59f84850592) (w 0x1fb24ccc24504fa 0x38dc55082731c2e 0x121454789989c2f 0x179448c878e9333)) (q (w 0x38fe2f289189c7b 0xe644df4e418ce2 0x9f4163817505e6 0x2cac12280f919be) (w 0x1dcc3ab82bd1516 0x9cc08580671c82 0xe6631d867101f2 0x2fc24ccc9991815))) (q (q (w 0xb5c23c84651be2 0x39043b987f11c2a 0x384c1cc86710bca 0x9cc55088951c7a) (w 0xe6670b86711c6e 0xe643da8e410f4d 0xe661398aa1112a 0x374a545ce231115)) (q (w 0x12420e4aa180ea 0x384e07e827d1ba7 0xc0270ac5d91c7d 0xc641b38013002e) (w 0xf6c623431d863a 0x1fb423b8e178832 0x3dc5d24e3784e6 0x182c1f488f8974b))))) (q (q (q (q (w 0x5ec0034e3d88ee 0x262418a87429c87 0xaf423b85d9081e 0x107423e81ef0fc6) (w 0x35b402483db1252 0x9cc0ca8c190076 0x91407c827d167e 0x5220f7ccdf0596)) (q (w 0x19dc178414982b2 0x19c599875a9c8b 0x86409781a50236 0xbb40bd814708ee) (w 0x37643f188050ef2 0x39167228b3f0f26 0x24a443d8e131c35 0xa2415e8e45090a))) (q (q (w 0x9f416382c903de 0x3e4066827319be 0x391606780d5048a 0x2fbc48f80491251) (w 0x31fc405848501f2 0x1fb444a84d9032a 0x19dc6f44e4784e6 0x8ac6394de9857a)) (q (w 0x38da725c2ed1c93 0xa246f4880b090a 0x1e0c3f684771c8e 0x13641398e45112a) (w 0xe6406a80f9019a 0xb1c15e82f09bd3 0x13640f7828919be 0xe6406780d5019a)))) (q (q (q (w 0x247a0f7cde90cea 0x247e07c8bef1ba6 0x374e15e84771c95 0xc0a0f7c1ef13b1) (w 0xc3c1f583e906ce 0x102c194832d062a 0x276621283490696 0x13e44ff81510609)) (q (w 0xbc19a85c707d6 0x10944ec840b0812 0x173c720402f8bca 0x14bc5b2433583de) (w 0x19b42e78477057a 0x9cc47d81ee8a5f 0x262c43141ef866a 0x38cc0f7433585be))) (q (q (w 0x10b62168bf083df 0x52247dc2d30fa5 0x203a0a4cb3f048a 0x7bc2ec8b2718fe) (w 0x11c42eb817e93b3 0x27643b987f10fc6 0x13ba0bfc1ef04e6 0xec6b6872f07b6)) (q (w 0xa246e9876889df 0x13bc60c81951152 0x1f743c385d91312 0x7ec16382bd08ee) (w 0x337c07c824504fa 0x3540f780cd09b2 0x13be0bf8399019e 0x276620c8df90835)))))))) (q (q (q (q (q (q (q (w 0x294a277cb2709dd 0x162263fce1308fa 0x22a414487570cbe 0x7ec63f8c19032a) (w 0x91466f827d058e 0x1dcc3f885e701f2 0x136413984ef0f76 0xe6406780d503de)) (q (w 0xe24544417f82fe 0x37ac6db8aea89df 0xf6c2e383e9061e 0x109401788af0812) (w 0x3e423b85e50b9e 0x7bc1cc80cd02fe 0x19bc0f7880f0a5e 0x127c64b402f82fe))) (q (q (w 0x196470a430f8ac2 0x10b2017c17f005e 0x1a0c18782b107da 0x196430487730b9e) (w 0x7bc139802f0fe2 0xfa4623402f82fe 0x13320bfcb571ae2 0x171c1f9430f9956)) (q (w 0x33423b8b5102fe 0x9cc44b87a70732 0x5fe01781ef0f72 0x12240f7c3e30831) (w 0x14be1f28c80885b 0x19be165817711f9 0x2c202ec8e500b9 0x7ec36746838112)))) (q (q (q (w 0x3234519852f1632 0x9140a383e501f6 0x225e445877103b6 0x225c07ec0fd1495) (w 0x135c31e4897848a 0x183429882f88c7b 0x2c7217cc6330c6a 0xfa420345318bae)) (q (w 0xbe2525c5d908c2 0x1e1c15e85d908ee 0x2c6607c88a885f3 0x2d4630482db1819) (w 0x2d7c69b860b0639 0x31fe3058b5e96af 0x314e0aa8c530ef5 0x320626a8d27081d))) (q (q (w 0x2dc264bc49316b1 0x11cc65f4b7185ae 0x1cfa230cb5708c2 0x14f45b744738d7e) (w 0x2dbe0be898496af 0x15940c7832f09f9 0x11a42ec8b44865f 0x26cc1638d98968b)) (q (w 0x12da6ccc0f91a0a 0xc1225bc4210792 0x26ec0098db786ce 0x2fa46df88b10b86) (w 0x12fa4ddc469063a 0x31d25f4c3c50932 0x248c6cc4c75892e 0xb24366492381f2))))) (q (q (q (q (w 0x31b624f8c6c9b33 0x2daa6dfc3131901 0x14a42ec82b70576 0x2da15dc4771126) (w 0x11043c448938432 0x374e22087b296d7 0x295c10c8b570af9 0x37c42f387951ba2)) (q (w 0x21fc433851d10e2 0x1dac3cd87a11bda 0x176462e48718bb2 0x2c1c3b4487f857a) (w 0x1f4c506c831141a 0x18d428e853710c6 0x2c1e2ec84770f0e 0x2c1a5abc4410f71))) (q (q (w 0xaf4438887f17ae 0xe643ca48718576 0x17f462389bd019a 0x12bc22286330b86) (w 0x2dac24285d904a6 0x339c40a43998f36 0x374c129887f805e 0xaec43882bd0732)) (q (w 0x1d743bd87d28733 0x11040bf4b078bb2 0x26f432382c7160e 0x24bc22286330bfa) (w 0x12142ec8399095e 0x268a1ccc2bd10e2 0x50c3b1847711f6 0x1d7247dc5d90f02)))) (q (q (q (w 0x1dec16381430fa6 0x18cc2fe89bd0c8e 0x12142ec817f08ee 0x2c1e19780129347) (w 0x268a5b5c17d05b9 0x21c415d88fb0882 0x1db21ccc399057a 0x21fc3d9487195a6)) (q (w 0x1ee4673881a90ff 0x339c40148fb82fe 0x17042e18dbe9347 0x17644e3851d0c5e) (w 0x36fe195834695a7 0xaf42ec8c5d101d 0x8645374c5d8732 0x200c29f8ad30c8a))) (q (q (w 0x18cc29b85fd02fe 0xe6440485d90c6a 0xaee62e82bd0576 0xaea1ccc53f1991) (w 0x1c0a15dc4770882 0x1062569ca51141e 0x318c1f18c5d81f2 0x11626e9c3b118c7)) (q (w 0x1944e04459995e 0x2e0c297877e995f 0x37a654788288eff 0x270434883e50835) (w 0x38562428c669bf3 0x319c2578c630961 0x1e5c3c582730c2e 0xaec32f89930f42)))))) (q (q (q (q (q (w 0x197c4c98cad0946 0x153a71bc4a30576 0x210c2a7c6430406 0x11c67d4e418b46) (w 0x20a2723c4170832 0x2a546e98e4b8cbe 0x374e5c182730c2e 0x374c5478c6718c5)) (q (w 0x185c5c184af0962 0x2e0e25182bb04e6 0x1b40668e49016d 0x29343978109011e) (w 0xebc6a28e1d01f2 0x11644cf84b30ed2 0x11dc15e8e3d1312 0x185c32f87870fba))) (q (q (w 0x120c242847d04e6 0x121454a8e4b08fe 0x128c15d86171706 0x2e0e1958a1488b3) (w 0x29744c48a4d0e5e 0x197c50682bd1c7a 0x86429e848508fa 0x11141ba85830af6)) (q (w 0x2a542b783b70966 0x11641b48cad090a 0x38dc25182bb0c2e 0x19d47198df488b3) (w 0x11642828503152a 0x128c15d86171c6e 0x283633a879a88b3 0x318e1e683c31499)))) (q (q (q (w 0x2daa633c5c709a9 0x3bc7104dd3890a 0xb4c11584190026 0x103c63983db07d2) (w 0x21fa710c4770bb2 0x1cc40368e2101d2 0x1d8c70e89891a8a 0x12140a18477057a)) (q (w 0x185c54a8a0d0f02 0xc4c25182bb0cea 0x388407488fa90ff 0x26246a2872f00da) (w 0x11dc15e87691c3a 0x197c3d087870286 0x23ee18984a30576 0x5d416380ef00b9))) (q (q (w 0x14fc16e8b0910f6 0x3884074817f0f2a 0x3874381806d0112 0xaf43a889891a8a) (w 0xc4c251876b0286 0x33407c899880bb 0x26243a0806d1c42 0x1d743d68d451c3a)) (q (w 0x50c189817f0ef6 0xf6c62e42dd857a 0x374c16e80e9081e 0x23ec18985d900ba) (w 0x128c15d865f10fe 0x350202ec47708b2 0x3874526872f00da 0x1da44c48c631a8a))))) (q (q (q (q (w 0x50c23b82bd1c7a 0xc4c02e847d090a 0x116425182bb0cbe 0xfa4583830480bb) (w 0x3a420789650b7a 0x52c4ad86291312 0x5fc26683f3056e 0x37446fa8313098e)) (q (w 0x128c15d85d90cea 0x369a02ec05d18de 0x311a16ec31f082a 0x2eb2130c5cd04c2) (w 0x3ec28b44158cea 0x14342878d2c88b3 0x35406786908a2f 0xb34146877110ff))) (q (q (w 0x22e2371cb3f0dc6 0xb0e23b80e90586 0x12bc65683e309dd 0x37a420e84190962) (w 0x6e41468cb889df 0x1a1c0fd86db059a 0x91466f80cf04fa 0x12143c388a30f72)) (q (w 0x3344c0801d09de 0x185c07c8109021a 0x2c9c59f805d032a 0xbe654a82f889df) (w 0x13941b280d51c61 0x20c247dc0490722 0x185c47d887b05f2 0x1074297805d032a)))) (q (q (q (w 0x2a545ab42f981f2 0x11cc0c349998c2e 0x21ec1c884e51c82 0x1740ca82f91332) (w 0x3e420e80490832 0x15ec1ba835485f3 0x206c4788321095a 0x23ec0bf887b0dc6)) (q (w 0xf8c0248b3f04a6 0x302c0fd841d0832 0x37a429780f917de 0x11ce07488a28723) (w 0x1b0a371c7870f72 0x26f443748fb8dee 0xbe41c886e3165e 0x10640fd80490b46))) (q (q (w 0x6546058bef083a 0xbe607c8b2700ba 0x1ac0448c63016d 0x38f411c8e1d0e5e) (w 0x1da415e84771312 0x50c17c847d090a 0x1ae593805d09de 0x1d417cc3130689)) (q (w 0x13be03788568723 0x1b8e5f784e10839 0x21be294867516c9 0x13fc3718b271211) (w 0x391440d490980d6 0x3e44848e31164e 0x6542f482c31c16 0x1ae437806b00ba))))))) (q (q (q (q (q (q (w 0x1ac484c2c302fd 0x36e4650405d80ba 0x34182406b87c6 0x32ac62d86369333) (w 0x11dc31bc5c10bb2 0x239a583c157141b 0x18da584c14f02aa 0x2c1c266463782ae)) (q (w 0x1eac294831317a2 0xc3a583c05d0bb2 0x3a42ec85290626 0x3202187cb0708ee) (w 0x356418e4b079a86 0x17042e1860b160e 0x17642948be718b2 0x19cc220830f08d2))) (q (q (w 0x31844dd430f861e 0x11a433b83131496 0x1743c986738842 0x19745a88c069377) (w 0x33a407c8398960f 0xfa44ae4b5180ba 0x20245a882ba96af 0x26ec1878dd100ba)) (q (w 0xd2c0278340861f 0xc3e339830e9377 0x18bc29a8c611ac5 0xc4c52585d90cee) (w 0x11a459b85c30842 0x1741878b519006 0x328c31f8d4c861f 0x7560ea89c696cb)))) (q (q (q (w 0x271e1e083cb0019 0x2eb64d9827709d9 0x1182603c9a9166d 0x19d411d841517aa) (w 0x104c60b44618a52 0x14fc5d6887b09c6 0x91413e8b27101e 0x202402e80f919be)) (q (w 0x1eaa230c05d08c2 0xb0e02e84610586 0x55c0b48a0d0f55 0x14a418984cd17a2) (w 0x176416184ff1012 0x1072161c67300ba 0x34144d984618c82 0xb0c187467381f2))) (q (q (w 0xc3e24b8e0c8587 0xb0e161805d16a1 0xbb24d9c36919f5 0x16f46244a0d8472) (w 0x132c1384b518b8e 0x15e02b80fe8997 0x27fc425820b035d 0x93c18080c503a2)) (q (w 0xb0a062c5bf04a2 0xcb44f7484b82fe 0xfa418289ff197e 0x311a4f7c5bd07d6) (w 0x1d6c4f78bd581d2 0x376440486290f82 0x53c02e82bb0f26 0x14a41f9890902ae))))) (q (q (q (q (w 0x131c2ec8313099a 0xb0c5bb884b02e2 0x3024196834080bb 0x2cdc52580e3060a) (w 0x17423484211646 0xc4c0a7884b02e2 0x1c9a02ec2c316ee 0xaee009800d002e)) (q (w 0x3102161c50309cd 0x12f2314c5110a1e 0x5dc293484b8cfe 0x9140a482568a4f) (w 0x5e666081788293 0x149c484c8ad04f9 0x27be12280cf01aa 0x13d4279805b0321))) (q (q (w 0x16e42df89f09497 0xaa615489e4982f 0x23d2620c49b1661 0x2d3a624c5af0b76) (w 0x27ec2bd4b4f8c16 0x2c1c31787f10a3a 0xebc0bf87eb0b6a 0x12f43f08ba70886)) (q (w 0x11744538773023a 0x31643f544438c16 0x5fc3f045b589fe 0x229c22185b50fca) (w 0x110e71e860b08ba 0x1e9c2dac2730f51 0x1ff41398894960f 0x174139872a912b)))) (q (q (q (w 0x110e24a844298b3 0x2fc262dc5050fd5 0x2d5a62ecab104e6 0x148465c4b5788c6) (w 0x43400e810898df 0x6141918984803b 0x2c2c02d8aae8647 0xc742338406930b)) (q (w 0x2ca61518b28863b 0x28260b88a091305 0x1f3a640c1db033d 0xfec1fb803d0042) (w 0x1882674c109021e 0x2b8a696c6271ae6 0x15ea300c6030c02 0x1743f14d439982))) (q (q (w 0x55427c4d4584e6 0x1745834d4d82a2 0x2d8c49b4d598f52 0x373a5b1c5d109a6) (w 0x14a42984d738476 0x369e1ba8cd28a63 0x231a435c86b0919 0x3343b84db988de)) (q (w 0x1ec606987b09b9f 0x374e06983e107ed 0x116c23383bf06cd 0x275a6ecc4bb097e) (w 0x124c1b389d788ce 0x37663358dd9092e 0x21c248bc67b122d 0x21c63b682b70bb6)))))) (q (q (q (q (q (w 0x26c25b5c50116d5 0x133c29d8155029e 0x26c60aa814f0386 0x2c3eb8c590eed) (w 0x2b6a706c011002a 0x20e441583550892 0xda41bf8c4707b6 0x1d0426a851d0a76)) (q (w 0x2ddc2ee83130eee 0x36406a80cf0e56 0x4400580150386 0x1df43b78155029e) (w 0x26c20e1c0cd0f0a 0x70c3b688398bbe 0x18820e1ce0d0ade 0xfec2d1830913ee))) (q (q (w 0x20e24fbc44f07ee 0x53c67148398ade 0x1dcc22789530a3a 0x38343c281c31612) (w 0x2b6e2e889b08387 0x239c3b982730e69 0x53c008800b002a 0x15bc56d8e0d82aa)) (q (w 0x287a0e1c1c315b7 0x12ea50fc67d050e 0x116c25d4e2188d6 0x38f628e89029c6f) (w 0x20e238dc71b08a9 0x2b6c3eb877718b2 0x20e6008800b002a 0x1dec2d78a191a99)))) (q (q (q (w 0x5442b784ff1362 0x2b6c3eb81c902aa 0x54600880150016 0x188c28e85dd11d5) (w 0x1e1c2ff8155029e 0x54408b872b0f0a 0x2c56d87d718b2 0x1b220aac011002a)) (q (w 0x19bc44b81c993de 0x33ba44bc77d0ede 0x35448f8ca70c82 0x225c66f8e310596) (w 0x1e1c2ff877d0ede 0x5440aa82a10546 0x31643c288390e92 0x540088adb0fae))) (q (q (w 0x2fec43a48978016 0x33bc23e8ca714f2 0x11ac44b853f15f6 0x1cac0aa82a30542) (w 0x1e1c2ff8151022e 0x70c3bc877d0ede 0x31643c288390e92 0x540058adb0fae)) (q (w 0x10846ec41518022 0x5460a881c30ef2 0x38c20aac66b1755 0x13fc28281c381b2) (w 0x1f5c0a88773022e 0x4441c874915b6 0x2c39a80150016 0x188a0a8c011002a))))) (q (q (q (q (w 0x1dbe28e84c51bae 0x1d023bec51f0c41 0xc0c18384ff09f2 0x35c26b483982a2) (w 0x8442b544d781a2 0x271243ac4f909e6 0x15bc47a4897811a 0x26c63a485df11d7)) (q (w 0x23d250cc07d0255 0x109462e8adb8ba2 0x15bc30b8ada9757 0x5441808359060e) (w 0x2fec44c872c97f7 0x6541298301060e 0xc045ef4bfb82a2 0x141408b872b060a))) (q (q (w 0xd8c1ac835f1562 0x101447a4bdf82a2 0x45c39583070ade 0x14145ef830118b2) (w 0xd7c5588bfb0fae 0x23540a8836306b2 0x2ac408b872b060a 0x5441b1835906be)) (q (w 0x10165fd87d70a0a 0xc1c2b783ff11e9 0x101408b872b0602 0xd7c5588c590a0a) (w 0x1f5c0a8836306b2 0x1cac1828c4717f6 0x1f5c2828ab1022e 0xd641af836317f6)))) (q (q (q (w 0x100c47a43ff82a2 0x45c395840507fe 0x2fec3eb8c590a0a 0x2ac418083070ade) (w 0x5441ac835f06c6 0x109462c87d687ff 0x1774203840391ea 0xc14180856f060e)) (q (w 0xd641af83631562 0x1d41ec440582a2 0x15bc1ecc341068e 0xd641af83030602) (w 0x11ac1ff870302a2 0x15bc2ee8403080a 0xd8c5588301060e 0x100e0a8835906be))) (q (q (w 0x375441c81751c09 0x15bc56d8c490fae 0x1c0c1808727060e 0x3174558872b07fe) (w 0xd7c1ac83630806 0x16441ec43ff82a2 0xd7c18183010ade 0xffc3a4815106b2)) (q (w 0xc04183856f1756 0x5441ac835f06c6 0x17842228aa287b3 0xc041ff89b08807) (w 0x1f5c5588c59060e 0xd641af836307b2 0xc1c47543d982a2 0x54418083590c2e))))))))) (q (q (q (q (q (q (q (q (w 0x16462f28ade880b 0x2bfa393c425080d 0x31743aa842501d2 0xc04202872d18b2) (w 0xd7c1b18ab1060a 0xffc3a4815106b2 0x1f5c08b872a880b 0x2ac420285d50bc2)) (q (w 0x5441b1835906be 0x1d021ffc3ff0e92 0x141428087550b22 0xc1c1ec870307fe) (w 0xd641af830306c6 0x7e4696435982a2 0x186c2bd85831506 0x18441858bf883f3))) (q (q (w 0x2d642aa85c10c1e 0x168c20d430b8cce 0xf662f08b1286c7 0xd041ffc8dd11e9) (w 0x5cc0168344880b 0x23d426681eb06f2 0x207c2a289dc8c37 0x237606786869073)) (q (w 0x2cfc5198cdf000d 0x26c6006835891d7 0xf24604801715ae 0x318426084931547) (w 0x2bfe21386630976 0x20da589c06d0d05 0x2f7e1398bab889e 0x2fe62e988830bed)))) (q (q (q (w 0x174c20685bd0bed 0x109413182670626 0x11442594263906a 0x2fee14187b884cf) (w 0x20d43dc80e917f1 0x98c5fd84250fe2 0x98e3f888350f72 0x206c122817d1355)) (q (w 0x26ae3d085d31c7e 0x23d42e38c4b11a9 0x174c0ab82450626 0x11d44d5867b0c2e) (w 0x26ac23b88369357 0xdc70c49ab906a 0x263c1898be0806f 0x26ac4c7c0370ba6))) (q (q (w 0x13324d5c83504a6 0x10944d54bf98a56 0xa1c57a49ab906a 0x24ac162888897f7) (w 0x312e0d88854858b 0x22141718c1709e1 0x2fec143878705d2 0xbb40b2886285c7)) (q (w 0xb8c6c482870f0e 0x98c41a89ab02ae 0x2ffc56f42638fe2 0x119c22d800c85c7) (w 0x178457042e9806e 0x24fe233893e89e3 0x26ae06180c70255 0x2382570c3eb09e1))))) (q (q (q (q (w 0x20a466f827d1b36 0x17441b824501f2 0x1fc40b487b902ae 0x149a5fdc2631002) (w 0x33c06a8bff8542 0x9f444588e11652 0x20a43dc8c59848a 0x17441b81570fba)) (q (w 0xd12696c7a101f2 0x13da6a6c32d00da 0xc7c0ba8d9b8b0a 0xd8c14f827d05e6) (w 0x18843138cc510c6 0x353439783eb0806 0x22a43b48aa707ae 0x133428e8c83101e))) (q (q (w 0x5b40b884c70626 0x1e1c6ee8bd70a0a 0x1e8407c805d106e 0x29fa6eacd2d0bc2) (w 0xa7c18f81751b36 0x3314313836304fa 0x2a9c5ec851d0c42 0x5f46214d9b8ade)) (q (w 0xf5c6cd881b074a 0x203c4548769154e 0x311c27884450842 0x17441b83eb01c6) (w 0x15bc2f0880101f2 0x32cc2a843a58626 0x68466381f500ca 0x5f41908c8d033e)))) (q (q (q (w 0x3532278c0f916de 0x22a4407455187ae 0x206c2a887691906 0xe94397803b09e2) (w 0x1f740b681710626 0x15bc40080f902ae 0x13c61c78cfa874b 0x375469683a50f41)) (q (w 0xad453f43a59002 0x7a45918aa78d02 0x2a9a621c2b50266 0x864621846b02da) (w 0x17a44a781a5019a 0x375469687a100ba 0x5f44ec4aa782ae 0x2d740cf880f07b6))) (q (q (w 0x44410c8b23188e 0x55c07c812f1886 0x3a408387a100ca 0x336c2664111856a) (w 0x131409288ab0626 0x26d405880b7066a 0x318c5268681011e 0x444231846b08ea)) (q (w 0x1742f48787056a 0x20c43e087690bc2 0x55c6ea8d2d0f42 0xeea058caa700be) (w 0x15f42c0851f19b2 0x1bcc3a2870b0aa6 0x66c1c788130dee 0x32340fd841b02fa)))))) (q (q (q (q (q (w 0x1c475852f07ca 0x424032806301f2 0x20c43e08aa70162 0x34b41298dd5074a) (w 0x20a407c8bfb0f42 0x17441b81570fba 0x2c613188010fe2 0x2eda088c1b104f5)) (q (w 0x118c20541b18ba2 0xcd62358be484c7 0x17841f580e30815 0xeee15b8bc4874b) (w 0xd62638cbd0069 0x12ca205c667150d 0x372a385c44f1556 0xf3c58145338a66))) (q (q (w 0xe6c1bb8d70879f 0x27ac20e439b8872 0x2e123a2c0f90482 0xc4c56d43198632) (w 0x16f42dd85d110fa 0x27ae2a28dcc9027 0x19642f188911231 0x24663db8b070f6e)) (q (w 0x35c2553c21303a1 0x16d43db4b0788ca 0x2d7624283b48b6b 0x24643dc8dfb0f56) (w 0x1e9c3388e3f0f5a 0x1edc3c488910b6a 0x17e2448c7a901f2 0x19c457a49198ce2)))) (q (q (q (w 0x16d43d38891050e 0x19f44d245b58f6e 0x2bd61888bf89123 0x26942dd867910a2) (w 0x315c5a148518cfa 0xed418f847d080a 0x204c3d38b6f07ba 0x185c4d285bb10a2)) (q (w 0x174421380f90b6a 0x1ea43d687890cfa 0x7b45534813943e 0x214614b859f0b3a) (w 0x331c20984e316c9 0x178c4e785f2954f 0x1e9a4e7c7b50cca 0x17ba5b2c7b5189a))) (q (q (w 0x27141798219135a 0xd4263853d0ac6 0xb5c332863b0ba2 0x2804064403589b2) (w 0x271417940c98bc6 0xa1c3b68034935b 0x189201ac7b5139e 0x27140f986270c02)) (q (w 0x7942f74a01853e 0x127c3288a290b82 0x2804179820b0ad2 0x178c3b687a30ba2) (w 0x16d422782d70ade 0x2dbc190866516ca 0xa1c3c480350f5a 0xd63d487b5139e))))) (q (q (q (q (w 0x3e401a8c270ca5 0x2d943d483dd05ae 0x4c201ac7b50cca 0x74429d811b06fe) (w 0xbcc2f784c503ca 0x17442638563138a 0xd428087ad0192 0x16d430b876d05ae)) (q (w 0x273c14387890cca 0xa6201ac56f0f6a 0x178c4d240cb8196 0x1eac14cc7b50cca) (w 0x92c2934035806a 0xf5c45487529403 0x2cd45f74a2981f2 0x36f43d6817d01f2))) (q (q (w 0x1e243d480350f66 0x2cd63da89cf050e 0x35c42ae85331239 0x183c4f28bd30b3a) (w 0x28a459a876d0c22 0xd43d982990f56 0x1ea44e782870f12 0x38fa01ac7b50cca)) (q (w 0x8841b042998ba6 0xed471987ac86c3 0x1ee424282870f12 0xed63da80f9006a) (w 0x14ce16482cb1aad 0x1ea21dac3b50f51 0x16d44f187bd186e 0xed401a87b90f6a)))) (q (q (q (w 0x2bcc3d949cf8ade 0xed63da83b5139e 0x4f24e7c76d1255 0xf446b849e3823a) (w 0x277c11689c487a3 0x1ea259ac92b1453 0xd43dc88651876 0x17944484035876a)) (q (w 0x1ed401a87ab1026 0xed629e89dc806b 0x13cc27a805b0351 0x2b7c089829c8353) (w 0x30b418f838f0912 0x285c3dc85ff12d6 0x1edc3b687af139e 0x3e43d684c704e6))) (q (q (w 0xa7601a85e90512 0x34e41638a2905e9 0xa2414e85e70f72 0x17a43b687af0f46) (w 0x45c28187ad032a 0x27cc20b429d806a 0xf2c581481393ba 0xa7614e87a890cb)) (q (w 0x273e11682b11851 0xc762ee831d1ae1 0x103a4f9c52b17b1 0x240c0b984450066) (w 0x134c3db851d0a5a 0x13642ee8b3b17b2 0x382a59dc56f098e 0x50c5e44b6587a6))))))) (q (q (q (q (q (q (w 0xefc1e187ab0ea6 0x2c1e1bb8b07075e 0x2e1622283af0965 0x225c09e4bb78f56) (w 0xf5c340489785da 0x1db42c4889705ae 0x24c244bc2390bd2 0x287428e853d0ae2)) (q (w 0xb5c17087b91206 0x16ac6e34931858e 0x33401983f7035e 0x27144d5812b01da) (w 0x2a4055808d01de 0x225c498813d0276 0x50c3a9876d0472 0xddc23d843d176e))) (q (q (w 0x1edc22287a70736 0x2292054c7ab160e 0x50c3a980a907ae 0x3552054c7ab176e) (w 0x2a60548377077e 0xc4c2ee84c711e9 0x11ee23180a88157 0x35c41e080ab1c15)) (q (w 0x2c1c1bb80a908f6 0xf84293827c8153 0x19a45ac447b8b56 0x12c45580ae912f) (w 0x1db40a180ff0ea6 0x31c08d81250f56 0xe7c16b813f027a 0x118c3d58d710966)))) (q (q (q (w 0xe6c22283af08d6 0x1ea408b87a706ee 0x11ac3d540c78152 0x1e9c06387b91a3e) (w 0xebc05487a9022e 0x2f62054c035088a 0x171c56d40c78a5a 0xe6e21288d50626)) (q (w 0x2b1206ec0dd15d9 0x35c21cfc6750562 0x167c5d980a918fe 0x19d44e7839f10ca) (w 0x273a1cfc5290eda 0x35643da49318cea 0x2e5a4d5c6170b6a 0x153c32349cf87ae))) (q (q (w 0x188461889dc8a9f 0x17fc2db88db051a 0x35c3e783f48c8f 0x167c334856c960f) (w 0x384623456d8b32 0xbe25cbc3eb16b3 0x22c25dbc06f0656 0x39c71a4bc988d6)) (q (w 0x2fe62338d7097cb 0x23e249fc67f127d 0x118c09648f988c6 0x4cc57389c4825b) (w 0x2b9e3b68be500fe 0x2b9c5f2c0890169 0x2b9e222823f00fe 0x8ac45589c51219))))) (q (q (q (q (w 0x2a5e3348a96921b 0x23b2393c5d30e4d 0x18243288c0d0426 0x23b64d587b68427) (w 0x23725fcc45b17f1 0x78c10448dd81aa 0x7c4454209852e 0x2c4a4c3c98701aa)) (q (w 0x80c68a4b13879a 0x32842db854f155a 0x357a5fdc5ff0912 0x3422606cbb9092a) (w 0x309e1fc83f706e2 0x30a63ec805d0f75 0x5b426781ed04e1 0x14c43c041ed8bbe))) (q (q (w 0x2c5a618c14f02a2 0x260c1804b178bbe 0xd643984c4389a6 0x177c62181710e63) (w 0x31360a887809887 0x30562ef816d1829 0x315e06f80e50e61 0x318e3c782730f21)) (q (w 0x2a7e2ef816d153d 0x31fe3da81170f51 0x9cc3fe4c838f4e 0xc41c24cb38fda) (w 0xc4432d8b1e870b 0x131c2f289ff065a 0x116c23388269a2b 0x177418980c69a5b)))) (q (q (q (w 0x2a4e1468a92818f 0x7ec2d186210c4a 0x3e460582410832 0xc9c47d89f49a73) (w 0xadc33b874a91f7 0x9b412883588e97 0x355613485df02e2 0x5460a88a0b0f01)) (q (w 0x9fc00e804911d5 0x1e0607c8d05109a 0x23ae13d89f504f9 0x2772505cb0707f5) (w 0x1d52583c5b70406 0x9fa6cdc45b08ce 0x83c0c84dbd81f2 0x83e27b83ad00a6))) (q (q (w 0x31326e5c11b0279 0x173c44a4c5398a6 0x37566e88df4912b 0x31325b8c66916e1) (w 0x17844504d739ae6 0x30c66188de69143 0x12da1f9c5d707e5 0x3ac50444b788ce)) (q (w 0x21f6210887c9413 0x2f0245fc287117d 0xfa447c4bc1884a 0x2b1633a8ac491f3) (w 0x21424c7c425131d 0x143454942098412 0x23ee02488fa90a3 0xcea549cc4d1699)))))) (q (q (q (q (q (w 0x140c4e8433b8b9e 0x375e0678e10969b 0xe62130c5df04c1 0x54c06243998a02) (w 0x54e17e847a818b 0x35c20fcca6303f1 0x2d9411d8bd31606 0x20ba23dc66b1c16)) (q (w 0x1cc2581c79f0a0a 0x1e32277cc4d09de 0x3e277800f0502 0x3a3c6c4ff1031) (w 0x215a007c4ef01be 0x3e626800f00e6 0xdc4085804112d5 0x10645a83dd07ee))) (q (q (w 0x13be00780cd1371 0x20f4001838f0e1d 0x233a020c96b0082 0x4ba467c3dd001e) (w 0x62c1d589c51182 0x2024dcc4f909e6 0x74c68c8445053e 0x1c3c5fe8ae307ea)) (q (w 0x179c3dc84890596 0xb1c08c813d1372 0xec024873104fe 0x169412583650226) (w 0x11f41c7831f098e 0x30b44a48e0b1a2e 0x36406b80d101f2 0x365427f8c4d07ba)))) (q (q (q (w 0x233c5338d8d022e 0xf741398b3f10ba 0x38c2007c4ef001e 0x91413e888b0332) (w 0x20607c811701b2 0x4643878d0b1751 0x44c2f38bd70912 0xec2d2835915be)) (q (w 0x35c06883651a2e 0x34ec18f838f019a 0xf743cd896b185a 0x229407c8dd5098e) (w 0x378c6e88b3f0102 0x13be08b82731606 0x329c5d484451505 0x7d42f38bd70232))) (q (q (w 0x18c0ce873115be 0xc7c1c78c8b0076 0x131c4b58c2d0226 0x35c27780f91baa) (w 0x55c12585a501a2 0xad42ef824304e2 0x2cfc04088a5019a 0x378c6e882731606)) (q (w 0x2ea20cec11704ea 0x158c46081d1023e 0x23cc27a832d0606 0x233e62685e716aa) (w 0x5d446781cd17ad 0x141407c819d04fe 0x90c0f6895b09de 0x2044528dd5098e))))) (q (q (q (q (w 0x33400781171ba2 0x3e406b80d11a2e 0x67608b800f1ba2 0xfdc1b8844b0081) (w 0x3e41ee819d07f2 0x3c6f182731606 0x1e34417400f822e 0x7b41218d168083)) (q (w 0x3e406680d701a2 0x133c18888b30a76 0x20942ef81690e46 0x104263882f09fe) (w 0x22ca0cec11704e6 0x9ba0cec19d1b1a 0x2c5c06280cd0502 0x1c8c263895b001e))) (q (q (w 0xc2445a85df02d2 0x17fc5a340c58e46 0x13be24586c683db 0x13ba3c6c0810f71) (w 0x17fc61681130912 0x2cfc13987b70f5e 0xc7c23e892689df 0x5443c68b0b0616)) (q (w 0xc2e00780c509b2 0x31418581c309dd 0x15bc0ca85070e66 0x31626c8117001e) (w 0x36ea0e1c52d1671 0x34ca185c52b070a 0xe161fa83f714e2 0x16bc687851d17b1)))) (q (q (q (w 0x131c26c88131c8e 0x212a277c3dd139a 0x11f42448385088a 0x112c4b8450787ba) (w 0x27342838e4709de 0xf742ff811310ba 0x13be26c800f07a6 0x1eda2d7cc0d0971)) (q (w 0x9cc277879f1be6 0xca410744ef818a 0x1cce1e985570932 0x12f23c6c31113e5) (w 0x212e1e9845f092a 0x1ccc6af867f001e 0x177c3c680c504e6 0x391a277c00f09de))) (q (q (w 0x3c1e985071bd2 0x17fc089863b09b2 0x2fea42ec3dd139a 0xd4c5038d0f03be) (w 0xf7427789cd10ba 0xd4e26c800f0ade 0x281c68787391571 0x13be1ee834f0896)) (q (w 0x4c00683031615 0x3c3998a4d002e 0x1cce1a98151018a 0x1e342ef846f0615) (w 0x3c1e987330622 0x183c64b40c5818a 0x307c5d747338cce 0x323c39483f70b4a)))))))) (q (q (q (q (q (q (q (w 0xe3c643848f08a6 0xf742518c2d12d6 0x3e413988370fba 0x3142158733091f) (w 0x123a062c00f06a6 0x19fc38f43538856 0x1e7c69d80cd1b1a 0x1e1441288190a06)) (q (w 0x3140078273022e 0x44c24585068e3f 0xd4c38f85ff185a 0xd4e59f800f07a6) (w 0xd4c00786671095 0x1ae244806a86a7 0x1c7e13988251165 0x140c3cf87171b19))) (q (q (w 0x1c7c0078273022e 0x1c7e13980c51032 0x15bc33384ef091d 0x1ee2247c71f001e) (w 0x20a469d80d90e2e 0x11ea38bc00f167e 0x74469d8c4501b2 0x340c5e983670576)) (q (w 0x2cfc1a980c50e2e 0x45c2cf852d10ca 0x8ec247800f07a6 0x27f417d42bb801e) (w 0x138406b80d104fa 0x45c277896b1a76 0x194a1b3c0f907ba 0x11ee5e9855b05be)))) (q (q (q (w 0xd9e3ca879706cd 0x314007856f0576 0xd9a15dcb3f0e3e 0x8f45504367967e) (w 0x141c1da89ec8e2f 0xd9c1e9867f0476 0x44c007856f018a 0xf7438f89cd0bfe)) (q (w 0x44c28342bb8576 0x1c7c00783d30bfe 0x3e44b58c2d071e 0x326423d8d6286cf) (w 0x123c6ee877b13aa 0x3c616847d06ce 0x2043d6819506a6 0x31408b82bb0a06))) (q (q (w 0x2060898384801f 0x13d2062ca170815 0x179c2e0891d040e 0xd4e33584bc8577) (w 0xd9e51187cd0b59 0x1d1c1aa84890a9d 0x75c68c43b58c0a 0x56e0ad819f03b2)) (q (w 0xa8c68c81dd11c1 0x2b8c22a890283b3 0x240a23dc6c50e2a 0x140c3c7448f99a6) (w 0x19ec5e745078fca 0xa3c146827a8c0b 0x1c7e03f8b128e2b 0x1062394c0e11761))))) (q (q (q (q (w 0x13c607c894909e2 0x23ea39cc4e11a2d 0x3e44a484190906 0x19406b810a8ef7) (w 0x9cc02e87e48f9b 0x212e1c789408fbb 0x21761c6838b13b9 0x1c540ef851f14d5)) (q (w 0x1e3a459c6250c42 0x6ba467c79f00ba 0x125471b47cb8f96 0x249e50f879e91e7) (w 0x16d24a0c5631239 0x218413e82451c0e 0x249e493817d0946 0x249c4b8c0f90ffd))) (q (q (w 0x128c43089a6924f 0x211a493c9271032 0x2f1a423c50302fa 0x116c59b49a7823a) (w 0x22140d649b987d2 0x27561408169188a 0x21ea4f9c1430ecd 0x19cc24289fd89ca)) (q (w 0x3c4194a0781f2 0x33646e14a23924e 0x17c010844d0d12 0x43c1fb80f301ee) (w 0x209445a83090212 0xfbc21483dd0fb2 0x2a22526ca23101a 0x12bc0238389088e)))) (q (q (q (w 0x105c65684b1107a 0x20341ee87d9104a 0x4321c4c0d71446 0xf744e0882b13b2) (w 0xe24241847f1a6a 0x209452680d701a2 0x288c40683dd0fb2 0x25f424e8d5e8713)) (q (w 0x2dc44e2855d1b02 0xb5c3c28abd047e 0x6760ce8b029057 0x50c3b388251056) (w 0x45c511880d0712 0x19a40ce43899066 0x20cc08b88250712 0xe261eb8340833b))) (q (q (w 0x674415cc3b106d 0x23ea0ceca23101a 0x3234519896b09c2 0x1e9207dc11701f6) (w 0x1e9611d866905ae 0x2c7a4e0cb0f0339 0x183c6af85390622 0x28ce5788785123a)) (q (w 0x178c4e0847d0e89 0x2cac2b18a33098e 0x27060ce8a23101a 0x28ce5118c3b1019) (w 0x20da02cc05911c9 0x239651988191382 0x27063db879f19ce 0x20346178b5d106d)))))) (q (q (q (q (q (w 0x23944e0819d1446 0x2d72472c79f01f2 0x155406449c181f2 0x127432840c98cc2) (w 0x1d462a46618c1e 0x5d442681430ece 0xa1c12280f904fa 0x23940ce8a23101a)) (q (w 0x30bc41548e581b2 0x6742da8a23101a 0x47c09545b591ca 0x2a1a08fc0ad1156) (w 0x38cc41b482b8cd2 0xce43ff880d1616 0x5cc0718bb50842 0x31c5bb80710e5a))) (q (q (w 0x206458183130aa2 0xf6219cc79f0a06 0xc4c3c28ad908c6 0x288e2318c4691cb) (w 0xfa447281730066 0xd1419488e59abe 0x31c3c685510672 0x20642ee8b770626)) (q (w 0x1e7c58183d70a06 0x6760ce87fe8673 0xce62f483390fde 0x1d9c1e98b191019) (w 0x1546581879f0672 0x1e7c19c8b190ecd 0x10845df8d5e8673 0x154419c880d1372)))) (q (q (q (w 0x1fbc2ee83130f1a 0x140c40c8b030b6a 0x2fba19cc7ff0f3e 0x155c107817508fa) (w 0x2032156c2ad0782 0xab46af89b91c66 0x1fbc2ee878d01f2 0x2c2c41b87ff0b6a)) (q (w 0x31c3c688e4855b 0x16d43f785dd16ee 0xab4194832d0ffe 0x311c6448d26855b) (w 0x31e40798daa8aa3 0x2c8c406841b082e 0xfac396801b0066 0xdfc1b4855107b6))) (q (q (w 0x133447a815703d6 0x1fbc2ee8b770626 0xc7c19687ff0b6a 0x1e7c3c287d9104a) (w 0x154615684c70672 0x131c5bb83130c35 0x6762f4819c91cb 0x1fba472c5dd11c9)) (q (w 0x154415688e5033a 0xc4432d84cc9467 0x1b469e88368cb7 0x1ffc3e087671c66) (w 0x101432d8421101a 0x2ddc189815711ea 0x28cc2ef819d0fde 0x131c156882f0aa2))))) (q (q (q (q (w 0x218a0cec3390f3e 0x1144310455182da 0x424657810e9467 0xd544788266949b) (w 0x99e326848308fe 0x19363d98d7d0f11 0x29ae24284490c8d 0x1952543c485160d)) (q (w 0x4f409d899500a2 0x46c15582d7182e 0x12c423e84850f72 0x1ea43a983b90286) (w 0x131c2ee85ee9543 0x17be10c857d0a3a 0x131c5bb87df09e9 0xd42f48c830bce))) (q (q (w 0x293450286908fbf 0x160c25588f1174a 0x121457186470a5e 0x1ee42a3854514d6) (w 0x320c2f7853d0fbe 0x2a8411c8789114a 0x17a43d187af0516 0x35643db87a90ade)) (q (w 0x1a2f7c219006a 0x251c07b80f3140a 0x22943a988a9022e 0x17bc44288ab0f12) (w 0x1ea42b787a30eda 0x2b72079c219006a 0x17a401a45ef865a 0xc6e18d8408806b)))) (q (q (q (w 0x1f7e393898f1351 0x171c5f0802d11cd 0x26a62278cec931f 0x1cec1aa85251a1d) (w 0x240c42886248a4b 0x177458e473b8bfe 0x2a8633f8c6490a3 0xd5c43e82e917c1)) (q (w 0x131c5bb831311ea 0xba6210856f0bba 0x85a4b3c5d712cd 0x293c3a94ab98ac6) (w 0xde43e080f302e6 0x55c01887ab03d6 0x2ddc17484cd11ea 0x131c6ac87890626))) (q (q (w 0x1ed464185dd0f66 0x19a414e4031806a 0xa763de8c3681e7 0x2f22174c4451c79) (w 0xdbc3104a4f8842 0xe4256ec451095a 0xf5c507439187ae 0x2fe44634a0f847e)) (q (w 0x1cda463c4211ae2 0x191c24384810f46 0x191e3d3844f0f5e 0x16ac1fd8533145d) (w 0x1ebc3858c8f06e6 0x191c0ef85ff089e 0x17fc312862103be 0x26ac3db87a7089e))))))) (q (q (q (w 0x1e9c07987b90ade 0x320a079c7ab0f12 0xd43da80f3114a 0x2a419b803681e7) (w 0x2c2c50b882b02e6 0x191e3b680c716ee 0x90416b8c33198d 0x191c3d6817d01f2)) (q (w 0x1b1a56fc7890cd2 0x2b8c36d862108a2 0x16941258543059a 0x9f4663827f08fe) (w 0x3e40be83210482 0x2bc447287ac95e3 0x185c3d187af063e 0x1ee43d48adf0f66))) (q (q (w 0xc43d648e58f12 0x1ea456f88e516de 0x1eac07987890f72 0xf6c59d87ac91cb) (w 0x1ea42ff89cd1a5e 0x146c0ad869095bf 0x2ff4474835502fa 0x2a1c3d187b315be)) (w 0x2b742db852f186e 0x29ac18985ff090a 0x56e3c487af0f52 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378741267),(3,25389877416323669033009156),(6,119860593524869),(7,123703179010133),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,2147663877),(23,1139537711398051893),(24,8855477585861829001268),(26,16711581748),(27,990910679572848773),(32,9298240003512342618217),(43,11208417426),(44,9371954905175142023303),(46,139102516093015),(53,572014883949469783),(64,309521885453449596278091169870),(67,1216014784571498502),(75,9482387620504831451221),(79,5435883867156147364742822828769284),(84,121510062096436),(85,1135039062996590796),(88,139649050722388),(89,62870636553997930703454343),(98,9408924972110761820322),(99,132506655039661),(100,9408961006405741428833),(101,9076897086833220346011),(110,468430992672440327),(121,1008922876844507188),(125,4464503925739771723795),(126,47832111587335),(136,4649056921673768730646),(137,563017029469773901),(139,66527433515093),(143,56826044398954177753129097),(144,9224358429639392583858),(150,120410818642060),(154,4649056922774018555943),(155,4649056922774018572325),(160,999903581216817175),(163,2576128482901506729126833940480006),(164,2150150837689940076354300782198788),(165,139103388999853),(166,26643054691),(168,15503483006),(169,262468981064588178354757353476),(170,140202833838288),(173,4320598954771518997020408824995892),(175,1315075283132653572),(176,722989930008403560089340133380),(179,7859141737249454235781),(185,810742502202318980),(188,10323037394719604420295150453715546521963369480196),(191,139103724535895),(195,10847144907794660253702),(200,95668787273862),(201,126455515504774),(206,1135034110965678201),(212,9076870067985174700209),(213,210474592093025682629977063430),(216,136904701411492),(223,1806001728584532012),(225,1153054010858930349),(227,1153025970023342133),(228,262463237744585288282276175893),(230,127002116546622),(231,2150158270771006118243477641109550),(232,102266259734690),(234,38387859393796452441759781),(236,69827377405997),(243,851282595832701090),(246,572025878730129461),(247,51683154124822),(250,3288719382),(251,57181517258799),(252,309522188459730804174412554292),(254,3355828239),(256,140204511650017),(260,9445818447611515347106),(263,71939609662745970086559912),(265,633902378470275654318923940002),(279,1085481871150817416),(288,6308945958),(291,68723436593188),(304,619044376919515667490628083877),(305,9002997515050207035540),(307,1010196855158174857030407831584),(308,846777897163456660),(313,16979255381),(328,4612172457768168833068),(332,140754200355029),(333,563017031214342189),(334,594280738733010265543226875956),(340,1085471426193268898),(342,1135039612752035964),(343,77380587498728999716487330),(344,139100905914530),(349,77078282337941328869294242),(352,77078356160951918754439330),(353,4464607518428148318249),(354,140749837770914),(359,137451571470517),(360,140200551743650),(364,140202632241302),(366,7674728292422779461664),(369,9076838540037124849815),(372,130306959990909),(380,117111948624008),(381,262474421489161483201370275844),(383,26106183779),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(389,72845898136035275568480424),(390,178125984538628),(391,9408920465212465315952),(396,1013428677710028948),(397,8117540287063461625989),(398,557138912105542943020330418228),(401,6912925703),(402,1468220762757849094),(403,1468229558850871302),(407,9076838540037728886919),(408,1035946674705465478),(410,123709958037712),(412,1134999473396588649),(413,9335174030110903140520),(414,77682782190776389461254313),(425,1148541614937571536),(426,15053020595190753755202),(428,80273342496881),(430,9445881521099197178046),(431,932334193106534532),(432,508963935249285137),(433,67625804152854),(434,3763487110841554223108),(435,302088200514816231442559287346),(448,56826302698418751839305860),(450,37782326469237425478156364),(452,1085486270741250193),(456,1085484621473587345),(460,572019281995571222),(461,9298280541412520460436),(463,139104395624500),(465,1144046262788087982),(466,990910679572979859),(473,436900846203306001),(474,8275537588913694137928542201675842),(477,1080994216388567221),(478,1513271053555212304),(487,1153054010859167920),(488,72845824353563129039429684),(492,8117553797861740028052),(499,14351972260597132320786),(502,1148557009912176828),(505,16980394189),(511,9298258023415256064196),(513,959382182505652317),(514,76171329727817778147672260),(516,990910679573102740),(517,9408924972110761820336),(520,9261364524272049627284),(522,1139543212715278505),(527,1004350551162929174),(534,69825095983126),(536,441403896880578610),(537,56631157776425),(539,139105000063189),(543,1153045214363582619),(544,140754468642997),(545,9445872500154771120212),(555,1747420847360221188),(556,1787976885251268612),(560,4685972942114318180374),(569,117110136447138),(573,1416267480067650652310865052586768851905495086),(583,21104030001713084503193089843122503746),(584,311992929939422362203222278210),(603,1153045214564884685),(610,138554573168781),(613,73753219640495810817704084),(616,15839297700),(619,1824004582758588422),(621,837764099563708551),(631,563011532180086869),(632,32040297760950510600945670),(635,130857387475110),(637,140204511772897),(643,8486457129394494054484),(645,4575269945379467411500),(650,4169432579004298559535),(651,131948576833616),(652,32038674249289998237212676),(653,57181517570055),(658,8275532637153536919841301003255852),(659,262463237744544753136515039236),(663,6308945939),(664,139104396042404),(665,4685950410921437724716),(669,1135039063399170220),(679,110621398517234025747955790),(680,105015508508834),(681,13503584176538181550126),(684,1108018014988288207),(692,1080995317645164718),(693,1144046262788145326),(694,72846488530926476014780590),(699,468430992672546863),(708,140749837713553),(712,9187519004479382159494),(727,76170628661465486542340220),(730,138546787311701),(731,69827377741886),(759,1040450275138216071),(760,851279296895164548),(762,1139547611433017528),(764,140754200232120),(765,140754200232105),(768,37783470270965980770877486),(770,136905708413109),(778,563017029805252677),(781,5111771407403280209428415736250533),(782,4612240007916302082068),(788,544994385696464934),(792,1139544861982810300),(794,1153060608667254972),(795,626468994877572400713565511733),(796,46733271146546),(798,21103786620222155856239404744622260228),(803,77077913371524761883312180),(804,572017632325853246),(806,9408650187103824937000),(809,1153061708313116862),(810,131401304367238),(813,1099002567651278984),(816,1153061708849963198),(823,69822545518633),(825,572014334193623110),(828,136905372737758),(833,936828446482432135),(834,1751936540138848260),(835,1769950938648330244),(836,1787965337157812228),(837,2751725575),(838,1751958533056086060),(839,1769972931565568044),(840,1842008532686258180),(841,9003029011654390005852),(842,19948751844240868136501252),(843,3350793),(845,3285261),(846,3318031),(847,468430992672604201),(849,563017030140862524),(850,1148557008100040866),(855,3318049),(856,3350817),(858,3252517),(860,140202833838230),(861,3186983),(863,3252519),(864,3285287),(866,14352044320389790793794),(867,14499618272979467206722),(868,1783483730447679532),(869,14794766178158820032578),(870,1819512527466643500),(871,1842030525603495980),(874,3285297),(881,472934592031678486),(882,8523726907),(884,3219781),(885,1148553161084747938),(886,4132561606656395673604),(889,3252551),(890,3285319),(891,3318087),(893,14942340130748496445506),(894,14647120165776485146642),(895,14610298737421724516418),(896,14757823148216879308818),(897,756685010740740136),(898,27381252195),(899,32040076255883895471611920),(901,563003285440143392),(902,468400752277356551),(903,3911115110478942609412),(904,3252585),(905,495453140528414767),(906,4094124054),(907,1085481873298497681),(909,14942295096402295554124),(911,13758505095),(913,127006747828393),(914,3318111),(915,1121517267790217412),(916,1098999269854716051),(917,954843394345042004),(918,1134987379439861884),(919,1143994578694602878),(920,131951194325124),(921,1148550411634614491),(922,80273342496854),(923,277331515939624790701357154348),(924,2129868435642554380353053873291268),(925,4686035995257410584622),(928,1035908187637710950),(929,1008886589873487968),(930,1108012517093523543),(932,810728206269186100),(933,1139534413132374178),(934,37783101318059662709923844),(935,69820151979125755559075862),(938,1117012568181407864),(944,4169432579004164341805),(951,76171182140351086490263674),(952,4026966036),(954,4686036006804967399511),(957,30831187460381595394179111),(958,563017031214661709),(959,1842023930479697924),(960,47834393460768),(966,134156593717453),(972,108307734503444),(978,1148550411634155682),(984,14647097636781151133702),(990,8855473082259450224692),(992,508963935249268753),(994,112711754195080),(996,73751411787505791117041685),(997,6494015113551380127764),(998,46731995824133),(999,32039670540121858879045636),(1001,633901773675207330398156898449),(1003,1116972980930379896),(1005,1076422440597127216),(1006,1139537157682937943),(1007,9187469457736521384104),(1012,47831507435527),(1020,36876001003375281740070918),(1027,262474118076930293647676858374),(1033,609136323132990187280387465298),(1039,508963938873499696),(1041,468412297619251205),(1043,981897982156013608),(1045,1148550411634475184),(1052,4686036006805034360880),(1053,11073658933),(1054,51682885672982),(1055,563009333223923780),(1056,77380661380308377741394082),(1057,69825297276990),(1058,5704745013),(1059,544992184458616854),(1060,113260906021007),(1061,69827377619015),(1062,5838733332),(1063,8254898198),(1064,129757875970212),(1065,51682885394454),(1066,4161183766),(1067,99517145038984),(1068,103366240919692),(1069,972894631594729605),(1070,69827377635407),(1071,1121531561642467497),(1072,141303955292256),(1073,12819202210),(1074,140753663271088),(1075,1148557009576755388),(1076,141303955308668),(1077,262472306053458114634320543810),(1078,140204712886453),(1079,16980517077),(1080,139100570279988),(1081,140202833838296),(1082,76775866424604137023455430),(1083,139104395993264),(1084,1139544862318411972),(1085,572017632124526614),(1086,1099002018432434381),(1087,1842008535035191302),(1088,1153058408301502633),(1089,1112492474403037332),(1090,102266461036706),(1091,118761551667348),(1092,1153024871049273506),(1093,3557064724),(1094,140754602655928),(1095,136905774579798),(1096,16712122593),(1097,936828446616649777),(1098,16980549752),(1099,1148555360108077278),(1100,9335070422577039343748),(1101,4686017992406457778224),(1102,262470492037476332793191841836),(1103,1098981675520925843),(1104,959370087072440467),(1105,99517145038996),(1106,8855247895680609230900),(1107,1153060609606779061),(1108,53329065590801),(1109,102266460979345),(1110,218257487486980),(1111,1139529467276443796),(1112,120960776315013),(1113,20771662167917444825235713096273002518),(1114,47834460618772),(1115,572010484829126688),(1116,8117526762519073726612),(1117,4685950429614880497685),(1118,1153058410314768553),(1119,1121528809709142152),(1120,123709890871443),(1121,69825498669118),(1122,1148554810553467064),(1123,68010268689593448699166772),(1124,1040432680804884615),(1125,1153060609606820021),(1126,9445746394416664862917),(1127,6198664521646495924264),(1128,1085468676608802952),(1129,136903493566612),(1130,118761551708308),(1131,50583374045237),(1132,7969876198701979140116),(1133,69827377725500),(1134,1769950940997263366),(1135,136905708208312),(1136,4026966052),(1137,882806694182461588),(1138,67706487482959784242380852),(1139,15168348324),(1140,2271904730338006202848682145497134),(1141,10847144909993683369990),(1142,12080611380),(1143,103366442483775),(1144,123314603042287727034376258),(1145,1153045214363582677),(1146,9298258023415256023236),(1147,572010484829143110),(1148,137453853434069),(1149,3763487110844574400551),(1150,4161183782),(1151,1098979476296319149),(1152,9003074081739215569064),(1153,69827377856604),(1154,90713266470932),(1155,1153054011731607725),(1156,1787965339305558020),(1157,140754200477865),(1158,990889235673391244),(1159,77380144857956366622785709),(1160,140754200477912),(1161,46734814650404),(1162,414377898519330836),(1163,136905708413112),(1164,139104932790456),(1165,140754200477909),(1166,1148555905367113890),(1167,4685932413567103205380),(1168,136903760986196),(1169,9445881440825787473990),(1170,5704687652),(1171,138555177050236),(1172,69825498636358),(1173,140749837828258),(1174,1121515615501844520),(1175,508960090515308561),(1176,139104395600034),(1177,563017579896676372),(1178,1153058410180960425),(1179,136905037201604),(1180,1067465824246333580),(1181,3557081110),(1182,140750106255527),(1183,1085491219751674061),(1184,9408970012505484394658),(1185,572010484829167686),(1186,50583239565348),(1187,53329065574417),(1188,5839142982),(1189,5839167558),(1190,972891881876004997),(1191,5838635016),(1192,9408965512754617892927),(1193,563009333223923732),(1194,103915996954786),(1195,68725651431484),(1196,563003285440069692),(1197,15168086149),(1198,140202498285778),(1199,1099002567651074212),(1200,46732801359908),(1201,8707709976289488437393),(1202,9335043388884110295188),(1203,1139548159443697837),(1204,139103388934308),(1205,47834460635158),(1206,468396903785209861),(1207,563003285574426677),(1208,16912449559),(1209,563003286044188704),(1210,9408965512754617868478),(1211,1148553160883396798),(1212,79170608898057),(1213,12818104342),(1214,1153054011731583152),(1215,5570347030),(1216,5838544903),(1217,124259109470341),(1218,140203907670151),(1219,3557031941),(1220,120960574783635),(1221,936845491127328910),(1222,563000534983155732),(1223,7859263342685864657033),(1224,999903580410609672),(1225,1144006670839177256),(1226,1148553160883421371),(1227,120960977436820),(1228,65894242622850079749456006),(1229,572024227046481959),(1230,563003285440167968),(1231,62128917282833),(1232,508963939410526255),(1233,8486511133005321773097),(1234,140754200477921),(1235,1126023616800710866),(1236,563003285574426692),(1237,16980017204),(1238,1153025970024071330),(1239,1099002567651270820),(1240,8043708269820587851889),(1241,61961359424410016878747654),(1242,1153022671824634001),(1243,9445881487010712273041),(1244,15101288661),(1245,118761216049287),(1246,572024230469492830),(1247,136904701427878),(1248,572013784035156009),(1249,103915996954748),(1250,12685000866),(1251,132505782591621),(1252,1153058410180960440),(1253,314470321470415540720478142508),(1254,572025877991931983),(1255,1153054011731288209),(1256,495453140528185385),(1257,572019281995808809),(1258,99517145071778),(1259,1153045214162231501),(1260,252569087675446006927650267140),(1261,9445872513900344737901),(1262,69827377872990),(1263,1153054008375967906),(1264,1153045214162190541),(1265,122060489080974),(1266,132503634845858),(1267,1153024871049216145),(1268,136904701649080),(1269,172884213875458018691234231915361341915180),(1270,1153054011731746992),(1271,982956430162043181591093911573),(1272,1126004373065261234),(1273,1134986279256858657),(1274,10847144917140509089798),(1275,73752813663472761250160660),(1276,1153060609606951100),(1277,8855473099851636269140),(1278,38387195225429858958237718),(1279,1108012517093875847),(1280,262463237486290336104581316612),(1281,1022420481855627428),(1282,468400752277233669),(1283,4685941425714831745063),(1284,117110337872005),(1285,32039928803546090068017158),(1286,855787295642820753),(1287,16174424199),(1288,544992182982221832),(1289,990895283188695173),(1290,1071978770998018193),(1291,1148550411634221218),(1292,846771848037433489),(1293,549493036447842323),(1294,69827377872958),(1295,16711950505),(1296,972891881875767367),(1297,120410819149972),(1298,9445872480910767833233),(1299,1153054008107507885),(1300,1153054008107475106),(1301,62129588469808),(1302,1116994974048518160),(1303,34088216174613),(1304,490942942623146004),(1305,563017030879158349),(1306,507923),(1307,53332421550148),(1308,38387305919408949462474773),(1309,47833453936662),(1310,124809201172684),(1311,936862533758886028),(1312,9003002018649834406069),(1313,1148550411634450594),(1314,8117540287063797440645),(1315,8523227183),(1316,508967238012477517),(1317,9076870067985174610088),(1318,15089828501748629897236),(1319,15101239429),(1320,114361021636741),(1321,1148557009710989502),(1322,121501739794452),(1323,140754602655920),(1324,572019282063188035),(1325,932341889620869256),(1326,981896880765149317),(1327,792728651904958600),(1328,508960089911697440),(1329,62129588469840),(1330,4685981960860727042128),(1331,1135039058835308677),(1332,1747430194417139756),(1334,4649056922774018572332),(1335,140750106263615),(1336,8389484636),(1337,68726054076475),(1338,68725651243067),(1339,9150521906049252991096),(1340,69827176046639),(1341,68725986992195),(1342,1148557008704086178),(1343,9445876983410548113534),(1344,140203907317936),(1345,68725651152941),(1346,46731995906053),(1347,572025878663061551),(1348,20605184100368234123130393486312914948),(1349,127007887630356),(1350,29139809763333),(1351,8523702366),(1352,8523595835),(1353,9445881515600564813974),(1354,141295700902000),(1355,1148550411634589886),(1356,134702322122836),(1357,572024229395554336),(1358,108312969494662),(1359,1139534963693494445),(1360,132506252443861),(1361,1080987620258488526),(1362,572024229395554366),(1363,314470019275912682452529242134),(1364,69826370846779),(1365,68725181653069),(1366,69825297096763),(1367,140203907670182),(1368,119860593524822),(1369,9408947493957323702462),(1370,118761551470739),(1371,752158315127275528),(1372,77077544251975361669415054),(1373,9408947495606255190178),(1374,1153054008510218385),(1375,1116968032187777040),(1376,1117025213370474616),(1377,936845489248256133),(1378,139104395690146),(1379,981897982156251301),(1380,77380661402830224773333190),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1383,990904630581035153),(1384,7423673909982550660257605573017646),(1385,7674638260566366494760),(1386,134152768102563),(1387,1080983771162443888),(1388,7859209291242790887558),(1389,9298280541413392875716),(1390,563017030140936269),(1392,972894630655205523),(1393,309519165997544756919495245870),(1394,1013431976714739857),(1395,596751481910216643057493450804),(1396,633902378359595188227398795426),(1397,1144046262788169902),(1398,56628204453895),(1399,2150190453584585924434242635448324),(1401,136905372663992),(1402,134156593676493),(1403,1153045214564909263),(1404,140752589619407),(1405,572025879736934494),(1406,126458804101254),(1407,1148554810285105372),(1408,132504305901737),(1410,9445872513896586608802),(1412,1745059),(1413,140203907670214),(1414,1787996129121157170),(1416,16577495204),(1418,846777897163530388),(1419,132506319233197),(1420,53332152754193),(1421,139102516609205),(1423,136905037242564),(1424,119688268305299409180672066),(1425,123709823819924),(1426,1139547611097522360),(1427,17114833109),(1428,562979093835259945),(1429,136905171460193),(1430,50583239802933),(1431,572019281391935567),(1432,1153061707239063714),(1433,7010609527006506008721),(1434,140753663099042),(1435,123709823819986),(1436,1153054011597529264),(1437,4888632707161250827652746806550580),(1438,52232909922324),(1439,67),(1440,139104395952316),(1441,1121520017173348568),(1442,140754468741333),(1443,67076786634805),(1444,8187830325),(1445,9445881516150320775343),(1446,544996034964144169),(1447,1153060607593504956),(1448,127007754363015),(1449,9408843893572164190248),(1450,140203236540623),(1451,17114554581),(1452,120960574963859),(1453,123153825849411),(1455,1153060609606951132),(1456,9445881514501254799550),(1457,9187496469987362930820),(1459,57181517406249),(1460,792729751416569992),(1461,572019281996005417),(1462,1153061708313141438),(1463,56630687875113),(1464,17114734799),(1465,1148557009375518882),(1466,22541464928263),(1467,15503892644),(1468,15839436964),(1469,47834460495904),(1470,1153060607593390268),(1471,1121499673456427156),(1472,1153058410180960472),(1473,1071978770997584007),(1474,121510061416480),(1475,628947897750357090497287733383),(1476,139104396001444),(1477,140754200355032),(1478,105011884302446),(1479,140754200232117),(1480,68726725271643),(1481,140754603155672),(1482,15839543509),(1483,14765695123),(1484,62128917299217),(1485,972894631460708550),(1486,1085486271345229960),(1487,139103321890985),(1488,15101239444),(1489,572025879736934462),(1490,47831507533831),(1491,1153054010859307228),(1493,9372080965826292457557),(1494,4058752127208035762239),(1495,1842018981268070406),(1497,1153054009650970799),(1498,118761551200403),(1499,959381083732123783),(1500,123709823844559),(1501,9408852908469007327386),(1502,1153061706366836926),(1504,136903493550278),(1505,68726724976693),(1506,1135039063399170237),(1508,123709555384453),(1509,936861434247258248),(1510,1085480221950484616),(1511,140754200477877),(1512,139104395755684),(1514,120960574963893),(1516,134156258173124),(1517,122602056712224),(1518,1148550412036989090),(1519,9371513496330056687701),(1520,950367285595668612),(1521,1085491219751534728),(1522,936845489248239751),(1523,1139543211977179324),(1524,1153054010859258063),(1525,17593662578695),(1526,7969952820925654245509),(1527,51682885287958),(1528,981901280825409620),(1529,1148517422460141730),(1530,1144046262788145329),(1531,9445773406117482078383),(1532,8302030245798761365556),(1534,314468809833471633322033012780),(1535,20771337532983820851159295846537904132),(1536,9335174030110164943016),(1537,16980517084),(1538,15089819494550180372486),(1539,123709823819940),(1540,123709689569415),(1541,6308945982),(1543,170161456337575601869779096912309474443270),(1544,1080985420899663984),(1545,563017029805056045),(1546,1017926228882399405),(1547,135802438254779),(1548,252559716987521837668862312452),(1549,563000534513369133),(1550,131957436235919),(1551,47834259144711),(1552,572010484829167638),(1553,508966138500735024),(1554,53332622835729),(1555,3136315798696392441860),(1556,558512880086581315),(1557,9002961468658854166676),(1558,6308946005),(1559,17114800309),(1560,139103724544169),(1561,1153061705090981983),(1562,16711950520),(1563,572025879535558743),(1564,140203907317905),(1565,69825498636373),(1566,563003285574426644),(1567,4169459613796068098093),(1568,1153061707440390306),(1569,72543888064565304504762502),(1570,12550840489),(1571,120960574963860),(1572,1135042911891194052),(1573,38085074302353163111727126),(1574,1966243),(1575,136903963353298),(1576,140204444663992),(1577,140204443983974),(1579,131953543258246),(1580,37782842869967503350857750),(1581,8855391985029087920169),(1582,1139530566720929996),(1583,9261364524271848161428),(1584,1153045214430691535),(1585,139102449369128),(1587,1099008065612054692),(1588,4612122914324513988628),(1589,77380624486822979638263982),(1590,1148544363783618662),(1591,20771479616315401206964439781539463174),(1592,9150242661430939549736),(1593,9335043388883439091857),(1594,1148557008704381135),(1595,56628204609558),(1597,5839044627),(1598,4094124070),(1599,1116991670614401076),(1600,3837197513300155637798),(1601,1117009267900874804),(1602,572024230469156911),(1605,2535563669437339004807910449528836),(1606,5838782483),(1607,563017029335531597),(1608,46732801286149),(1609,1148555359436914863),(1610,981897982155816976),(1612,1153054010859307213),(1613,53332421533776),(1614,114362363207689),(1615,2515298598550982996049172416266306),(1616,69826371084375),(1617,69826370846742),(1618,95668787273879),(1619,2576128491667288936085707345477676),(1620,1787965340110962692),(1621,1022438075987951764),(1622,53332622811168),(1624,117108995047510),(1625,139104865648760),(1626,1112523263144820949),(1627,1085498366040055973),(1628,163426221028544491710826299398),(1629,572010485164728352),(1630,136905774579814),(1631,1008926177124515936),(1632,279808000370424893023302664236),(1633,1153045214564884688),(1634,68726725247027),(1635,495453140527923222),(1636,495453140527947798),(1637,69825901010991),(1638,1315097823993462788),(1639,7181320245),(1640,490925348289396781),(1641,262472305979671137239970709570),(1642,2576175536713549185944262510354485),(1643,4686022496006420889679),(1644,119687567288493311217205314),(1645,1022421581635739802),(1646,1765480327390117934),(1647,5838979125),(1648,56628405936150),(1649,1062939678187626516),(1650,563003285440184340),(1651,56630687735849),(1652,32039928803546090067722260),(1653,572025878663061566),(1655,4612235519711716900941),(1656,68726724984891),(1657,1148541612185690274),(1658,46732801130504),(1659,9999654948),(1660,1108016365720846471),(1661,32040297760945562395926534),(1662,56629010014249),(1663,105010273099817),(1664,1148555360645005502),(1666,5839044670),(1667,572018181947047958),(1668,342311506039324676),(1670,68723436593172),(1672,1112492474403037348),(1673,972894631460651144),(1674,136904701485191),(1676,69827377856572),(1677,21104030009139818081447655068085469228),(1678,9445881521099398504638),(1679,572010485164728400),(1680,1787965338097451012),(1681,2150190453584585937947240675246101),(1682,32038969451239472898433028),(1684,2150158270771006118239077111218180),(1685,563003285440184373),(1686,8302030245798761267240),(1687,572024229798355023),(1688,1297089471992569865),(1691,1153060609002799300),(1692,4612163451671110410292),(1693,477429394961874964),(1695,135806062526660),(1696,936862535100989575),(1697,18777536198221792417160497933645725740),(1698,1139533859148005463),(1699,12027628455864977121286),(1700,140203907670055),(1701,1117016417612955768),(1702,1040445876286398599),(1703,16912310364),(1704,57430913236219648715071526),(1705,1085491217603928226),(1706,6936804533561963102321),(1707,3910984495093021786156),(1708,139100301500468),(1709,2150173131189928839054456693186604),(1710,262474119257666047147430453287),(1711,1135026966690889852),(1712,1135030815786934396),(1714,1148544912465641617),(1715,141304357847136),(1716,109407246106646),(1717,17114833121),(1718,47834259169287),(1719,6936804528615570292891),(1720,981897982156111924),(1721,12349415587),(1722,122060489080982),(1723,1148550411030175906),(1724,311992929644143834490854539286),(1725,1148550407473348703),(1727,238718270792957957),(1728,1153061708514443439),(1729,1153061707440652495),(1730,7231862348606625349765),(1731,563000534983155748),(1732,12684009508),(1733,10134634633),(1735,1008905279020638229),(1736,9150657026134043983974),(1737,9076883578784056729766),(1739,932341889620885640),(1740,14905541226988338266156),(1741,9150598491986426708088),(1742,8892159402078049992839),(1743,136904701239431),(1744,1148554259388268664),(1745,74961075454353280875823120),(1746,77078171670992086292332664),(1747,269902968640626434002379194434),(1748,1148554809681133743),(1750,1080990361922641959),(1751,1121530463137759416),(1752,1148555360443424943),(1753,1157562008867946598),(1754,122058542571662),(1755,65894242622850078675615876),(1756,123709958062285),(1757,16174915748),(1758,5838979110),(1759,972891332119953543),(1760,8486511172590022500448),(1762,9298258023414249390276),(1763,11207589910),(1764,855785096082735266),(1765,122058542899342),(1766,2535563671855448907461402672087084),(1767,9999712309),(1769,50583239565331),(1770,1080990365681393769),(1771,3557064723),(1773,4575269945379467411493),(1774,9371981909726180876393),(1775,130857387548838),(1776,12818505781),(1778,1153060607929049304),(1781,74357719596934544566665238),(1782,140204712648866),(1783,140204713083100),(1784,9445881522749001294014),(1787,134155922120837),(1788,15089828503949330661380),(1790,76775866424604137023193254),(1791,136351858360373),(1792,136351857418281),(1793,139104933036213),(1796,1153060608063275196),(1797,8855473082259047522356),(1798,2072739),(1799,33551602663466231138934790),(1801,51682885386247),(1802,572010484829118496),(1803,8117526740523002028054),(1805,4095636590559383044100),(1806,990909028627521669),(1807,999912929481638033),(1808,1153045214564909269),(1809,15503892517),(1810,508963937866588197),(1811,9335169515514951745656),(1812,1076430136238858262),(1813,124259109511301),(1814,127007888580741),(1815,1126003273486450751),(1816,459414994304696340),(1817,127002116628567),(1820,1153061709319946447),(1821,136904701550776),(1824,110621398472192531379150926),(1825,207993875794613580256837255172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c2b780310539 0x3cc3d588e50f52 0x1eb432387b88063 0xc43c488a50a06) (w 0xd43da89ab0f6e 0xf6c409415b81e6 0x56c59d84850b7a 0x1eb418984c70f52)) (q (w 0x1edc0188503114a 0x1eac3c480f31356 0x1ea2018c0350f6a 0x2fba079c7ab1c66) (w 0x1eb407c86e3140e 0x1eac3d4848501e6 0x56e1e383d081e7 0x1eb42f384c70e89))) (q (q (w 0x120c07c841d0642 0xa763d580f30f72 0x6e425582230b01 0x13940a182cd1a72) (w 0x1a444fa801d09fe 0xd5436886c30dc2 0xf8c56e86c50df6 0x10640fd80490b46)) (q (w 0x2fbc605852f083a 0xc40ca87a30f5e 0x1eac07c829d01e6 0xd43da8d590f6e) (w 0x15ec30085ac87a3 0x13fc27284e303f6 0x14646824d18f6 0x1b0c4c0800707ca)))) (q (q (q (w 0x1e040868109003a 0x114425384a50df6 0x6543d187af089e 0x1edc07c829d0062) (w 0x11fc01a87b51ab2 0x23aa002c7ab07a2 0x1b7c0fc86c109fe 0x7ec30082cd0c4e)) (q (w 0x180c4278c1f04fa 0x1ebc45985a50b46 0x3cc01881950f46 0x35643db80f9053a) (w 0xf4423f80350f6a 0x1a20fcc0050f56 0x43400e86971302 0x267c0fc84a911e2))) (q (q (w 0x1ebc1e8847f000a 0x3e401881950f46 0x1db46bb40058f56 0x1ecc07987b90062) (w 0x1eac257847d000a 0x1a42548d3880d3 0x35643db87ab0f5e 0x12b2034c0350f6a)) (q (w 0xc43b680691af6 0x1ecc3d580f30f72 0x2b9c6b84069800a 0x50c3a98b7102b6) (w 0x3cc3dc8b570f56 0x1c326852e82b7 0x434084801d1302 0x1a422787a702b6))))) (q (q (q (q (w 0x1e8c07c80050f66 0x3cc3dc8031032a 0xd43da8d590f6e 0x2fe2002c7a90f56) (w 0x12018c00516e2 0xc63dc80311542 0x1a63d3800f0f51 0xd43da80050062)) (q (w 0x3c55087a68063 0x1ea401a87b5000a 0xbcc29e8b8c81e7 0xa2428e823b0b36) (w 0x189414f89df1206 0x1db41cf87b70bfe 0x111401880050cfe 0xc601a80f30152))) (q (q (w 0x2a605488730009 0x1e9c235849b0971 0x1ed400287a9001e 0x1e9c21080a9006a) (w 0xd43da87a9001e 0x2e6a054c7b9000a 0x3ce00283c90842 0x56e07c8d070481)) (q (w 0x23b430b80f30155 0xd43da80690062 0x112c39d4069800a 0x122c290848e8157) (w 0x1ebc3d48ca71942 0x3ce00284a30f46 0xb2c16485ff19de 0x1ecc70589dd143a)))) (q (q (q (w 0x1ed405480310f7a 0xb2c05541f9806a 0x26c08440ab8152 0x1b4c26b82230216) (w 0x9dc0c2868f0d9a 0x207c5a684ed0a42 0x2ac435884b19ae 0xb2c4ee81f9001e)) (q (w 0x382c50e8cef0592 0x1ebc03487ad0f7a 0x1ecc00284a30f46 0x17fc01a87b50062) (w 0x231a034c0a911da 0x1403483291372 0xd42db847d1906 0xf6c59b40ab8152))) (q (q (w 0x1ea46418bf9082e 0x1a418f80050652 0x2a40558641006a 0xc741f587488157) (w 0x1e9c2108e2d1372 0xca419687a9001e 0x1ed405581f9914a 0x1a40188005006a)) (q (w 0xd40fc87b48157 0x160348031000a 0xc43d980f313b9 0xb241658c7f0152) (w 0x17fc0558a1d19de 0xc43d980350152 0x1ea2002c8ed000a 0x139c2d08645175a)))))) (q (q (q (q (q (w 0x1eb43de8069063e 0x1ed401880051c16 0xbd2002c0a9006a 0xc633d82f10552) (w 0x292a01ac93110ed 0x1a62f38555098e 0x86411f89791421 0x2ae4aa80048153)) (q (w 0x312079c7770069 0x311400240c587a6 0x11742368ab083f3 0xaa615b8004853b) (w 0x271218ec3710c29 0x125c55843718eee 0x16c1a3439f8926 0x11763c289d487a3))) (q (q (w 0x270c07181890e59 0x90c135826f02ce 0x178422e817504fa 0x5a4140805d01f2) (w 0x218c4aa8b1482cf 0x1544134445d85a6 0x11b63c282b501d2 0x36f4166824b04f9)) (q (w 0x10644ec848502fa 0x1d9a247c06501f2 0x2794455882f0f82 0x93c0ab878505da) (w 0xad4074826d04d2 0xce43cf85e108da 0x139e4b8810c88db 0x21340be8c8d000d)))) (q (q (q (w 0x1940ce87ff1032 0x1f641f7868b09ce 0x1b7424744e78f3e 0x323410184130d12) (w 0x2dbc6de8cc70482 0x6743ff881902fa 0x1f640318065020a 0x1a209c3390f3e)) (q (w 0xc8c646800792da 0x67440c448f82fa 0x1f641f7894f091e 0xce412984e70826) (w 0x6763ff880d0f3e 0x5f429e84f71031 0x90443d831f02ea 0x2c5a209c0f91252))) (q (q (w 0x221c2d7448f898e 0x47423584211ac2 0x67423580e9025e 0x8d4179419d856a) (w 0x183c32842b38566 0x270441b44e78bce 0x38ec46288190aa3 0xa0c3cf85e1084a)) (q (w 0x6744198927101a 0x24345b4419d8ffe 0x118c4cb459b938a 0xb4424f813c8b5f) (w 0x227464287368c03 0x18562db86450726 0x191e4218b2f17f9 0x22ac11a88631b95))))) (q (q (q (q (w 0xc6e233831a8c9b 0x20c234bc24d1401 0x16d43f747459842 0x218c01847498ffe) (w 0x2b54141867b144e 0x1d12018c5d50506 0x20243fd80f9185e 0x1fea3a2c005084e)) (q (w 0x30d440447539876 0x231441887530edb 0x143a282830baa 0x10cc239879a8e8b) (w 0x20543fd8485189a 0x175446288311c76 0x1fac3b68283084a 0x1414180310e8a))) (q (q (w 0x36e422f8ad68063 0x30b423e8af90976 0xf244dc8ad68867 0x11ce23584c118c2) (w 0x109c33e84330fd6 0xc3c57b8ad68867 0x10ce21987fa8e8b 0x3e41228c770f35)) (q (w 0x1d4c5c588148ea7 0x16d23a9c5fb0ff6 0x3643b6c273187a 0x10943fd87eb0f0b) (w 0x9023a9c8090ea6 0x1e6c2428e331b5a 0x1e2633288310ff6 0x1fac21288870735)))) (q (q (q (w 0x1cc23d1c0cd01b2 0x31223d3c0e701c2 0x1e243a947a988ea 0x1e2601884331012) (w 0x28343b181430211 0x3e41438771053e 0x12142db82c70f46 0x19944188671105e)) (q (w 0x20243a987890ff6 0x79a219c0310866 0xcfc46888bf041a 0xbd417b82970412) (w 0xa1c11d8d730bf2 0x19ec49541e78cf6 0xa5e06c8c688413 0x82633d8a290411))) (q (q (w 0xf5c1798bdd0b3d 0x251c3ac4753847e 0x1e443bb867b0ea6 0x2424364475383ce) (w 0x131c3fa817d1996 0x1d4c40085ff0d26 0xa840ab815d0ba2 0x1dc44928b29053e)) (q (w 0x1e443fb844f01b2 0x2cfc4b7824503ce 0x9cc3bb8ac48ea7 0x1d4e3a98749057a) (w 0x2fbc719817d0fc9 0x1e263f0848501f2 0x3e40648c770fc9 0x9140f3878f05ae))))))) (q (q (q (q (q (q (w 0x1f843c787890fe2 0x2d8a064c1e70ea6 0xc4c46a88e70066 0x246c2dd85bd084a) (w 0x79c33d82530192 0x31aa064c0310866 0xb7c43182d30a5a 0x2bf40278be28ea7)) (q (w 0xa645e083d3119a 0xa6633c842707a6 0x20f43c4caf917e1 0xf4c260843908fa) (w 0x3e433c84270cf6 0x1304237867b0532 0xa66213867b07a6 0x109c33d83d313c1))) (q (q (w 0x1e8c57c8ab08f47 0xf4c26084390532 0xa6633c84270cf6 0x200a33ccce70f25) (w 0x19ec3f986791716 0x1d0c05d86868cf3 0xf5c5078a510d52 0x19c3ad8145047e)) (q (w 0x1f345bd87e90216 0x1fcc3f180f901b2 0xa643c98679084a 0x10cc06481e7167e) (w 0x25bc3c740318062 0x1fea05dc7930f22 0x40c0d040c999ce 0x3d40a3888b03cf)))) (q (q (q (w 0x23f467082c901e2 0x3243cd429982fa 0xe5405040c9902a 0x272c0a2885d13ba) (w 0xf7c229844f19aa 0x7c01181ab07f6 0xc0008029130e 0x1abc3698ccd044a)) (q (w 0x1b24366868f0d6a 0x36449288450542 0x6ae1228ccb03b2 0x11ac4dc8bb915ad) (w 0x356c40483690842 0x1ac37184850916 0x1fac3fd80f919be 0x7643e8881d0356))) (q (q (w 0x33da035c82f102a 0x10ce6038b2302ae 0x10ca33cc495134d 0x281c120443388d6) (w 0x50c1de46a9890a 0x202435487fa877b 0x6ac3f544338866 0x2074417806b0866)) (q (w 0x20c40ca88150fa2 0x60c0fb820480d7 0x6ae16581fd0a96 0x10ce3f5805d0ff5) (w 0x211421947a3924a 0xa3466f87fa8867 0x6ac30b881d1bb6 0x10cc3d18245102a))))) (q (q (q (q (w 0x1eb64c388ac8f57 0x8123d5c7ab1059 0x7f42a58183148e 0x137c37242058596) (w 0x10cc1028ddb18fa 0x185c122881d0f46 0x17413987ea8867 0x1ac21987aa8a97)) (q (w 0x32440a882d1062 0x152c3fd406b8062 0x55c28e8ce28193 0x113c44589530867) (w 0x12ec1e4830e8f47 0x1fac210846b0982 0x20246b3830f801e 0x35468682cc8f57))) (q (q (w 0x2b7437d82fb0dc2 0x10742d183e30642 0x60c66f84190a5e 0x1b8612280f904fa) (w 0x114437dc2a114e9 0x1a2436d86ff059a 0x1ebe06780d511ba 0x1ebc44581370ee1)) (q (w 0x614370847f0906 0x1eac66f827d0306 0x32441787fb01f2 0x207440a806b0c76) (w 0x914018882d0fa2 0x189460d8a6c80d7 0x384c4c0810d094e 0x33c06a85a31832)))) (q (q (q (w 0x9f40fd8e310ef6 0x32666f824501f2 0x1fac0648e2318b1 0x1f4440e80f912de) (w 0x18ec3fd882f09b2 0x32401787fa8193 0x3882064c06b04a6 0xc3c3fd41378842)) (q (w 0x20b406488091ace 0x3c3fd40c98062 0x11ce239830f8fd6 0x1b3c1da884b0839) (w 0xda40ec82cb0592 0x1fec56b80f90b6e 0x19dc4178499092a 0xed623e87d1103a))) (q (q (w 0x11cc187c421061d 0x1ca4028830088e7 0x16c409d813d080e 0x2b5c1f48679023a) (w 0x11ac5e48db91772 0x3c3f5827b058e 0x11cc1da87fb01f2 0x13641228c4d061e)) (q (w 0x7ec6ed43b59062 0x11ce13e827b0e2a 0xed44048e330ff5 0x20b403580c91062) (w 0xdcc376406b8062 0xfec01486ec8193 0x22721dac88b12a6 0x1d1233cc2051a5e)))))) (q (q (q (q (q (w 0x1d164048d6713ae 0x9c44a4802d1441 0x20c42ff8625053e 0x2b5c3a28445077e) (w 0x172c1ed83e90812 0x3ac42d83150636 0x17842a5882f0946 0x1cc218ac00f0fd6)) (q (w 0x3c3f58315156a 0xc4416806b000a 0x116c5dd43158ff6 0x128c6b38745087e) (w 0x4fc0258d128637 0xeb429e8645058e 0x302419584990126 0x17fc00787eb15ae))) (q (q (w 0x290221fc54b105e 0x178443e843f08b6 0x12e222dc00f0fd6 0x302421f847d08ce) (w 0x116c1ed83e90832 0x3c3f5831b1062 0x1418a87fb01f2 0xc56018882d00d6)) (q (w 0xc5218dc32b0681 0xc3e018882d061e 0x177c18ac4c70809 0x30f406688a31baa) (w 0xfd44b58309063e 0x45c1ee842901f2 0x1462683ef089e 0x20bc187880900d6)))) (q (q (q (w 0xc441687fb0a96 0x37541898314880b 0x2240368d96862b 0x1fc39888ab15ae) (w 0x4cc70e89890236 0x111415a85af025e 0x159c5c1443f989a 0x1f439881d115ae)) (q (w 0x38744c4811b00fe 0x16bc626812f0266 0x46405980fe88b7 0x4f409f864d024a) (w 0x116c60883c3011e 0x11f4242883105ae 0x20746268d39056a 0x1d8c002843f0ff6))) (q (q (w 0x20bc20287eb00d6 0xc441687fb0a96 0x1e6a059c30f1012 0x31340598b191146) (w 0x20243fd806b000a 0x1ac00280e9061e 0x45a035c4050fd6 0xc7437640b39baa)) (q (w 0x188448a83fb02ba 0x113c2d585a31836 0x1ec2cd412599ca 0xea409c430f80e2) (w 0x92450d43a98276 0x200400787f0880b 0x1dcc0078776887f 0xc66210831888b7))))) (q (q (q (q (w 0x152e3fa800f0fc9 0x1536243854d13b9 0x34642cdc1dd04b9 0x19a455e46ed8546) (w 0x49606c81248e8b 0x1ffc3a4816708d9 0x11b62228c4682cf 0x1fca3b1c7dd0fe9)) (q (w 0x114468d477b9a8a 0x15ac1d5898a8f57 0x34a22b5c1c115d6 0x14f461b47af81aa) (w 0x9640678cb88f67 0x1ede29d89008f6b 0x20323dcc49d1ae9 0x124c27347bd924e))) (q (q (w 0x1fa621387f28927 0xd62409c2730fe5 0x24d240fce1d1312 0x1ca41ac48438cca) (w 0x1a44133485b9162 0x119423c8bf090ef 0x22963c388a290fb 0x2f7c11c899f0ed1)) (q (w 0x19ec62b88a4917f 0x22fc41848a59392 0x63446484f70b1a 0x144e488a5065a) (w 0xa14213880f0f0a 0x203c3c280050baa 0x17ea2c6c801084e 0x1e1440748a58cfa)))) (q (q (q (w 0x200400288a5117f 0x17942c6885f0b1a 0xd242c58aea8b1b 0x26fc2c88211009a) (w 0x17943024211898e 0x2ccc2b588628693 0x17241278deb1156 0x179406682b516fe)) (q (w 0x3e41a483dd0f0e 0x267c3b48ce50506 0x272433e880f17be 0x175413985b507ba) (w 0x20041a488310506 0xf5433e84be8ad7 0x109c08580670ed2 0x1e14616880f08fa))) (q (q (w 0x1440080f901b2 0xf562c687a10ad6 0x12861d384b50941 0x12d612880e304e1) (w 0xf543f880b116ed 0x7be23f81ee87ab 0x36ba2b5c67b1701 0x2714444458d850e)) (q (w 0x199414385b31b52 0x13641ea8c531086 0xcf619e88bc8b67 0x842302c8130fc5) (w 0x131c2f28a4b0746 0x1a5c13f42119716 0x2d8233dcb3f04f6 0xa8c5ff46978ac2)))))))) (q (q (q (q (q (q (q (w 0x204e12b8787967e 0x17943388bcf02fd 0x34c06d878690bf 0x98e1f482628f0f) (w 0x6c2444c3291ac9 0x131c1f948a5935e 0x23416d813c917b 0x2fcc4aa8a1885b7)) (q (w 0x231606f811905b6 0xb6c095807d17e5 0x2b5c00989b0918f 0xefc60489989193) (w 0x346db48cd8792 0x179414185f691a3 0x132a2fbc0050baa 0x30aa1fec5cb07fa))) (q (q (w 0xde52280eb006e 0x11bc460845f1191 0x230600b88c88997 0xcf2452c4c71149) (w 0xcf62fb80050bca 0x1642464c4250bed 0x131c19e8d9f1ad2 0x18143f183dd01f2)) (q (w 0x117409f45919192 0xc2445a845d819a 0x27fc0298b87068a 0x64465283a315d6) (w 0x131c19e8dfd1496 0x30bc1a48c4d0506 0x179446486050fc6 0x27a43f98591000a)))) (q (q (q (w 0x22121a4c0050506 0xe8e43182ed13e2 0xf522c8c01311a1 0xd247198005185e) (w 0xcf630b833c916b 0x1a2c5428baf1a41 0x11741fd48c9967e 0xb8c56d80530612)) (q (w 0xcb468a8b87137e 0x30bc15a889f0e62 0x17542f2895b0506 0xc42b78c4d000a) (w 0x14e19e84c70c2e 0x26fa152c6d90549 0x113c02942e38666 0xd242fb88b51242))) (q (q (w 0x1794701800480a7 0xcf602983ef0e92 0x248442f84250fdd 0x14e02985f7067a) (w 0x230219ec4250e91 0x18e414f83ed08ca 0x14c12285e50426 0x196426c8c530b9e)) (q (w 0x18cc21c88c08693 0x182432c85cf07da 0x15841a482b107db 0x2cac26c8c530ac6) (w 0x94c01789210ade 0xac601883d500a6 0x14c129802f0fd1 0x6c2158c2b10693))))) (q (q (q (q (w 0x179443a83331076 0xac431d83d59242 0xbc1a48b2b074e 0x11760298253098e) (w 0x10e422e866d16bd 0xbc1d38ab10c16 0x131c1f983491656 0xb8a22ec05304a6)) (q (w 0x14a42988b1f034e 0x14c1298b250676 0x18ec01783d485c7 0x94c17184c70562) (w 0xb1c0a042b180a6 0x32c12288fd04fa 0x25840ab896903a2 0xeac2b289bf02ea))) (q (q (w 0x2cac22e82b10652 0x173c12285e5098e 0xbc3bb8921084a 0x32e02982530692) (w 0x50623284791181 0x32e06586711715 0x5ca158c6651715 0xc444528379129a)) (q (w 0x8440e087b71202 0x14c12982b10b1a 0x15ac26385d10196 0x34ac3f042118ba2) (w 0xcf421284270fe6 0xac602980cb0422 0x1e3c59587b30b65 0xcf421284270fc6)))) (q (q (q (w 0x25a171c0cb0422 0x1b2448587110a12 0x7ec42282a30542 0x20143c98cdf04fa) (w 0x17a407c82e312de 0x109c12285e509b2 0x14c0658211067a 0xbb41d48bf485c7)) (q (w 0x218c6b780ed0186 0x1a4c14f81650702 0xa1c421856f052e 0x131c6fb85a30062) (w 0xac4595844f0ba2 0x1ddc3f987e10f22 0x109c029825305c6 0x32c108833d084a))) (q (q (w 0x91448286928187 0x131c2e880d9089e 0x1fcc02984250fc2 0x32c108833d084e) (w 0x1fcc3f080d91266 0x84419e8425084e 0x6c2076c0530196 0x36449281570f32)) (q (w 0x26fa158c0ed00a6 0x914171c3331b8e 0x84407680f900a6 0xccc48281b08667) (w 0x9f2199c053048a 0xcf40ab82451026 0x3b407c80c30196 0x84421282b10fce)))))) (q (q (q (q (q (w 0x14c19980d5019e 0x30c17181b08187 0x14c12280ed01f2 0x22b442a40538422) (w 0x188a065cbfd0187 0x1dc2076c2a319a2 0x91459f8b290392 0x2bfc6c184ca8363)) (q (w 0x1ca2108c4270cc6 0xfac46642b188d6 0x1f8461b87e285c7 0x5941d1433393f6) (w 0x3644c68693053e 0x174422785ff1ae6 0x237c2df85bb0b72 0x138420d433b850e))) (q (q (w 0x200c04b80f904fa 0x14122880500a6 0xccc19d87f307ba 0x2bcc2fd86710e92) (w 0x1450f8053050e 0x18ac5798bc4812f 0x34442dd8311099e 0x22040b488df1622)) (q (w 0x25e2e88097050a 0x12142c4771161 0x178c48b4333856a 0xd262b780308677) (w 0x209a1bcc2830009 0xe06479893f17d2 0x2be41a484cb0975 0x27821d1c67d084e)))) (q (q (q (w 0xe8c24a88270792 0xe8e33e842715f2 0x14c3ca87750f21 0xd243cd83a30f26) (w 0x1094139878e87ab 0xf561ea879f0f22 0x1e84332847d1661 0x1222ec76b07aa)) (q (w 0x1174141c2830176 0x9cc3cf83ef0746 0xfbc141445d925a 0xe8c49682730f3e) (w 0x11e60a187508507 0x2ec00284af136a 0x117414187930ed6 0x1e4c139879f089e))) (q (q (w 0xf543d086650746 0x2ee3c8892d07de 0x26da141c2b5059d 0x199448842cf8cca) (w 0x117605d83d58bc6 0x2bea24acd8b016d 0x1e6c02987951326 0xe8c3c983490f42)) (q (w 0x32d448843a388ba 0x11dc3cf845d8b9e 0x1e7c63180bb0ce2 0x2c9c63140bb8746) (w 0x142660d81348747 0xa7c15a88450009 0x100e20180048a63 0x2a04144c2b50511))))) (q (q (q (q (w 0x1dac3348b3513ca 0x2f54002456b8176 0x15ac3cd8c6f0b1b 0x1c546788625088a) (w 0x23aa2d9c78b0516 0x1b7c36386c10642 0x2b742d982cd0db6 0x1240fd85a307b6)) (q (w 0x2fbc42984190f1e 0x1e2c41e81ef083a 0x1e7c3c8852f0f2e 0x214c13d87a10746) (w 0x1e6a2d9c79101f2 0x129c3a888b31872 0x1e5c3c587810286 0xad4427847f0906))) (q (q (w 0xe8c3cf8855000a 0x44c2708cfa856b 0x28ec02482b5022e 0x1e7c3cb884f04fe) (w 0x120c05d879d0746 0xf7404042b588fe 0x169439c827c8103 0x3ec4b580270102)) (q (w 0x113c08b89a90eda 0x15f45b8879a8103 0x11442918a83104e 0x1b6c363868f06d2) (w 0x23ec16684e109ca 0x180c1b1827d03f6 0x1e3c5ab82b50b4a 0x16cc241847f0102)))) (q (q (q (w 0x2ec3ce83a30f3e 0x1e843c8878b0f2e 0x22cc54b879a81f7 0x9f466382450f2a) (w 0x77c53681fb0406 0x1e5c3c586250c42 0x1452270c7a105ae 0x10c04f41f583ea)) (q (w 0x23ac11180011302 0x6e4125858104fa 0x1e6c0fa82cd0aa6 0x1e8416b8795152e) (w 0x31ec2718a72813f 0x9f400e868907ca 0x1e2c0fa82cd0496 0xaac60b41f58a36))) (q (q (w 0x1e6c111c56b0dd6 0x1cf434c809f03ea 0x1b1435f86d30db6 0x12942538cd90d8e) (w 0xb5c3b584e108a2 0x120c23f82b508fa 0xe8c3cf87910b66 0x3ec3c587970f42)) (q (w 0xb5c3b58222813f 0x2134066876e83eb 0x177418984c7099a 0x111425381f51baa) (w 0x2ec3ce83a30f3e 0x8dc54041f588fa 0x144598bf30f36 0x7cc0fd827d048a))))))) (q (q (q (q (q (q (w 0x188414f81df14da 0x3ec04f81f50c4a 0x1e2c15a80810f1e 0xe8c3cf876b0f2e) (w 0x120c3d080bb0f3a 0x3e43c885b308fe 0x127c5a940818f22 0x3ee4f28a80813f)) (q (w 0xbd20fac49f1c3d 0x132a111c2f30512 0x19ac25f8873177a 0x1e3a144c2d70936) (w 0xa243c8800f0842 0x1e8404087930ade 0x34b2144c0bb0f3a 0xad625f84c1092e))) (q (q (w 0xf241df89b9104d 0x11fe2d88c5e8747 0x1e4215ac4210569 0xf4c15a878f001e) (w 0x125e296856c856b 0x19ac14482b50f35 0x1e743d080810f26 0x10841c040818176)) (q (w 0x19fc3c8800f0f1e 0x1db2144c0bb0f3a 0x137449442b59472 0x12bc656844911d2) (w 0x2b4a1c0ca87186e 0x1d4411f808f1b6a 0x16dc16383810286 0x1e444c982b5119e)))) (q (q (q (w 0x15bc31d87970f16 0x2ec3ce82890f26 0x13061e083870102 0x10740f784dd11d1) (w 0x44c277838489bb 0x2b4a1c2c44f0bfe 0x1d441d4823f0232 0x1374163814301de)) (q (w 0x2a1c56e85b70702 0xad446785ff186e 0xe1c2b787970f16 0x1e44260847d0782) (w 0x1e7414487930102 0x1aa447442b58176 0x17fc56e87970f16 0x233c5438c37090a))) (q (q (w 0x20405d879d022e 0xe0407c81ee8703 0x15bc1c387910703 0xad61448793056a) (w 0xf743cf884b0709 0xfbc3c88c631286 0x20414487930ade 0x2b74556889c870b)) (q (w 0x1e2c3c88993150e 0x18940ef863b0f2e 0x130604085ff0c42 0x1e4a26ecbfd0b6d) (w 0xef2260c2890982 0x2ab4101868f0e12 0x230c4ee84af095a 0x77c2b787970902))))) (q (q (q (q (w 0xa243c986210c4a 0x12b21dec0810bfe 0xef4260885d090e 0xef604082890f26) (w 0x50c3a8823f15a5 0x130614487930796 0x1c0c0a18a0f0ea1 0x130441385af01ce)) (q (w 0xad414487931312 0x11e215ac3850f1e 0x8b428e859907ae 0xad414f89c50c46) (w 0x121c54d89dd0a7a 0x111404085ff0ed6 0xad61448793077a 0x16bc09682b90105))) (q (q (w 0x137c120412d86b6 0x264c61b83810a9e 0x2042ff863b0f22 0x114415a86c70e7a) (w 0x1e5c3c583bd0892 0xa2614487930ade 0xa2415ac8cf0f21 0xa2605d879d070a)) (q (w 0x2b740f780491c1d 0x9044948c3715f6 0x1e5c3c8899301f2 0x17fc144879b0c76) (w 0xb8c25c42b98102 0xb8e4dc8421166e 0x14fc4de8aa70ce5 0xb2c23d435b81f2)))) (q (q (q (w 0x28743728cef0916 0xe062ff8ca113ba 0x1bdc19384611a09 0x15140ad81870d86) (w 0x17fc1ad83810a8e 0xcb418a43bd81f2 0xec1de8dd50bba 0x2ec3ce87970f16)) (q (w 0xfbc144879b0102 0xae43c984210c2e 0xe940b943158f22 0xb429c84670e06) (w 0x131c1a584cd11ea 0xe8c2ee831316ee 0xe8e210879d1baa 0x12448f86411a09))) (q (q (w 0xe041de815b0002 0x1e4418a83a306b6 0x185c2ff82b90f26 0x20405d87970f16) (w 0xad41f782890f36 0xa261f780bb0f3a 0xad63c781170f21 0x12074c0e90009)) (q (w 0x1743f3425184a2 0xa043a542b9904a 0x1743bd877302fe 0x1743b98ac4862b) (w 0xd21d1c2bd022e 0x9cc354877b0ee6 0x21ec31f835a874b 0xe943f589fb1946)))))) (q (q (q (q (q (w 0xe9613987e501f2 0xd430284850dc5 0x1f941d284ff0fd6 0xd607c82730ee6) (w 0x30c45628c5b0f1d 0x5fc1398773056e 0x18344ed43a5806a 0x2fdc29e81d10afa)) (q (w 0xefc24c8329041e 0x110c1798bf10432 0x52c163877b0cee 0x131c0e68e3307e6) (w 0xadc30b8a990ee6 0xd40bf83a504e6 0x9cc719831482ff 0x5fc1d187ea841f))) (q (q (w 0x9cc01a83a5041e 0x1f840bfc05d006b 0x6bc13281b2841f 0xade15f80048367) (w 0x120b1c1630009 0x9bc002426b84d6 0x9b6136800484df 0x12138c2710009)) (q (w 0x2164002426984d2 0xc562ef8004857f 0x12072c0e50009 0x38c00240df81be) (w 0x3ae075800481c7 0x12132c2650009 0x178400243a38bb6 0xa061408004874b)))) (q (q (q (w 0x1212fc25f0009 0x5a4002424f849e 0x5b60b6800482d3 0x5ca0b8c1710009) (w 0x22e4002417384a6 0x110e5018004877b 0x12230ca250009 0x21b400244678f92)) (q (w 0x12e6465800488f3 0x12160c2c10009 0x2f3c00244c1914e 0x13861298c0089bf) (w 0x1228ac25317c1 0x2b6400244418882 0x14e661780048a47 0x363a2a9c6a50009))) (q (q (w 0x215c002456b84a6 0x16fe39180048b67 0x122eac8e30009 0x33cc00245db97e6) (w 0x17865cf80048bbf 0x122f2c8830009 0x2c6c00245f79146 0x181612988988bf7)) (q (w 0x120a5c14b0009 0x2e3c002463392b6 0xbe129802e8c73 0x12157c2af0009) (w 0x2824002426184c2 0x19666a980048c7f 0x1230dc2530c35 0x94c2f843bb8776))))) (q (q (q (q (w 0x198e57080048be3 0x12336c8a10009 0x94c18543d987b2 0x19ce62180048617) (w 0x1234ccc150009 0x355400246a598ae 0x1b0654f80048d53 0x263a361c2530fbd)) (q (w 0x59c002425384a6 0xace159800482cf 0x1225ac4b50009 0x123c002419d833a) (w 0x1b164628004891f 0x12363c8c70009 0xdc00243fd87fa 0x1b4e47f8004806f))) (q (q (w 0x12141c2830009 0x244c1fc40058366 0xfac5a883048367 0x1fb402987e48db3) (w 0x8ac4e2811e8dc7 0x2dd208fc23f189a 0x126425e422b81ea 0x19dc5be4703877e)) (q (w 0x1c245a78c5c8e13 0x11c43818845053e 0x2f9a381c6770fc2 0x13f43fa47098552) (w 0x11f41d083a716d6 0xabc1df893d097a 0x1ddc29a853718ba 0x382431a85e10f22)))) (q (q (q (w 0x130430585b90552 0x10fc38487fb0cee 0xabe238870308f2 0x218a1d3cb3d0c29) (w 0x19fc11d82f30386 0x3d440344718eee 0x215447e8c851746 0x226c47544c18bfe)) (q (w 0x514030809b013a 0x1cd2030c1090216 0x212408c81af00de 0x15fc09f813b0432) (w 0xe1c42e854508fa 0x114c66a861f0c8e 0xfe41fd809907be 0x6c4c38029028a))) (q (q (w 0x1afc03080ef115a 0xb2c34686c90d4e 0x11c43fd84c1058e 0x6543df87f70946) (w 0xa8414f824501b2 0xabc3a488450546 0x6e3f0892502ae 0x186077849b1525)) (q (w 0xbcc11d82311896 0x6c21f866b05ae 0x914422829f0546 0x1f8415787490fee) (w 0x26e06685f68037 0xc540b4844309a9 0x240c1fd851d0612 0x16dc1c9886a813b))))))))) (q (q (q (q (q (q (q (q (w 0x2212238c5ff0c8a 0x11c416382ed03f2 0x14c404e844b08a6 0x177c140843f0136) (w 0x1ddc3fb84a30036 0x1f8415787490f7e 0x23243e081448037 0xd54356862303b6)) (q (w 0x2ff459086cb15c6 0x86428288390137 0x128c32c82ed0ff6 0x1e443df87770fee) (w 0x114c22585ff0036 0xccc16482cb058e 0x2763f082af0e92 0x114c22585ff0135))) (q (q (w 0x2b1a04dc2c90596 0x133c1888265132e 0x1fd418a84c7099a 0x212c66b8b4d0a3a) (w 0x141404d83870a8a 0x11142ff87bf0fee 0x14f42e081a88137 0x27743fa8283182e)) (q (w 0xbcc23e80a913ca 0x26c3fd867f174e 0x1ddc2518333013a 0x1d24222801b0f22) (w 0x26e16387e1055e 0x17a433f8dff1669 0x2d1a04ec01b0eee 0x187c382877107e2)))) (q (q (q (w 0x14142a28cd7169a 0x1b3c425809d0ff6 0xb2404d81d91b9a 0x1e443df87f70596) (w 0xabc3a485ff0036 0x112c22984710fc2 0x1d243df87f70946 0x32a204dc7e1055e)) (q (w 0xfec2d5872101ae 0xd3c18e8c8f091a 0x3d45d78524813b 0x11c459e80d70cf6) (w 0x1efc3fb84a3013a 0x240c0ef801b0f22 0x16dc1c9809b0c4a 0x1d242ff87e10c8a))) (q (q (w 0x37fc178409d855e 0xb1c299867f0353 0x1fdc2f487fb013a 0x240c0ef829f0036) (w 0x1d242ff809b0c4a 0x1fdc299409d855e 0x26c312890303be 0x7e615787490bfe)) (q (w 0x1e1c3d8803d04f9 0x84186403d848a 0x17fc312803d07f6 0x95418683fa8043) (w 0x1e1c0d0403d82ba 0x22b408543119116 0x8401e8310869f 0x1a3436486e703f2))))) (q (q (q (q (w 0x1efc3fb82cb0592 0x14142ff862503be 0x27428f801b0f22 0x1d243f0809b1206) (w 0x1e1c1d34021855e 0x77c2ff88fd0542 0x1fdc6ab403d8b6e 0x18f2188c1df03f3)) (q (w 0x151450280bd0f9e 0x11c6411874c874f 0x5ec1d383fb167a 0xc4438a828f18fa) (w 0x32142ba8545007a 0x147c01086450b6e 0x1894481809d0a0a 0x1efc3fb85ff0136))) (q (q (w 0x1e443f082af0e92 0x5b403040218036 0xc5455784c709aa 0x8421f83090cd6) (w 0x784138403d8a3a 0x3ec54985b10b8a 0x33424d84fb14ae 0x1fd42f3803d07f6)) (q (w 0xa44077817502fa 0x6ec150871518fa 0x1d243bb828b0372 0x6c3c887e1055e) (w 0xa7c010843f0cd6 0x5dc0ef81f9007b 0x22b204dc01b0f22 0x26c3c3888b02ba)))) (q (q (q (w 0x1f8415787490f7e 0x6c3c881770d92 0x26e01e81df0fee 0x5dc04d88551aad) (w 0xf400d87910fee 0x135c152409b83be 0x9fc2d583f701ea 0x77c04d88fd04f2)) (q (w 0xf601e87e10f7e 0x9e40be82010fe9 0xf43108cc50bfa 0x6c3c882af0e92) (w 0x1ae201ec021087e 0x8421f809b81de 0x308a04ec03d088a 0xd5450b87fb0a0a))) (q (q (w 0x1f3416b869105e6 0x1c541268d5703ae 0x1fd404e885504f6 0x1fdc0bd817d02ee) (w 0x6c3c887bf0eee 0xa7c010843f0cd6 0xf430f84530896 0x2763f082af0e92)) (q (w 0x111404e809b04fd 0xf6010843f007a 0x26c1d580fb0995 0xb5c09f865305b2) (w 0x10fc33587770936 0x26e19980ef0042 0x180c53983f10c49 0x5ec34885270e0a)))))) (q (q (q (q (q (w 0x1dc406d80d31652 0x27612288fd19fa 0x19ec29080c50ff5 0x188c0be87f50f9a) (w 0x27404d884f04fe 0x1efc3bb87f7007a 0x1e443f082af0e92 0xf6010843f0036)) (q (w 0x42c08486ab1a61 0x1f341f083f10d12 0x1b3c14980c08137 0x16b43828691175e) (w 0x1f3431185210136 0x18643ed835c8137 0x1fec282809b0bfa 0x7ec13a87f5142e))) (q (q (w 0x1ddc3fb817b02fa 0x26e10c82c70f7e 0x27c204ec50502c1 0x1a12060c9e50c22) (w 0x2740d186b300c6 0x188c06087fb0a0a 0x9f412185a5049a 0xbcc10c87cd0136)) (q (w 0x1efc3bb84a30666 0x1e443f082af0e92 0x8421f866b0036 0x1b3204dc03d058e) (w 0x15543fd84d70a42 0x5f40fd87f506ba 0x180c13e83f702f6 0x189c2d285fd0b46)))) (q (q (q (w 0x1efc3fb809b0c4a 0x1e443f082af0e92 0x8421f866b0036 0x16b204dc03d058e) (w 0x3014312870507e2 0x149c0bd817d0c06 0x36c0698b2904fa 0x1fdc04d82450ee2)) (q (w 0x1f8415787490f7e 0x2d1a04dc01b0f22 0x5340ae81530c3a 0xa8c3c386c91116) (w 0xaec327409d82fa 0x355c2be81d30a7a 0xabc3a487f70c3e 0x14142f38219051a))) (q (q (w 0xbcc3bb8a170ff6 0xb1c14f801b0f22 0x8421f866b007a 0x3441c68c8a818b) (w 0x77c4a985830afa 0x1f340628d570a0a 0x2ac43fd8369013a 0x1fd434b8493142e)) (q (w 0x1fdc0bd817d03f6 0xabc3a487bf0eee 0xa3400d87910fc2 0x26c14f82f30432) (w 0x10fc335803d058e 0x1a14534409d8042 0x68c0cf806303b6 0x1f3406087fb0a0a))))) (q (q (q (q (w 0x9f41218245049a 0xa341798219013a 0x1efc3bb809b053e 0x19ac00d87910fc2) (w 0xf41638021087e 0x68c15989788137 0x1e442b7850500c2 0x86404d82770036)) (q (w 0x19ac01e82c705e6 0x1fd2030c021087e 0x1fec04dca170152 0x1e443bb82f300c2) (w 0x8421f866b0036 0x186199803d058e 0x1842f485310351 0x10fc335803d058e))) (q (q (w 0x6e3f0801b0042 0xbd417b82d306e1 0x863fd823b0cfe 0x1b3421587250919) (w 0x303c1e282a11562 0x11f41c98c991986 0x17fc50e85b703fe 0x3cc43187ff03a6)) (q (w 0x215413c880101ea 0x128c16382d7146a 0x6c3df87770fee 0xa0412287fb0cfe) (w 0x1524607403d8042 0x1862ff8a1d0b6e 0x184400849b1aed 0x215413c80f51832)))) (q (q (q (w 0x9143df87770fee 0x1dc406788e1004a 0x1ffc1b881f3053e 0xbcc0108281057a) (w 0x1e4411d867f007a 0xf3c1cf40618ff6 0x27611d867f1696 0x147457788510fe9)) (q (w 0x20040ec8d190592 0xdc40f98061013a 0x1ffc0ab8025019e 0xa7c15e88e10ee2) (w 0x1efc3fb803d05e6 0x1fec11d867f0036 0x1e440108281048a 0xf642283788043))) (q (q (w 0x18623184751181 0x91413e866f1a49 0x27e41f68650813b 0x223c3048ded1be2) (w 0x2a633887771002 0xa1c3c88a8d06f1 0x14a42e089368183 0x31f404e40c593f2)) (q (w 0x24940ed80c10152 0x11dc3f0803d01b2 0x5f41bc87bf0fee 0x14c3fa82870f22) (w 0x1f043ac40a9857a 0x3c407a81470fa6 0x23f413e82c70592 0x9143df87770fee))))))) (q (q (q (q (q (q (w 0x140415e88671002 0x2a406280c18ff6 0xa1c3c8817d06f2 0x225433880530fea) (w 0x302054c2bd0bd2 0x17a444a867109c2 0xa1c3c8817d06f2 0x1f82060c0530fea)) (q (w 0x3041bc892508ee 0x34e1648146818b 0x223c3308df11561 0xdec06280d31002) (w 0xb1c07880f50182 0x1efc3fb88fd04fa 0x1e440be8379048a 0x19c402987f5050e))) (q (q (w 0x35457740a98152 0x19bc06982c904b6 0x3c40be824511fa 0xfbc49040c181ea) (w 0x5f449d8378818b 0xa1c3c880530fea 0xea4091839a81a7 0xb84361806108ea)) (q (w 0x15bc14389110626 0x34c07780c50062 0x3402062c3790152 0x7cc2b48235123a) (w 0x29b433281f514ae 0x1d6416380ef1002 0x251c47e827d0182 0x36414f88910fe6)))) (q (q (q (w 0x1fdc06287e1007a 0x1fd40be87bf0eee 0xa1c3c88b2900a6 0xde412280a90ffe) (w 0x35fa01ec0310ade 0x5f40f340c181aa 0x14c3fa80310a02 0x91412d82870f22)) (q (w 0x29ba062c0d306f2 0x2f1429d864503ca 0x133c2ff853f06fa 0x16ec2f6888f1622) (w 0x3140ab85d1007a 0x2a43ff80310ade 0x27201ec0530fea 0x5740ac88fd0592))) (q (q (w 0x1ddc10487fa813b 0x234c3f040a9807a 0x3162de80cd01b2 0x15bc23a83131891) (w 0x34e2de8c4f0c2e 0x1d641638c171665 0x1e4414f89470c8a 0x34c3f08097052e)) (q (w 0x31429f803d0eee 0x2a402987f50bfe 0x30d43f94097911e 0x1ffa04bc03d012e) (w 0x25e01e80971232 0xb143ac89470f21 0x17ac21387f30b12 0x31401e8777012e))))) (q (q (q (q (w 0x2a601e85f4812f 0x73a062c6e515dd 0x15f45c8828d14f2 0x277450e8d1919ae) (w 0x1fd2069c5ff19de 0x1f5a06dc6e304e6 0x2a8a0a3c06d17da 0xcb43394153877e)) (q (w 0x58633184c70682 0x148c33985c711a9 0x198c1a0834b009e 0x10342628c668353) (w 0x1f5c0b880eb0072 0xee46d140398cc6 0xb6c05541bb875e 0x7c28c41cf8d8e))) (q (q (w 0x91413e825b0306 0x19fc11d8b3883cf 0x21ec27287e483f3 0x3e45f78e33083a) (w 0x1072100c7e1090a 0x482104cbef0e9e 0x2fc43098121849e 0x155c4f28dff06d2)) (q (w 0x16542cf82f117fa 0x189428e829f03be 0x122425e84451206 0x19fc104847d0916) (w 0x1dcc3f381cd058e 0xf4c2f480f90f76 0x8d601a87ef0bfe 0xa3e0be815b198d)))) (q (q (q (w 0x65407c87e50a0e 0x1f8c3f08195046a 0xba45d342358402 0x38a20fcc67f03f2) (w 0x8ec0fc89ed08fa 0x3e410087e30cfe 0x7e63f080350fde 0x1cc2100c4ff06b5)) (q (w 0xec533812f0232 0x91471888eb019a 0x75c3478d570d7a 0x11141b6829f0afe) (w 0x2b8c23d89031a32 0xb24320848b0912 0x1f9c0e682090596 0x128c30b878f0f76))) (q (q (w 0x17fc10087e501f2 0x822149c7e10fd6 0xa9607c81cd0c82 0xa94157cc370701) (w 0x8043f287e70f76 0xa4c3f142b38bfe 0x1f9415985051c66 0x17fc3f0856f0402)) (q (w 0x8d40fc878e8403 0x80610087eb03f3 0x2b1211ac5a90d3d 0xc9411a42938552) (w 0x8d60be868b04f2 0xed2159c2730b69 0x17fc22783fb063a 0x254c51883b4858b)))))) (q (q (q (q (q (w 0x1d945168a5e85b7 0x7ac0b941c5838a 0xbd60b484d085d3 0x9ba17bc9c70695) (w 0xf419d426f8486 0x7fc10188fc8623 0x6fc36f82cc83ff 0x86c0ff85808407)) (q (w 0xdc4179431d8a0a 0x15743fd866905ae 0xd6e3fd823b0677 0x16743ac83af1849) (w 0x1274558436d939e 0x16744be8bbd06e3 0x8ec1ad82d70ca6 0x16721adc7fb0cd2))) (q (q (w 0xf2c1b843818cd2 0x19a416b8653177a 0x1e443bb809a86e3 0x26c1b883808137) (w 0x1fec1ad809b0676 0x26c18887fc8137 0x274c40b409b8ff6 0xcee2d286228623)) (q (w 0x1cc015825311a9 0x2e74009402b8626 0x14541828af500de 0x22c439485c707d2) (w 0xc4c2ee8b09080e 0xc141e08bb684a7 0x2c241f585910a2a 0xf0418d435b8626)))) (q (q (q (w 0x50c46c431b8026 0x1d0c1a083d70032 0x235406680e10606 0x11ac2228b0906b6) (w 0x94c23a84630636 0xac17b40198626 0xc4c12984630032 0xc6c319835e8033)) (q (w 0x235413185c70b22 0x177458480e9110e 0x6618980190cc6 0x32545ab8d1f0ed1) (w 0x288a015c1430eb2 0xac259425381d2 0x98e07483d88057 0xbde1898143192a))) (q (q (w 0x50c3ac8ce70eb9 0xac144844505ee 0xebc1eb83cb0782 0x1d6424287688637) (w 0x12c45ab8993128e 0x11141f48c47019a 0xf041eb802b0636 0x133218dc3af0796)) (q (w 0x271c51e88e705d2 0xf2c18985dd0636 0xc1420142e98782 0xf2c4e38013002e) (w 0x111417482630782 0xebc1898b090056 0xae1e083cb07ae 0x311c019817301d1))))) (q (q (q (q (w 0x5ca131c4b3088a 0x111462382f70066 0x13cc2de82631206 0x14742948587055a) (w 0x2c2c5ec80c70162 0xfbc01584c716ee 0xf5c1d783130bba 0x6419b83c10796)) (q (w 0xba667b8c468057 0xbde0ab8903088a 0x38cc3ff431b96ee 0x147429486d90636) (w 0x2c2c5ec8e2d0162 0x2c241f785bf16ee 0x6419b83130bba 0xbdc0b4431b8056))) (q (q (w 0x1eaa17bc51d0056 0x50c066875d0dda 0x30dc22284b11956 0x23e219bcd1f090a) (w 0xcdc3ac814317b6 0x133451e85c1048e 0xf5c1d785dd05ee 0xc6c18983c10796)) (q (w 0xac0b48157167e 0x2aec2c38d3e85ef 0x1d7219bc6690ca6 0x12c40a1875f0dc2) (w 0xebc16b833708fa 0x15bc2ee809b1602 0x361c066846c866f 0xf5c58483368683)))) (q (q (q (w 0x5a459f831b0626 0xfbc17b80b10056 0xc6e1a0825c85ef 0x1da219bc2d70c9d) (w 0xd0648184b30286 0xdb6253824106d9 0x12c21b8c47d11f1 0xcdc1a0837106da)) (q (w 0x161c2c781af02ea 0x170451e851d0b26 0xbdc58888e709a2 0xf041e583d7075e) (w 0x64189802b067e 0x1740a1875885ef 0x18dc266433793e6 0x17742948bd105ea))) (q (q (w 0x2d5c41b436d8626 0xdb43ff8d5f090a 0xebc25984b1088a 0xcdc01583c10796) (w 0x1642015c3d705ee 0x288a17bc3eb07d2 0xa840f34337819a 0x1dc4445894f03b6)) (q (w 0x201419b80f91c62 0x1dec4068195197e 0xf0417b802b0fe6 0x16cc00c84210796) (w 0xdb600c833f1612 0x1e4c0338337129d 0x1fcc1eb875b197e 0xf2c1e082f70056)))))))) (q (q (q (q (q (w 0x2d62015c0190842 0xdb4015437188c6 0xd1402d87ca8057 0x311c073874300de) (w 0x8ec015846306e2 0x642108313066e 0xa042ea405b84a6 0x3502129c31301d2)) (q (w 0x3841af433780de 0xac19b8b0901ce 0x8ec1c0436d8626 0x240c40783718ab6) (w 0x14741b68c47088a 0xc4c6dd84d1197e 0x16c3bd880d0056 0xdc21b6c0190842))) (q (q (w 0x38bc0e843718056 0x172429e855f143a 0x147426685990b82 0x38462384451206) (w 0x203c18d829f0476 0x2c043bd880d0bba 0x55c00c842104a6 0xc4c015833706be)) (q (w 0xdc41b6816b1612 0x8ec33488648637 0x764653887a866f 0x7cc50e82c901f2) (w 0x16642b6880f0a7a 0x1e34295823b066e 0x94c18d8cbf06d2 0x1f0c01585dd00b6)))) (q (q (q (w 0x1dec40687f3100a 0x5a202dc0190842 0x239c57a8e2b06b6 0x177402d85c707d2) (w 0x16442ac89a280b7 0x171c1f583e915ea 0x1e4c3f985dd0b7a 0x94e00c842100b6)) (q (w 0xb41a283291345 0xac189852d02e6 0x10843f9805b0f26 0x2f644d1431b8032) (w 0x1e4c18985dd0636 0x6421087f300b6 0xc4c23a830a8637 0x125a185c05b0056))) (q (q (w 0x39c0b981c1046e 0x16c0158463188e 0x10841858cbf04a6 0x203a0e0c31b0032) (w 0x10e421d8903112e 0x5cc0198c47088a 0x7045ec80c70a3a 0x177418d830b197e)) (q (w 0x16c3bd880d0626 0x70612980190842 0x94e330858512e9 0x1fcc0e08b771345) (w 0x64210805b0f26 0x265404a81d08383 0x2562ad849f075a 0x17043078af5197d))))) (q (q (q (q (w 0xca442388028617 0xac5848095063e 0x1fcc07c805b0f26 0x9fa04ac0190842) (w 0x90429e847d12a2 0x200c6e0817d198e 0x173218dc0f90f26 0x18cc17b830304a2)) (q (w 0x131c3c689851616 0x2c2404a830b0636 0x6421087f30bba 0x134204ac1c100b6) (w 0x68218dc52d02da 0x3e40be8847193a 0x179c0ab88031b82 0x1fcc01580951622))) (q (q (w 0x64210805b0f26 0x25618981c10636 0x147448184450b19 0x17742dd85bd099a) (w 0x25440781c10626 0x64210877b101a 0x200c6e0828e8653 0x364a19bc0f90f26)) (q (w 0x38c0e88743031e 0x11141308c470c26 0x147465f82f71206 0x1e345ec85590c66) (w 0xca419b84c716ee 0x70418d8095101e 0x1fcc3bd880d00b6 0x108418985dd1612)))) (q (w 0x1394474405b8032 0x24a4547887b1096 0xb2c22884490482 0x121459f8ceb1206) (w 0x9581f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6494015113552253222964),(3,2109578592655568337670221215186950),(6,119860593524869),(7,123703179010133),(9,119860593524871),(11,119860593524883),(12,16175005909),(13,123709286195286),(14,2147663877),(16,1013376444128739368),(21,132505447047289),(23,139103723774005),(24,2039920),(26,1139527262481096791),(27,73752592536779441709293620),(28,343045836873677523362859643230850393243700),(30,16711622742),(32,9298240003512342618217),(41,2040039),(43,11208417426),(44,9371954905175142023303),(45,132505446326368),(46,139102516093015),(48,131956228137166),(52,1148550411634196648),(53,1966192),(64,11275321384),(67,1216014784571498502),(74,4686036006255547129943),(75,136905774252085),(77,17113677910),(78,38387305779774817938227237),(79,1148540514217558056),(84,1139547611433017430),(85,103915527094324),(88,139649050722388),(89,8855473075661977608277),(93,16711483432),(96,29140413915141),(97,1787965340110987268),(98,21103725760616361769645689262204665860),(99,132506655039661),(100,504463086280081412),(101,65965515419316605992471599460181704708),(105,314474553079809162984198832194),(109,1139537163789992038),(110,468430992672440327),(111,10000425012),(113,117107988783156),(114,10000310324),(116,14295408692),(117,117107988668468),(118,563017027187785773),(121,139104395993174),(125,1148550408748613794),(126,47832111587335),(136,4649056921673768730646),(137,563017029469773901),(139,66527433515093),(143,797218507771224201),(144,9224358429639392583732),(146,4612190474917672034345),(150,986405426315788420),(154,4649056922774018555943),(155,140752589668565),(160,139104328851662),(163,5030572436185560181224341767266424),(164,2150150837689940076354300782198788),(165,139103388934196),(166,26643054691),(168,15503483006),(169,131956496613585),(170,140202833838288),(173,69826438160422),(175,1315075283132653572),(176,594281042293018097711939076148),(177,95119098552372),(179,1135008269489610804),(180,11342749748),(182,11611185204),(184,11074052148),(185,774711505958502453),(188,10323037394719604420295150453715546521963369480196),(191,139096744730711),(195,10847144907794660253702),(200,95668787273862),(201,126455515504774),(206,1135024215361028148),(212,72543519129698676002537524),(213,572014334193319983),(216,37782842842948655171092521),(217,382843355278901268),(221,614071457461099532494769496145),(223,1806001728584532012),(225,1153054010858930349),(226,9150364261369926058000),(227,1153025970023342133),(228,262463237744585288282276175893),(230,127002116546622),(231,77077212084469148891095092),(232,102266259734690),(234,38387859393796452441759781),(236,69827377405997),(243,2150190451166549790739349415034889),(246,572025878730129461),(247,53332421566486),(250,1148531717184864401),(251,57181517258799),(252,1085484066952650836),(254,3355828239),(255,7449518127),(256,954832948380508244),(257,4649056922773817245740),(258,69825900986415),(260,1040401339219894294),(263,1139527262481096788),(264,140204444614881),(265,633902378470275654318923940002),(273,1153057856800817320),(277,2751627271),(279,1085481871150817416),(282,807168341485794551230007418912),(288,6308945958),(291,68723436593188),(295,12550823988),(296,12013690932),(297,77078245480487480054210750),(303,101716839407668),(304,619044376919515667490627952692),(305,527425931687538421948402499616),(306,101715899752500),(307,1010196855158174857030407831584),(308,846777896022474804),(309,9002857885867223318580),(310,9002857885867223187508),(311,9002839860471583375411),(312,9002857882567748780084),(313,16979255381),(320,12416524340),(321,16778747956),(322,139102718173317),(324,14295564328),(327,4685941425714160279574),(328,4612172457768168833068),(329,139104395477044),(331,563003285440004149),(332,38387305950939093246844969),(333,563017031214342189),(334,1139534415615606870),(338,127002116743255),(340,16980090932),(342,1135039612752035964),(343,2576175538829796654158256926261314),(344,1099002018633785491),(345,8322211925),(346,954855488100302888),(347,12684992564),(348,558512881428783188),(349,77078282337941328869294242),(351,103363959160884),(352,77078356160951918754283572),(353,4464607518428148318249),(354,314474553042857115393682931732),(359,9408960977265528946833),(360,140200551743650),(364,140202632241302),(365,37783064348007571168526356),(366,7674728292422779461664),(369,1013431976714739874),(372,990909030103162916),(378,129755526799412),(379,117112150016204),(380,117111948624008),(381,262474421489161483201370275844),(383,26106183779),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(389,77078282364968427346051168),(390,178125984538628),(391,990895832743157893),(392,74961886890404046183120937),(394,2007092),(396,123709353992340),(397,132504305901620),(398,4464621016579626623017),(401,6912925703),(402,1468220762757849094),(403,1468229558850871302),(407,9076838540037728886919),(408,1035946674705465478),(409,1548340),(410,123709958037712),(412,1134999473396588649),(413,68726724984883),(414,138555176984700),(416,76772102770831514504233040),(420,2040049),(423,1787965337292046340),(425,1148541614937571536),(426,15053020595190753755202),(428,80273342496881),(429,72845824371580277938487349),(430,9445881521099197178046),(432,508963935249285137),(433,67625804152854),(434,3763487110841554223108),(435,302088200514816231442559287346),(444,16711622708),(450,132502426132520),(452,1085486270741250193),(456,1085484621473587345),(460,572019281995571222),(461,9298280541412520460436),(463,1148541615004549206),(465,16980549684),(466,16443416628),(473,436900846203306001),(477,1080994216388567092),(478,8117526762518268248116),(488,972885282859843719),(490,17114800344),(492,8117553797861739757620),(499,14351972260597132320786),(505,16980394189),(510,73753219712566050313175092),(511,9298258023415256064196),(514,549493036447866899),(516,990910679573102740),(517,9408924972110761820336),(520,9261364524272049627284),(521,76167012667216046649434153),(522,1139543212715278505),(527,1004350551162929174),(534,69825095983126),(536,441403896880578610),(537,490942942622818324),(539,139105000063189),(543,1144038014638342265),(544,140754468642868),(545,1022420481855488052),(555,1747420847360221188),(556,1787976885251268612),(557,123709286539385),(558,9445872513348978540757),(560,9445872480909492625460),(563,73751411710888521687638037),(568,2535581007852403211568362258038825),(569,4575269945378930466838),(572,140204712886324),(575,1130524467044843668),(583,132506654711860),(584,311992929939422362203222278210),(585,9445881510652964200638),(586,7674638251220517658766),(592,9482770499598668243162),(602,9002970478055991173172),(603,1153045214564884685),(604,1153060609606819892),(610,138554573168781),(613,131956496638158),(616,15839297700),(621,837764099563708551),(622,2576175536713586101950408737439788),(623,140754200477748),(627,9445881510652762874046),(631,563011532180086869),(632,32040297760950510600945670),(635,130857387475110),(644,2555893127109860522943629316472871),(645,4575269945379467411500),(651,131948576833616),(652,32038674249289998237212676),(653,57181517570055),(658,8275532637153536919841301003255852),(659,262463237744544753136515039236),(663,6308945939),(665,4685950410921437724716),(668,17114800180),(669,1135039063399170220),(677,1035951623581409382),(678,572025878662996015),(679,110621398517234025747955790),(680,76776087263045087360901161),(681,1148557008099885108),(684,1108018014988288207),(693,1008859098793811989),(699,468430992672546863),(717,490925348289355796),(727,120410818969748),(729,92919605297204),(731,69827377741886),(749,1148513574035144756),(754,1112492474402766900),(759,1040450275138216071),(760,851272699623800885),(764,140754200232120),(765,139102516609076),(768,9408771817283609903246),(770,9335070422576233742389),(781,5111771407403280209428414930919477),(788,544994385696464934),(792,1139544861982810300),(793,15167692852),(796,140754200231988),(799,117110337478708),(803,2576145826152643252826559937527852),(804,572017632325853246),(806,999896434928132238),(809,1153061708313116862),(810,131401304367238),(813,1099002567651278984),(816,1153061708849963198),(817,972894630654926900),(822,959370087072161844),(823,69822545518633),(825,72543888064554858070458420),(828,172883715272962922361397818805930045095980),(829,3910988990995329368068),(833,936828446482432135),(834,1751936540138848260),(835,1769950938648330244),(836,1787965337157812228),(837,2751725575),(838,1751958533056086060),(839,1769972931565568044),(840,1842008532686258180),(841,9003029011654390005852),(842,19948751844240868136501252),(843,9445881510652964102334),(844,1017926228882333748),(845,3285261),(846,3318031),(849,563017030140862524),(850,131951395651636),(852,6936804515419081547828),(855,3318049),(856,3350817),(858,3252517),(861,3186983),(863,3252519),(864,1139534963693428788),(865,9187469457736521285685),(866,9408839365779455615028),(868,1783483730447679532),(870,1819512527466643500),(871,1842030525603495980),(873,1098979476094951476),(874,3285297),(880,2555893127110266504453782480896053),(881,116556286443604),(882,8523726907),(884,3219781),(885,1148553161084747938),(886,572025875709927444),(889,3252551),(890,3285319),(891,3318087),(893,68725651234869),(894,14647120165776485146642),(895,14610298737421724516418),(896,14757823148216879308818),(898,27381252195),(899,32040076255883895471611920),(901,563003285440143392),(902,468400752277356551),(903,3911115110478942609412),(905,495453140528414767),(906,4094124054),(907,1085481873298497681),(909,14942295096402295554124),(911,13758505095),(915,1121517267790217412),(917,954843394345042004),(918,1134987379439861884),(919,1143994578694602878),(920,131951194325124),(921,1148550411634614491),(922,80273342496854),(923,277331515939624790701357154348),(925,4686035995257410584622),(928,1035908187637710950),(929,1008886589873487968),(930,1148550408882847889),(932,16913170556),(937,77380624486819678486208674),(938,1117012568181407864),(944,4169432579004164341805),(945,139103656943718),(950,53332153114644),(952,4026966036),(957,139103254290528),(958,563017031214661709),(959,1842023930479697924),(962,53332153114677),(963,309517049491786097645614063637),(964,77379554472072916730740820),(977,563003285439946772),(978,1148550411634155682),(979,131955690741894),(980,9298271534213802664132),(982,1787965339506835479),(983,262470492037476332792856092678),(986,19949489871648497523294214),(988,140202430939286),(990,138555176222816),(992,508963935249268753),(994,112711754195080),(998,46731995824133),(1003,1116972980930379896),(1006,1139537157682937943),(1020,36876001003375281740070918),(1027,262474118076930293647676858374),(1039,8117526762516657520753),(1041,468412297619251205),(1045,1148550411634475184),(1054,51682885672982),(1055,563009333223923780),(1056,77380661380308377741394082),(1058,5704745013),(1060,113260906021007),(1061,69827377619015),(1062,5838733332),(1065,51682885394454),(1066,4161183766),(1069,9003002018649833783409),(1070,69827377635407),(1072,141303955292256),(1073,12819202210),(1074,140753663271088),(1076,141303955308668),(1079,16980517077),(1080,139100570279988),(1083,20771479608897131142536888386639151108),(1084,1139544862318411972),(1085,572017632124526614),(1086,1139532215988371540),(1087,1842008535035191302),(1092,140203236384913),(1093,3557064724),(1094,140754602655928),(1095,136905774579798),(1097,936828446616649777),(1099,1148555360108077278),(1102,262470492037476332793191841836),(1108,53329065590801),(1109,102266460979345),(1110,218257487486980),(1111,1139529467276443796),(1112,120960776315013),(1115,572010484829126688),(1117,4685950429614880497685),(1118,16980435149),(1119,9371954865036054929461),(1120,131956026753228),(1121,69825498669118),(1130,118761551708308),(1131,50583374045237),(1133,69827377725500),(1134,1769950940997263366),(1135,136905708208312),(1136,4026966052),(1139,15168348324),(1140,2271904730338006202848682145497134),(1141,10847144909993683369990),(1143,103366442483775),(1144,123314603042287727034376258),(1145,1153045214363582677),(1146,9298258023415256023236),(1147,572010484829143110),(1150,4161183782),(1153,69827377856604),(1155,1153054011731607725),(1159,77380144857956366622785709),(1160,140754200477912),(1167,4685932413567103205380),(1169,9445881440825787473990),(1170,5704687652),(1171,138555177050236),(1172,69825498636358),(1173,140749837828258),(1175,508960090515308561),(1180,1067465824246333580),(1181,3557081110),(1184,9408970012505484394658),(1186,50583239565348),(1187,53329065574417),(1188,5839142982),(1189,5839167558),(1190,972891881876004997),(1191,5838635016),(1193,563009333223923732),(1195,68725651431484),(1196,563003285440069692),(1198,140202498285778),(1199,1099002567651074212),(1200,46732801359908),(1201,8707709976289488437393),(1202,9335043388884110295188),(1203,1139548159443697837),(1204,139103388934308),(1206,468396903785209861),(1207,563003285574426677),(1209,563003286044188704),(1211,1148553160883396798),(1213,12818104342),(1215,5570347030),(1216,5838544903),(1217,124259109470341),(1218,140203907670151),(1219,3557031941),(1220,120960574783635),(1221,936845491127328910),(1222,563000534983155732),(1224,999903580410609672),(1226,1148553160883421371),(1229,572024227046481959),(1230,563003285440167968),(1231,62128917282833),(1232,508963939410526255),(1234,140754200477921),(1236,563003285574426692),(1238,1153025970024071330),(1241,61961359424410016878747654),(1244,15101288661),(1245,118761216049287),(1246,572024230469492830),(1248,572013784035156009),(1250,12685000866),(1253,314470321470415540720478142508),(1254,572025877991931983),(1256,495453140528185385),(1259,1153045214162231501),(1262,69827377872990),(1265,122060489080974),(1266,132503634845858),(1267,1153024871049216145),(1269,172884213875458018691234231915361341915180),(1271,982956430162043181591093911573),(1272,1126004373065261234),(1273,1134986279256858657),(1275,73752813663472761250160660),(1277,8855473099851636269140),(1278,38387195225429858958237718),(1282,468400752277233669),(1285,32039928803546090068017158),(1287,16174424199),(1288,544992182982221832),(1289,990895283188695173),(1290,1071978770998018193),(1294,69827377872958),(1295,16711950505),(1301,62129588469808),(1303,34088216174613),(1305,563017030879158349),(1306,507923),(1307,53332421550148),(1309,47833453936662),(1310,124809201172684),(1311,936862533758886028),(1313,1148550411634450594),(1316,508967238012477517),(1318,15089828501748629897236),(1319,15101239429),(1320,114361021636741),(1321,1148557009710989502),(1322,121501739794452),(1323,140754602655920),(1324,572019282063188035),(1325,932341889620869256),(1326,981896880765149317),(1328,508960089911697440),(1329,62129588469840),(1330,4685981960860727042128),(1334,4649056922774018572332),(1336,8389484636),(1339,9150521906049252991096),(1341,68725986992195),(1342,1148557008704086178),(1343,9445876983410548113534),(1344,140203907317936),(1346,46731995906053),(1347,572025878663061551),(1348,20605184100368234123130393486312914948),(1349,127007887630356),(1351,8523702366),(1352,8523595835),(1354,141295700902000),(1357,572024229395554336),(1358,108312969494662),(1362,572024229395554366),(1364,69826370846779),(1365,68725181653069),(1367,140203907670182),(1369,9408947493957323702462),(1371,752158315127275528),(1372,77077544251975361669415054),(1373,9408947495606255190178),(1374,1153054008510218385),(1375,1116968032187777040),(1376,1117025213370474616),(1377,936845489248256133),(1378,139104395690146),(1380,77380661402830224773333190),(1381,122408425186410819356295234),(1382,119688342092277903713206338),(1383,990904630581035153),(1384,7423673909982550660257605573017646),(1390,563017030140936269),(1393,309519165997544756919495245870),(1394,1013431976714739857),(1396,633902378359595188227398795426),(1398,56628204453895),(1399,2150190453584585924434242635448324),(1402,134156593676493),(1404,140752589619407),(1405,572025879736934494),(1406,126458804101254),(1408,132504305901737),(1410,9445872513896586608802),(1412,1745059),(1413,140203907670214),(1414,1787996129121157170),(1416,16577495204),(1420,53332152754193),(1425,123709823819924),(1427,17114833109),(1428,562979093835259945),(1430,50583239802933),(1431,572019281391935567),(1433,7010609527006506008721),(1434,140753663099042),(1435,123709823819986),(1438,52232909922324),(1439,67),(1440,139104395952316),(1441,1121520017173348568),(1442,140754468741333),(1444,8187830325),(1445,9445881516150320775343),(1446,544996034964144169),(1450,140203236540623),(1451,17114554581),(1453,123153825849411),(1459,57181517406249),(1461,572019281996005417),(1462,1153061708313141438),(1463,56630687875113),(1464,17114734799),(1465,1148557009375518882),(1467,15503892644),(1468,15839436964),(1474,121510061416480),(1476,139104396001444),(1481,140754603155672),(1482,15839543509),(1483,14765695123),(1484,62128917299217),(1488,15101239444),(1489,572025879736934462),(1490,47831507533831),(1493,9372080965826292457557),(1495,1842018981268070406),(1497,1153054009650970799),(1498,118761551200403),(1500,123709823844559),(1505,68726724976693),(1506,1135039063399170237),(1508,123709555384453),(1509,936861434247258248),(1510,1085480221950484616),(1516,134156258173124),(1522,936845489248239751),(1525,17593662578695),(1527,51682885287958),(1537,16980517084),(1541,6308945982),(1545,563017029805056045),(1547,135802438254779),(1548,252559716987521837668862312452),(1549,563000534513369133),(1550,131957436235919),(1551,47834259144711),(1555,3136315798696392441860),(1556,558512880086581315),(1558,6308946005),(1561,1153061705090981983),(1562,16711950520),(1563,572025879535558743),(1564,140203907317905),(1565,69825498636373),(1566,563003285574426644),(1567,4169459613796068098093),(1568,1153061707440390306),(1571,120960574963860),(1572,1135042911891194052),(1574,1966243),(1576,140204444663992),(1580,37782842869967503350857750),(1585,139102449369128),(1590,1148544363783618662),(1592,9150242661430939549736),(1593,9335043388883439091857),(1594,1148557008704381135),(1597,5839044627),(1600,3837197513300155637798),(1605,2535563669437339004807910449528836),(1606,5838782483),(1607,563017029335531597),(1608,46732801286149),(1609,1148555359436914863),(1613,53332421533776),(1614,114362363207689),(1615,2515298598550982996049172416266306),(1619,2576128491667288936085707345477676),(1621,1022438075987951764),(1624,117108995047510),(1625,139104865648760),(1627,1085498366040055973),(1629,572010485164728352),(1630,136905774579814),(1632,279808000370424893023302664236),(1634,68726725247027),(1635,495453140527923222),(1636,495453140527947798),(1637,69825901010991),(1638,1315097823993462788),(1639,7181320245),(1641,262472305979671137239970709570),(1642,2576175536713549185944262510354485),(1645,1022421581635739802),(1646,1765480327390117934),(1647,5838979125),(1648,56628405936150),(1650,563003285440184340),(1651,56630687735849),(1652,32039928803546090067722260),(1653,572025878663061566),(1658,46732801130504),(1660,1108016365720846471),(1661,32040297760945562395926534),(1662,56629010014249),(1663,105010273099817),(1666,5839044670),(1668,342311506039324676),(1670,68723436593172),(1676,69827377856572),(1678,9445881521099398504638),(1679,572010485164728400),(1681,2150190453584585937947240675246101),(1691,1153060609002799300),(1693,477429394961874964),(1696,936862535100989575),(1697,18777536198221792417160497933645725740),(1698,1139533859148005463),(1699,12027628455864977121286),(1700,140203907670055),(1701,1117016417612955768),(1702,1040445876286398599),(1703,16912310364),(1704,57430913236219648715071526),(1707,3910984495093021786156),(1710,262474119257666047147430453287),(1717,17114833121),(1718,47834259169287),(1724,311992929644143834490854539286),(1728,1153061708514443439),(1730,7231862348606625349765),(1731,563000534983155748),(1732,12684009508),(1736,9150657026134043983974),(1737,9076883578784056729766),(1740,14905541226988338266156),(1741,9150598491986426708088),(1742,8892159402078049992839),(1744,1148554259388268664),(1746,77078171670992086292332664),(1747,269902968640626434002379194434),(1752,1148555360443424943),(1753,1157562008867946598),(1754,122058542571662),(1757,16174915748),(1759,972891332119953543),(1762,9298258023414249390276),(1764,855785096082735266),(1765,122058542899342),(1767,9999712309),(1769,50583239565331),(1771,3557064723),(1773,4575269945379467411493),(1774,9371981909726180876393),(1775,130857387548838),(1776,12818505781),(1778,1153060607929049304),(1783,140204713083100),(1788,15089828503949330661380),(1791,136351858360373),(1792,136351857418281),(1798,2072739),(1799,33551602663466231138934790),(1801,51682885386247),(1802,572010484829118496),(1803,8117526740523002028054),(1805,4095636590559383044100),(1809,15503892517),(1810,508963937866588197),(1811,9335169515514951745656),(1813,124259109511301),(1816,459414994304696340),(1817,127002116628567),(1820,1153061709319946447),(1824,110621398472192531379150926),(1825,207993875794613580256837255172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596469 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15bc04a84130f3d 0x70624285290a3a 0x5f44e581d71901 0x70402d4329967e) (w 0x33444580e88383 0x55c1c382f7188e 0x2cfc2b78cb111d2 0x140c19443378fee)) (q (w 0x27742db82cb066e 0x190411a43299522 0x8d63458325169a 0x98c2de855905ed) (w 0x16c3fa8cb1098e 0x8d2131c52d0a56 0x129c37982630a06 0xca42528487159a))) (q (q (w 0x111422884491a32 0x1fdc3ff87911206 0x147402d8b3f0382 0x19e20e0c5290a56) (w 0x2cfc12281d91786 0x240c22484510bfe 0x98e07483bc846b 0x2b3425389870195)) (q (w 0xcda065cb3f090e 0x32c26e89dd0a9a 0xa7c13181d9046a 0x111422884491a32) (w 0x2cfc3fb87ff1206 0x14a4295851d00b6 0x15bc04a40cb8382 0x25602d80cb0a3a)))) (q (q (q (w 0x24a443d84e51031 0x25407c8e330482 0x16c29480cb090a 0x24a44fe891e812b) (w 0x32e24280f90482 0x32a0e0c4150ffd 0x6540e0823581aa 0x1fd46658aee8383)) (q (w 0x91459f80d50196 0x91c53885ad017e 0x11140e085ff03b2 0x91444580cd188e) (w 0x16c015819505ea 0x133426185c717b2 0x25426881570bba 0x327427540bf8626))) (q (q (w 0x140c065c17d0342 0xa3a0e0c7910fea 0x383a131c0f90a06 0x24a40f7887b02f6) (w 0x20642ff8bef15ba 0x3e424282631022 0x2fc0e0805d0512 0x2f6426884c302ae)) (q (w 0xc4c2ee8095099a 0x1d1204ac05b0056 0x316418d82d10666 0x204440c881b0eba) (w 0xc4c5848b190196 0x25459f805b0056 0x2fe14480f900ba 0xb44334823f0445))))) (q (q (q (q (w 0x20443ae8c590636 0x37741448b190a06 0x2c2407c80bf0672 0x16c00c84250626) (w 0x2fe02e8095167e 0x138c2788a331031 0x3e44a4827d03de 0x14442d385a10b52)) (q (w 0x130c60f84cd0a3a 0x177405f85a90b4e 0x2fe02e805b0626 0x33144a484a705b9) (w 0x3e4120827d0b56 0x2ba42c286568197 0x27e3d0809f05a2 0x5f440d8c6d0dd5))) (q (q (w 0x27e28e80cb013e 0x1e7c40c8ce10339 0x170429680f9013e 0x2c446dd88e709a2) (w 0xc4c58480bf02ae 0x17404a805b0056 0x2abc0ba80ca813f 0x2f6415680b10a3a)) (q (w 0x17741f7809f16ee 0x25402d802b0626 0x16ec559409f80ba 0x32e04d8800817f) (w 0x27c0cec56f012a 0x70624f80be813f 0x2c2416842238ab6 0x88c189809f1602)))) (q (q (q (w 0x88c1298a3c8447 0x17042dd8dbb09a2 0xc4c04f8b0105a2 0x142412b42239612) (w 0x94e0b4824502ae 0x95c14f89f101f5 0x9140ab85c90b82 0x2c24168822302d2)) (q (w 0x88e04f83131602 0xb7425483910681 0x168c1b18419063e 0x3e402d802b0c42) (w 0xfbc05884d10a3a 0x17404a88370626 0x79a015c09f033a 0x42c3b88bc30546))) (q (q (w 0x111465580cd01d2 0x134407c851d0056 0x2c441b88291036 0xc4c1f784c70446) (w 0x17404f8195012a 0xfa41ad402b833a 0x61446e8cdc80b7 0x11146a782531032)) (q (w 0xa340ba8aaf188e 0x337c49d825703f6 0x17459f888b019a 0xfbc04a80b102ae) (w 0x239c0b4805b048a 0xac57a809f1c56 0xae0ce80f90bba 0xc6c5848d810bb5)))))) (q (q (q (q (q (w 0x218a04ac6690626 0x27e189831b1612 0x2da058c06f0b65 0x8fc036834500aa) (w 0x2c43ce8b190eca 0x1ff4210880b1612 0xac00c84250626 0x2c619984b480ab)) (q (w 0x2c6410a8ac30ec9 0x2ac17382e50b3a 0x3ac14082710f3a 0x15405887d70c7e) (w 0x108440585dd1612 0x64212802b0ffa 0x20d202ac8e70b92 0x2c4404f864f116e))) (q (q (w 0x161c1d785c10ffa 0x1d940a184d10b1e 0x1084212802b1016 0xc4c473805507ae) (w 0x25441a40558032 0x202c3fe847d090a 0x64212802b0842 0x12bc2228e16812b)) (q (w 0x1ff404a80e901f2 0x109401584211016 0x5f46c8409f8032 0xe8412080ab82ea) (w 0x1d54047813d0942 0x29dc4c4811908ea 0x8fc55e8c390b5e 0xccc04f81430eca)))) (q (q (q (w 0x1e74431809501d2 0xc4c18d805502d2 0xac210880b0ffa 0x2565848019084a) (w 0x2541eb88a90ec9 0x3e402a81690f3a 0x1084212880b0ffa 0x166202ac0190056)) (q (w 0x1d544e2822d0abe 0x132423184751582 0x64212802b1612 0x50c51f8764812b) (w 0x2ecc33488351976 0x2b043aa89c5045a 0x27e22284630252 0x1774584809515ea))) (q (q (w 0xac3fe84211016 0x202a04ac019084a 0x2c2404a8dbb013e 0x109401587fd0842) (w 0x10e46d240958032 0xb443348abb0c9e 0x2c66ff82ec813f 0x1d5438b823f10c6)) (q (w 0xebc0a184630eca 0x20d424284ad095e 0x13442e0852d013e 0x2c245888dbb11ce) (w 0x1ff4210880b0626 0x64212802b088a 0x5ca04ac09500aa 0x1d9438b823f14ba))))) (q (q (q (q (w 0x32ec3aa8ac10286 0x50c05a8764813f 0x32dc0f484af0756 0x2b043aa809f03c2) (w 0x20d4242846308ea 0x2dc43aa409f888a 0x202c04f846308ea 0xac02a87fd0842)) (q (w 0x25604a8019084a 0x311c6558af505ed 0x27e04a83130bba 0x29da0cec0e114ed) (w 0x6760ce8c4707d6 0xba20f3c6751a6d 0x2540ab886500b6 0x16e11d816b00aa))) (q (q (w 0x7a611d8d9d1b91 0x4c466d8af50105 0x1641a242158236 0x74404882170b16) (w 0x7a40d382e7042a 0x31c467582c7141e 0x19a441a8b970fae 0x2c040b5823b00b6)) (q (w 0x10844058b09032a 0x2540f388330ffa 0x109401585dd0626 0x17c405840598032) (w 0x31c40b8cff03c2 0x15402c879d02e6 0x15600c84250056 0x2bf455d88f71069)))) (q (q (q (w 0xf042ac8345063e 0x32ac04f85bd07b6 0xcc0b7802d188e 0xc4c58480550012) (w 0xac3fe84211016 0xce04a8019084a 0x1d941eb823f0339 0x1094015880b0286)) (q (w 0x15604a80190842 0x1094015884d0ff9 0x239c65580cd0032 0x15404a83130066) (w 0xac44dd87d68033 0x108418985dd1792 0x6440589b902a6 0xce0708bb48057))) (q (q (w 0x19341d081470685 0x1561e1808f14ee 0x101c42d871f05ed 0x2c24019805500c2) (w 0x6441683130bba 0x15601581430eca 0x5cc4e08b77102d 0x1663fe802b0f3a)) (q (w 0xbc40b853f10f5 0x2bc09382f30d02 0x121407780590472 0x218c41a813901d2) (w 0x7144ae811d188e 0x1c7c03688c105ee 0x20b458480090112 0x50c3b284a30032))))))) (q (q (q (q (q (q (w 0x207a004c7fd0056 0x350202cc731061e 0x16403680090786 0x6441683131612) (w 0x2601581430eca 0xe8409580ad05f1 0x22ac32682ab0236 0x10041e1808f14ee)) (q (w 0x64584800900c2 0x15401581430eca 0x19341d082f88013 0x23c1e18b09016e) (w 0x640048b9700c2 0x15601581430eca 0x218c300868105e5 0x47c05a898b0252))) (q (q (w 0x11dc1e1808f00aa 0x38408c8b9700c2 0x128c0a187650012 0x2600c8b090056) (w 0x262c4e086011069 0x131c40b8119011e 0xcfc3fe880b11ea 0x11ac030847508ee)) (q (w 0x3845cb8033023e 0x1c40368abf0e62 0xc4c2ee8b090132 0x2408740558032) (w 0x20d202cc05f019a 0x14f416382d70c92 0xcd41d6813f1016 0x1264497880a80b7)))) (q (q (q (w 0x12c02d809188fa 0x12e41680930656 0x2400c80911059 0x1214497405b8eca) (w 0x2400c882d106a 0x2fa048c7fd0eca 0x46409e88f50756 0x6418985dd0fae)) (q (w 0x2144c8409586ae 0x1cc3ce8221014a 0x24416b8b27012a 0x16c19a880b0772) (w 0x2400c882d0096 0x1ff402a876500be 0x235423b8dc48097 0x164025833f0812))) (q (q (w 0x6418985dd06ae 0x1bc2f883328097 0xb41c187d70266 0x32ac17b88e7099a) (w 0x2e5c18985dd188e 0xb600c804b00c2 0x17741f9861b11cd 0x1bc02780190626)) (q (w 0x1845cb80e70fae 0xb407480190096 0x13c30288f4809f 0x1bc07483130bba) (w 0x2e5c01680e70fae 0x13e00c804b00c2 0x171c59b89471015 0x3340738c71009e))))) (q (q (q (q (w 0x12c0308b97005a 0xb600c80550eca 0x176c1308db100c1 0x5b42e285c90b96) (w 0xccc13485e504da 0xdfc1dd404b81d2 0xfac33680e3188e 0x17ec47a404f8032)) (q (w 0x13c3eb832d0cb6 0x17742638633099a 0x13e00c802d0626 0x270441a85dd0095) (w 0x16cc3ce804f102e 0x1ff400c802d1612 0x366c19580388097 0x54c1a185dd08d2))) (q (q (w 0xb418980191372 0xc4441a40398842 0x4c20f84b70cd6 0xdc1ed83050656) (w 0x3e418f8039166e 0x198c3fe834302c2 0x202c21089b902a6 0x2c242d9879d0096)) (q (w 0x6441683130bba 0x54c0d44037805a 0xc4c58484211372 0xf443eb404b8032) (w 0x12d400280eb0802 0x14ec5e281e504e2 0x36fc3eb400586fe 0x9c425a80eb0802)))) (q (q (q (w 0x14027c62d1c4e 0x5a417a88e70b92 0xb400c83130bba 0x2f140748270800b) (w 0x6418985dd009e 0x14ea027c37f005a 0x64027816d08ee 0x97c473404f86fe)) (q (w 0xc7c5b740558b92 0x16e5c2880a80b3 0x1ff402d80590689 0x13c26684c7102e) (w 0x2418985dd00aa 0x1e7401c8037005a 0x159c2ed4005800a 0x1fc23e82f70cae))) (q (q (w 0x1d9416881330832 0x270458c816d106a 0x1774199827101f2 0xf6c2e585c30b7a) (w 0x3a4623879d102e 0xde58480050ffa 0xd1432d839d05ed 0x2c24339832d19f2)) (q (w 0x16f400c83130bba 0x5a4473403987d6 0x311c6558039006e 0x14016831301d2) (w 0x202c0748b22806f 0x21fa002c005006e 0x6ea01bca4d174a 0x11f43b2808f0c9a)))))) (q (q (q (q (q (w 0x184257899f0966 0x20b401680091612 0xe6222802b0032 0x99a027cd890265) (w 0x39c0274037806e 0xe0c1968b970e62 0x23d426681570cb6 0xc4c2ee84c716ee)) (q (w 0xe40028019005a 0x1ff4004884c805b 0xe41898cab019a 0x21da01cc15711ce) (w 0x3e46eb804f803a 0xe412280f915da 0x20843ea8019105a 0xac00288330012))) (q (q (w 0x263fe802d102e 0x21ea016c48510f5 0xe6242853f01f2 0xac4168b27106a) (w 0x1401788170032 0x9c2015c7fd0012 0x11d4567405582da 0x16e05d879c80b3)) (q (w 0x4ca042c48b1379 0x318a048c07b01ca 0x15c432140958512 0x3c3c9844f1206) (w 0x1e7c2ff8791056a 0xe14040879b012a 0xa243c780530f3a 0xc240ab81b2812b)))) (q (q (q (w 0x27e06c84cd099e 0x355a052ca9d099d 0x3d438a827f0302 0x23f40228854815b) (w 0xfec1b58ce8808b 0x121404a80b2815f 0xe14040879d0f22 0x206144878f0176)) (q (w 0xa243c7800f00b5 0x16e3c880810f26 0x1b0a040c60d0505 0x20d450f86390626) (w 0x1fc4234805d0842 0x35ac33b880104e6 0x25401a801a812b 0xfcc6f28788812b))) (q (q (w 0x19dc13989a50b76 0x2c604a8cb3084e 0x32cc05880970151 0x32cc2138639012a) (w 0x19dc5a28677012a 0x8601087fc812b 0x25e165899b11f9 0x1a12054c44f12a5)) (q (w 0x23aa058c0f101ea 0x2c449d8cf5007e 0x2ce66686b30d76 0x2d616581d91b31) (w 0x2ee3f882731001 0x16a059c2450165 0x16e458240bf82d2 0x173c15e86710be6))))) (q (q (q (q (w 0x18ba063c03d0eee 0x2232070c6090cba 0x197c2f481951bfe 0x6d402d40e7857a) (w 0x47e199826881d7 0xaca093c2d705d9 0x141408b41299352 0x51e01587ec8273)) (q (w 0x203a0b0c4ff022d 0x1a20b4c67d0cca 0x1a63bc82d50f4a 0x17042d88b550615) (w 0x15542f380690c9e 0xa3455440698cd2 0x3c407a869482df 0x320c0c109021e))) (q (q (w 0x296c05c843d06ee 0xb9c17581330256 0x147c532407b80f6 0x46406f812e8173) (w 0x4ae1d8832481bf 0x21e20cec47710f9 0x175c29480a50bae 0x116a052c3070e62)) (q (w 0x1e0a0d3c3011612 0xc041ac81a70062 0xfec06c8314834f 0x113c41f851d099e) (w 0x1d0c1848b090e56 0x2a745c4872d034e 0x69e1808731060e 0x30a2052c0a50e59)))) (q (q (q (w 0xacc15c41b38566 0x54e1e98152836b 0x36a0ddc0531b65 0x383456240db8ec6) (w 0x78621089d6838b 0x1b4a0f3c64b0941 0x11ac57241e9862a 0x88e43882c0842b)) (q (w 0x3102089c1130565 0x641cd422d8cd6 0x94e58482e2847f 0x19ca12fc3a507f9) (w 0x13bc1594261989a 0x9b628788e884cf 0x1b12144c50d0e6d 0xbf4323428f802a))) (q (q (w 0x8c6118805a8557 0x16a119c23300b5 0x89c02d416382c6 0x8e611c805a844f) (w 0x16a11dc23b00b5 0xa0402d4287850e 0x8f611e805a8503 0x16a114c22900b5)) (q (w 0x1bc02d407580ea 0x6260c4805a80df 0x16a0c5c18b00b5 0x59402d418d831a) (w 0x5ae0b5805a82cb 0x16a039c07300b5 0x6bc02d41ad835a 0x6460ca819080b7)))))))) (q (q (q (q (q (q (q (w 0xaba0b9c19502e5 0x14746624195822e 0xc5405f84d2835f 0xabe00c872a855b) (w 0x134c26681eb02e5 0xac600c873082e7 0x64215ac1ff0e25 0x240c397420d841a)) (q (w 0xc0c27942b99616 0xc1c398855502a2 0x177426a41518e5e 0x5462f381508583) (w 0x1d0a16ac3590061 0x1cac39a800f0f0a 0xb543eb42b18562 0x2a2158c2b105ab))) (q (q (w 0xc0c15c42dd8a3a 0x140c0a7851d0e82 0xc5415684d3099a 0xac418381a70e62) (w 0x3c3a1844f022e 0x296052873505aa 0xaba0a7c1510e5d 0x68a0a8c731014a)) (q (w 0x69e59f8a051c86 0x59a156c2010fdd 0x7c12d42af8502 0x204215cc0d50216) (w 0xbba171c82100a6 0x8a40e842e58502 0x250432842298466 0x3a408f42338ca6)))) (q (q (q (w 0x2524271893a823f 0xab2173c5a701f2 0x2fc08f42e9801e 0xb0665582c0823f) (w 0x1f8a177c02f0fb9 0x2c2c40442f58032 0xbde029880b0a0a 0x636196818d09ed)) (q (w 0x5ae263816b1305 0xb5217cc5c702e5 0x4fc08c811b09b6 0x9c44542d58276) (w 0xe3c20c42fd8052 0xbe439343018836 0xb9217cc5d30626 0xc0e11d82e585ae))) (q (q (w 0x3aa182ccc90fc9 0x62402681d102c6 0x58e1f78748809b 0xaea0c4c18b1b25) (w 0x7a20c5c40b120e 0x8c40e841e98502 0x194c17986110ac6 0x5944af42bb8ca2)) (q (w 0x1844460856303a2 0x194427386530b62 0x2302183c4c7189a 0x6b2185c6970926) (w 0x340a8404d809a 0xac2006c0170026 0x4e00a800b0022 0x5e47984990019))))) (q (q (q (q (w 0x70a158c49b026d 0x6403541c3846e 0x14dc0b284ce861f 0x7ac07541658bae) (w 0x75c3b041e583ca 0xc46217843083d7 0x2a218dc5a101b9 0xca606c89450866)) (q (w 0xcde32e86090971 0x2dc03f808b1181 0x23c006408b97ca 0x8c411385da8673) (w 0xa0419982d705da 0xbf41fd433f989a 0x114430f8d428683 0xccc09343438892))) (q (q (w 0xb6a093c2390502 0x115a16dc2451836 0x2cfc08489870162 0x211449281db01b2) (w 0x37417e8d08868b 0x2cfc3d6810886af 0xd6e0fa800c86b3 0x29218bc3171b09)) (q (w 0xd7e00a800b0022 0xd8e227895719c9 0x9cc3b184ff0ff5 0x3641a080b286d7) (w 0x8e452b4341889e 0x26821b6c2bd0cbe 0x23f46728a6d0b4e 0x16c32f81750e92)))) (q (q (q (w 0x1d6411c807514ae 0xa7c0ed81570286 0x3644228925068a 0x18ec08b87f70fea) (w 0x25bc3fa434580d6 0xd1427f836b0082 0x5843f9434580d6 0x58603583451006)) (q (w 0x5841a2c00f0035 0xdae11c82ec82c3 0x15f20b0c161067d 0x187c5778cc103ee) (w 0x91c12b80d50546 0x13fc122888b1bae 0xee44c3818086e3 0x343415183430956))) (q (q (w 0x1ed20c0c4ff0ee2 0x91460d86250636 0xdb44cf87568637 0x1ac2eb8def088a) (w 0x33c027434382c2 0x13fc28d8181094e 0x29b418d418181f2 0x9f40fd81811836)) (q (w 0x1fbc37080f919be 0x1eec3f3863b0686 0x5843f284ff048a 0x5843f187e100d6) (w 0x343415185188303 0x334a1a1c7711116 0x2bba1b6c3111492 0xdb418d8c1b0542)))))) (q (q (q (q (q (w 0xc842728343019e 0xb9c13e82b903f6 0x1f8407c8cdf1246 0x13fc3dd87e7048a) (w 0x19ac251806b0fca 0x5840c080950fde 0x333c69d4161867e 0x2cfc06c809b07ba)) (q (w 0x1b820c0c1610ade 0x27143f78b4b08fa 0x19a431d8a81057a 0xb1c3dd87e70026) (w 0x8ec3f187e119be 0xc6e0c087e502c2 0x157466f82c71359 0xc6c1e9859d0fc2))) (q (q (w 0x4c0b086690476 0x19a418140138302 0xc0e1af87728303 0x58400983330301) (w 0x2e6411c87588027 0xb5c529847d14ae 0x1fcc3fd865f14fa 0x179c18182b30e92)) (q (w 0x2cfc1a041618026 0x15ac71887f28303 0x4c26c81610302 0xc6e06c80a882c3) (w 0x12b42fe847d112d 0x14743a4844f0c42 0x20ac2cb8b73075e 0x8ec334855500d2)))) (q (q (q (w 0xd14009830302c2 0x1474184883e82c3 0xc8618a84cf09a6 0x53a19fc4c7017e) (w 0x2b220a7c06f00e6 0x6242ed43418bce 0x6262f384c7091e 0x267c3ac435f8606)) (q (w 0xacc23c8445024e 0x9440a74127855e 0xdf429d81e903ca 0x2fc18a84cf09a6) (w 0x185c0a7c281098e 0x58431d806b024e 0x1dec0a741278026 0x584009863b024e))) (q (q (w 0x189c14f82e4824f 0x165c3a4851d089e 0x19a42aa80690446 0x179c14081270476) (w 0xe7a034c1610026 0xa7407082130a6a 0xc0c32e83a318ea 0x3c0b080130bce)) (q (w 0x2d54460406980d2 0xcfc2228131023a 0x134c262837d178a 0x131c05f8315099e) (w 0x1a43a481610026 0x1a60b0801306be 0x129c3128c130269 0x35b4709810d0b46))))) (q (q (q (q (w 0x24ec0fd8c191302 0x337c3f780d5019e 0x1f840178e3101f2 0x4c26c863b048a) (w 0x1a43f187bb0fce 0x19ac34b830681c3 0x3064024841d08fa 0x354067893b03f6)) (q (w 0x337c71880f9058e 0x4c2f384d90fc2 0x1a603480e10f76 0x21041a08229121d) (w 0x15542f3849b132a 0x38403486670e66 0x742034c3030026 0x1984649862b0242))) (q (q (w 0x52c46082d1093a 0x2fc1f98b55099e 0x18242f38303098e 0x53c00980690746) (w 0x62403480130c76 0x4e181801300d2 0x86c0cf406981ce 0x222a070c13514da)) (q (w 0x22f40064121832e 0x1a43d18748824f 0x4c09c87f301b2 0x1ea034c06b068a) (w 0x934613407b80e2 0x18c082810704fa 0x18e0be8a1100ca 0x12442a0838f0585)))) (q (q (q (w 0x339459e851f0b4e 0x322a098ca7b0152 0x15e423840d181a2 0x141422780a907f6) (w 0x2a61d88ce507be 0x3960728a1304e1 0x15618a82b700a9 0x1aa20a5c2d70465)) (q (w 0x14dc4b1414f8d4a 0xc5a0b0c2a902da 0x53a0c4c17100e2 0x127c0a0414f8666) (w 0x3420a0c4790aa6 0x12bc25981310762 0x18ec530868b150a 0x7a622780130272))) (q (q (w 0x2844031810512fd 0x404098406382fa 0x15e42ba84ad1992 0x18c10d821f0522) (w 0x5043a4844f03d2 0x1a4181863b0fea 0x4e43f987f70f7e 0x2a2031c0130a0a)) (q (w 0x2a144ce83b101a2 0x152054ca610d16 0x176c35280a504a2 0x13d427c8563065a) (w 0x29626386330bce 0x67c083815713ed 0x41c1fd40d18346 0x13340ab83090342))))))) (q (q (q (q (q (q (w 0x87c148851d099e 0x2940ba80d10436 0x5043a4844f0152 0x1fcc0318315098e) (w 0x1efc28280690606 0x18e00981390fee 0x41612683e10b59 0x1bba031c34500c5)) (q (w 0xc3424183010efe 0x23d401383690e1e 0x99c1fa83090eda 0x113c40a8315098e) (w 0xf7413988090a06 0x1fec00781170566 0x4c0348063103a 0x1a619982f280c7))) (q (q (w 0x340c882070f89 0x131c4bb84f519f2 0x22242f385810a7a 0x27140468ab8820f) (w 0x80c14588ab1666 0x5d40bb87ef1652 0x24ec3f282ef0eae 0x3e46738b19058e)) (q (w 0x17a41228e0119be 0x4c3f383030c76 0x4c603187e30fc2 0x47624e811d039d) (w 0x1d5c32f82d708c1 0x1f8418187ef1632 0x4c03181310fc6 0x1694253877c8283)))) (q (q (q (w 0x9f4032804f05f6 0x28445b78241191a 0x3e40f7817d0a36 0x65c64641918a0a) (w 0x3e45d2810d009e 0x120c4d988c0809f 0x3342978c7b023a 0x5ec0cb894f034e)) (q (w 0x222407c81ef0606 0x5040c887e50262 0x2c643ab87e70f76 0x1f8c3f087eb0a0a) (w 0x41a0cfc0630026 0x9040d184a900be 0x2c643ab82d7033e 0x13c0c887e50a0a))) (q (q (w 0x1fac3f087e30282 0x4c03187e70f76 0x23c467d8df8809f 0x41c0cfc3b1076e) (w 0x694386805f00ca 0x7bc0c887e5009e 0x1eec0a082d701f2 0x141458c87570fce)) (q (w 0x4c3f187e10fd6 0x92c101404f80c6 0x1cc2083c27f04fa 0x230403f871f057e) (w 0xbcc176888900f6 0x253c0668333023a 0x41c0be819b0fca 0x13c10c821b043e))))) (q (q (q (q (w 0x3e458c875705ae 0xc0c31d87e30262 0x1f8400987eb0fce 0x339c177404f80c6) (w 0xcdc03180130fc2 0x1ee031804f0fde 0xc0c2f48e010459 0x253a098c013009e)) (q (w 0x1a620a0c065140a 0x131c0aa814b06f6 0xc141d785e70616 0x126c5b6853d0b02) (w 0x3e409885050606 0x4c3f587e10cd6 0x52e163804f00c6 0x14840be873d15a1))) (q (q (w 0xe3c0248687036e 0x302c51a867b04fe 0x18ec0a0814b1a0a 0x1ec28287bb0fce) (w 0x1f8407c80130fd6 0xb1c034407b80c6 0x1ec10c866b0262 0x1c1c00e4069809e)) (q (w 0x1a413d867b0496 0x1ec10d8221043e 0x13c25187e701f2 0x4c03187eb0fc2) (w 0x15bc159809a803b 0x2f413e404f803a 0x9c0644063849a 0x113c1b189590c4e)))) (q (q (q (w 0x11f416c80fa80d3 0x34240778aab095a 0x323466280fd04fa 0x1a409a80c9053e) (w 0x742b783030c76 0x9c30b844f1a9e 0x1a6009876d0252 0x44c19385a501f9)) (q (w 0x116418683010836 0x1b7c36e86e90dea 0x6e40db82cd0db6 0x4a4281802700d2) (w 0x26c08b83dd0eda 0x742b7863b009e 0x1fca013c013167e 0x200c17b831f1296))) (q (q (w 0x1fca027c0130a06 0x9e013804f022e 0x199c2aa818b1a39 0x15bc04d406987a6) (w 0x9c00e800f00f7 0x140c034854a804f 0x1a600e80130606 0x2f655789850419)) (q (w 0x1ee08b807b0039 0x32631281df0c41 0xa7c3c381c51031 0x23f40cc88e11116) (w 0x1d7208bc5031022 0xccc55e809b1632 0x15bc334811705ae 0x13c2818027003a)))))) (q (q (q (q (q (w 0x23f208bc01300f6 0x7408b80271a92 0x2f640d782788263 0xc24557831502ea) (w 0x26c1598129089e 0x15bc02781170262 0x9e03d8027003a 0x1ec00985030a95)) (q (w 0x9c03480bd004e 0x9e00e801300f6 0x30ca027c34f0d91 0x3e41208cc905ae) (w 0x1f94281817d0fc2 0x9c009801d0cd2 0x2dc4521800c8027 0xb5c1ae860f0606))) (q (q (w 0x7400985550cd2 0x2c00881508027 0xa0408f400b802a 0x56456893a8023) (w 0x9e5e68339016d 0x2f3401383c70019 0x5bc2854027847a 0x96c0ac82a680d3)) (q (w 0x243f6407b84b2 0x131c294809e8137 0x2f614385f8813f 0x1dc468682a31139) (w 0x47e10e8580822f 0x27aa098cbab0fe1 0x27ec4ee41358a8e 0x118c006414b8fe2)))) (q (q (q (w 0xa8c364415988ea 0xaf40e2416f8542 0x66600581d08317 0x24aa0cdc00b10c5) (w 0x2c4e241a18016 0x69e00589e6834b 0x27920d7c00b1155 0x2c59941c58016)) (q (w 0x74600586ea839f 0x25920efc00b0bb5 0x2c63941e98016 0x8360058752840f) (w 0x1932109c00b1669 0x2c16742238016 0x3ee00580fa8453 0x6a2116c00b0525))) (q (q (w 0x2c16a41a98016 0x8f600582ba8467 0x292026c00b0099 0x2c08e40a58016) (w 0x47670082128017 0x684118819b05e1 0x9061438c508463 0x96a014c0291999)) (q (w 0x5f459f8245013a 0x99e07a8324849b 0x120456588f10171 0x20cc0158cb28173) (w 0x364665811684f3 0x114c41a88210faa 0x185c00487ed0896 0x20d42ff87fd010a))))) (q (q (q (q (w 0x5341ee81ec810b 0x20d441087d50dfe 0x1ff430b80090fda 0x151424589dc822f) (w 0x1fb4229811703db 0x20d430b87fd0012 0x20b413c8085105a 0x2142258146810b)) (q (w 0x185c004408584f2 0x2446b87ec8013 0x2613c80850ffa 0x692042c0f90859) (w 0x19ac11e86530ac6 0x9146bc41178bce 0xb5c185414781f2 0x9ee2d88410847b))) (q (q (w 0x1ff4419896f0135 0x2433581368137 0xd4c1e4823c8523 0xf7452a80090cd6) (w 0x1ff414887ed01b2 0x2404d880b0936 0x26e3fe8817005e 0x55460e89e302a5)) (q (w 0xb5c335849b16da 0xac3f6844f1016 0x26c26c844504f2 0x1fb41ee8b2d0012) (w 0x2bba004c7fd0056 0x643f6402b880a 0x26e3fe80090f0a 0x1fb411d867f038d)))) (q (q (q (w 0x1ff46f080090032 0x26c405867f023a 0x50c5f540098012 0x16bc11781a48137) (w 0x2a44293411d87ae 0x6920aacbef0a5e 0x6860d08231044e 0x71e29a85370105)) (q (w 0x8ca0f5c1eb0a15 0x305c0e842318336 0x3ee23e82d701f6 0x13d427c832d0ca9) (w 0x179c2638b551092 0x81e23b820683a3 0x377a119c66b0561 0x223c120423d8ac2))) (q (q (w 0xf461a42919002 0x31c3ff42938012 0x19c414381a0818f 0x11dc338845c853b) (w 0xa9e21280531032 0x2f4430803910d1 0x2406382a7084a 0xe414e87ee8073)) (q (w 0xe600480c70566 0xbe205ec2a70011 0x242128477050a 0xf542a887bc850b) (w 0xe405e8425050a 0x36a05ec009018e 0x672142c0531382 0x2ec2f18def1c72))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c2e78671050a 0xacc01c80bd0fde 0xe60358009018e 0xffa05ec3c30019) (w 0xc4c1a587270b8e 0xbe20cec4250ba6 0x25449342859162 0x101a01cc0090072)) (q (w 0xa762de86170f52 0x24a415c81ef05f5 0x1214297824501f2 0x1cc0378150854f) (w 0xcc4195806080e7 0xcc039819d068e 0x2421280530626 0x237a019c0390c2e))) (q (q (w 0x174c212803d053a 0x67600480390626 0x244214ec1010839 0xac665e84250376) (w 0xa1423a8dcf047d 0x347a15bc4250c2e 0x21414288f1088a 0xa8c1588a870d9e)) (q (w 0x1f1c21282b70542 0x67467380531022 0x21600480390066 0x244404982e10279) (w 0x31243d3812311be 0xa140308475047e 0x11f430b84250626 0x203c0b48b9280c3)))) (q (q (q (w 0x14c57d88028127 0x214212809300c2 0x1ac01980090072 0x108c142803280c3) (w 0xce030846b0012 0x902030c8bf0fe1 0xa2042c0610bc6 0x332c0b789610d6a)) (q (w 0x14c3fa87f70522 0xfec14b82450012 0xcc3f0844f01b2 0x93440040298072) (w 0xa5c3ac829f0452 0x36401e8029128e 0x1fcc3fb87f50fc2 0xcc01c800900a6))) (q (q (w 0x50c1b587568053 0x33ac084829f058e 0xa1c04280f90ee2 0xf411a8084807b) (w 0xe401980090f0a 0x339c3f2403d8052 0x2401e878500a6 0x26f201ec0290066)) (q (w 0xfdc2ff8453194e 0x1dc466582a10546 0x5a40d0408587ba 0x15ac40287c3010a) (w 0x339c14380531006 0xa401e88030fc6 0xcc01c800900a6 0x11f40a5402980d6))))) (q (q (q (q (w 0xf621380531686 0x84401e8af90995 0xe4004867d084e 0xa2019c0290066) (w 0x117c0a940398526 0x30b423e84bb097e 0x2401984270cfa 0x241a480390052)) (q (w 0x16c11781928013 0xce01d81508053 0x5201cc2351c61 0x5659f86c9100e) (w 0x215408a88ad0d41 0x2a4416482950902 0x23840128b3f0c0e 0xf61228259019e))) (q (q (w 0x33c57781dd03a9 0x9144708259004a 0x30fa012cb3f0012 0x2e457d408583ae) (w 0x16b464d83e68127 0x2e60af86b305fe 0x2062084c03d0361 0x39c00441158ec6)) (q (w 0x52e59387fe8247 0x306c36482030185 0x13a061c2450df6 0x2543f7404f9a1a) (w 0x25604a87fe82d3 0x64e33582d716d9 0x224a0cec33b04b1 0x7562bd857d075e)))) (q (q (q (w 0x2e204fc5d7013d 0x236c06a80cf0956 0x9142ff877111c2 0xd4472040b983b2) (w 0x153a0ebc6fd0e02 0x84a0eec73f159a 0x30dc40242118cfe 0x369c37d42138a1e)) (q (w 0xa8401e42299786 0x8be1228d22807b 0x1dc211acd451019 0x91407c888b08e6) (w 0xa8c2cd819c847f 0x5f431482988483 0x15d4050424d8012 0x2543f942858ae6))) (q (q (w 0x47e1dc811e812b 0x43e08789870d29 0xa1e0b58b9702a1 0x9a148c07500b5) (w 0x27c035402780ea 0x113425382aa813f 0x261c51b83f907f6 0x2ce06c80b305fa)) (q (w 0x7a400685bd065d 0x11dc2d7840f050e 0x238412d829f019a 0x2ddc189816502ae) (w 0x17643fa84c7117a 0x2cc04f4165848a 0x1fdc59f81650fc2 0x27e04a87ff0fea)))))) (q (q (q (q (q (w 0x131c45e8b550019 0x24400801316ae 0x27e3fa87ff013e 0xcd4527812d02a5) (w 0x824066847d042a 0x8d43a48e3101f2 0x4b600481150072 0x55c4f982390521)) (q (w 0x51c08b88e1046a 0x124086841d08fa 0x5d40fd8c191302 0x354067893b058e) (w 0x6d471880f919be 0x45409688370366 0x27e004809f05de 0x45e5aa85610381))) (q (q (w 0x59644581db0ee1 0x5440c68565024d 0x7a42d7816b1312 0x49e23b81d3057a) (w 0x23840b5c1571961 0x52e0a58800831b 0x33406c81270fc1 0x454017809f02ca)) (q (w 0x56414341278012 0x5d460c823d0076 0x3e406a80cf1276 0x1d243ec81b71c62) (w 0x1ffc08a812d106e 0x27e04f81270012 0x29a05ec3cd0179 0x19c0a182210772)))) (q (q (q (w 0x81c16981ce80cf 0x1dc08d80670eb2 0x21bc099812f00d6 0x2a2c06682bd08ee) (w 0xbc00485e91c02 0x73c4b4819a80cf 0x55c3ac828b098e 0x24944a3829f1bb6)) (q (w 0x19c3f080d9108a 0x17a43378e01012a 0x45401787f7013e 0x39c40040678012) (w 0x27c0338009005e 0xb2017c009022a 0x3e449480c11c36 0x1214297824501fa))) (q (q (w 0x19e01787ff013e 0x3e449d8121129d 0x2ee42d7800c814f 0xc640a4846b053e) (w 0xb2405380cd019e 0x91466f866f0182 0x1ffc11a8421104a 0x19c04f87490012)) (q (w 0x388c4704067805e 0x14140cf81ea81cf 0x48454a82f08243 0x5dc073829f0e2a) (w 0x30449d81ef058e 0x3f407c8cdf1c02 0x45404f85e9048a 0x1ffc3a488250fb2))))) (q (q (q (q (w 0x27e01780670012 0x1d2404f82330469 0x19c41b80090ffe 0x214034402f805e) (w 0x6ac29f86e5004a 0x12a40874025848a 0x41406e80d90772 0x144454787e70a2e)) (q (w 0x15bc27f80250a26 0x19e1228009167e 0x6403584ff0049 0xbc0a587f70012) (w 0x19c0c587fa80d3 0x1a400480130176 0x5fc05d4067805e 0x24033805d0026))) (q (q (w 0x2d9c126880080cf 0x48c004805d0a06 0x1ea034c067005e 0x36442286d7051a) (w 0x93406087f10162 0x140c1228cfd19c2 0x1a40048b3f0026 0x2ea033c02f00ce)) (q (w 0x1740b440698026 0x243bd8095001e 0x104012405d80ce 0x1364004801900d6) (w 0x1743f7802f104a 0x10600c8040804b 0x108409b81e1002d 0x1740b18024802f)))) (q (q (q (w 0x6e414687b4804b 0x15dc46e86db059a 0x337c173851b047e 0x1ffc41287d9048a) (w 0x136441b80130082 0x17401780250012 0x544036808a804b 0x2f40d7804194a2)) (q (w 0xbc673802480cf 0x240a012c05d0ffe 0x112464d89dd0ae6 0xc2d686fd0e02) (w 0x6fc35a815f029a 0x9143768d0d02de 0x17fc04b87711116 0x22b401f893a805f))) (q (q (w 0x5bc6868015009e 0x75c586405d8ee2 0xbc39e805d0006 0x34340b7868f037e) (w 0x25c3b882450dda 0xfbc3fb802f8bfe 0xba03dc025167e 0x1f9a042c6ed0166)) (q (w 0xb12045c50d0636 0x1bb459f802f010a 0xbe012807b0116 0x1a04179829f0171) (w 0x128c30b85e90ade 0x1d6411c80090c76 0x43402282c70136 0x1ee07a893b007e))))))) (q (q (q (q (q (q (w 0x1d6403a811d004d 0x3d404d807b00d6 0xf40ec87f7002a 0x36406a85ff012e) (w 0x1f84012802f019a 0x3852013c02f01b2 0xbe242884b053a 0x1f82013c039004d)) (q (w 0x55c01281811962 0x11400a40399116 0x5ac12340458406 0x216151818c80f7) (w 0x50c1dc821d0145 0x164099875900ee 0x1140f981fd034a 0x5643fb807b010a))) (q (q (w 0x91416b8117001a 0x32c4008b570fea 0x33406c80d50fc2 0xe601380250072) (w 0x4342538a710185 0x7ec60c89811c26 0x3e406a80cf1276 0x9147188b3f19be)) (q (w 0x1d405e8bca80ef 0x1dc01c407b8472 0x1fc2013c025004e 0x1cc02d40398026) (w 0x2427f809280b7 0x283c1eb802880e7 0x643ab823b00ea 0x55c0a1806b058a)))) (q (q (q (w 0x1b34445835900e6 0x136411786c90d9e 0x7641228205167e 0x47a014c7f7007a) (w 0x261c0878aef03fe 0x13fc0b28b3f048a 0x1ec1ad40738012 0x2d5c03981430eb2)) (q (w 0xc3c3fb880105ae 0x44407780f501e2 0x9143b881651a1a 0x2e52039c0290fee) (w 0x7dc261857d0a3a 0x2427f82b503fe 0x23c406e869080eb 0x9140768e250b42))) (q (q (w 0x1de00484ff167e 0x8bc5e1851d16f1 0x11241b8815700ee 0x2cfc03a80c308a2) (w 0x33c06a80090fee 0x1ce01480730196 0x169c28f84ff06ad 0xc6c16d8dd307f6)) (q (w 0x1fc409880d919ca 0x91401480730026 0x9c01280090c2e 0x121456e82a68053) (w 0x1ce25185ff0426 0x101416686890db9 0x213203ac513037a 0x120c25384510f5e))))) (q (q (q (q (w 0x2cfc03a86e10186 0xae40f782e719be 0x24ec0c18185048a 0x9c014807301f2) (w 0x25c02e4027804a 0x2cfc014c2410bfe 0x200202ec025130e 0x1d601c87f30466)) (q (w 0x1d41f780131001 0x24013805d00ef 0x21c142890280bb 0x1c041a8842f13ba) (w 0x16b40a288fd0dfa 0x1a7435786bf030e 0x400f80230e0a 0x1b3436481bf0006))) (q (q (w 0x222c04b80290d9e 0x343412085ff048a 0x464424805a80f7 0xb1c10c813b027e) (w 0x23f42bf847d0132 0xe1c42e8b2f028a 0x61c07781350c3e 0xfe466a86af0d7e)) (q (w 0x1b2400082b907f6 0xbf403d81570d9a 0x1dc444580970052 0x9042ff8b3f048a) (w 0x9400480771a1a 0x1fca02dc05d004e 0xe5c4ee40218042 0x335442e80a1072a)))) (q (q (q (w 0x51411281d705b6 0x1c1435786d10b5a 0xc00f80230e8e 0x1b34364868d037e) (w 0x222c04b80290d9e 0x17fc59f82450ee2 0x2403b8d0d0482 0x9c012805d00b6)) (q (w 0x1fcc5d087e08007 0xc06680d9004e 0x13b442583248007 0x415c86f704ee) (w 0x9141028343016a 0x2427f853f1746 0x17a4010800900ee 0x332c062401f8012))) (q (q (w 0x14fc52c829b048a 0x7c06780d50bfe 0xc27f8025004e 0x36403a80210012) (w 0x242f48003003e 0xa1a001c027004a 0xec5718903088a 0x247c21680150916)) (q (w 0x337c07c80970592 0x36440187c30fc6 0x17fc14d8e3101aa 0x240c2228252802b) (w 0x10b423e848b15c6 0x25c16482ad123e 0x185c59f8cdf01f2 0x36400a80090bfe)))))) (q (q (q (q (q (w 0x9c0018e3101aa 0x1c6c35b4015804a 0x2384311815f0a3e 0x10bc2d1829b028e) (w 0x7ec60c80c3183e 0x2cfc66f80f91276 0x35406c8015048a 0x9c0018e31019e)) (q (w 0x641564015804a 0x38c406c80090c2e 0x8940508144803f 0x1a6c36a86b100f2) (w 0xe2c22a87190e3a 0x114311822906ea 0x168c20e80ed028e 0x307c024810d085e))) (q (q (w 0x306401f80430186 0x3e400f893b03f6 0x1ac1228b3f19be 0x36406a80cf002a) (w 0xc01380251c62 0xb2415c802a802b 0x3e41738ccb03b2 0x17fc1228b3f19be)) (q (w 0x9040a38770803f 0x11541a682288043 0x21fc36d871d059a 0xc4401080d911ba) (w 0x24ec0c281830186 0x337c07c82e70572 0x5400f8245167e 0xe01380250006)))) (q (q (q (w 0x2a3c222847d04a5 0x8cc414801594e2 0x20143fb800f0fce 0x9c01280090006) (w 0x105c07b83268007 0xd4424483e3085a 0x11ac4dd885a803f 0xc4c4dc85dd02a6)) (q (w 0x108400b867f00d6 0x864f7816e802f 0x8e02781970139 0x324404b89250fee) (w 0x1f8406c8b3f0482 0x9400180170bfe 0x55c28e82c0802f 0x1bec1238bc3088a))) (q (q (w 0x42401e8020804f 0x2d24011888a8043 0x3040ec866f0bfe 0x843f94023848a) (w 0x19bc2ff8b490046 0x5c00187f703b2 0x25340b94017804a 0x29643e38b77098e)) (q (w 0x17743e881530a0a 0x2400c83131372 0xb240e440218842 0x337c053866f03b2) (w 0x80200ac0150042 0x5c00a8009001e 0x202200ac0250006 0x7a010c0d905ea))))) (q (q (q (q (w 0x2b740ee826d0de6 0x30dc2428073005e 0x29c01085ff150e 0x19040aa401f8426) (w 0x35466f80f9032a 0xa6c2828213014e 0x17fc0048b5b003e 0xc0128017002a)) (q (w 0x5e009843e802b 0x128c00a807507de 0x643fd401f8012 0x4c09287f08043) (w 0x1fd2010c0090042 0x16a41248b7702f2 0x55c0ae851f0892 0x34340ce898d04b2))) (q (q (w 0x1efc3fb825d0482 0xa6a011c0090a0a 0x68a014cb290b4a 0x149c10d893b0206) (w 0x35406780270362 0x1efc3fb8023019a 0xc4c00485050052 0xc740958b4c8047)) (q (w 0x1b243fa86f903fe 0x3c44568b770d22 0x8ac08880c102ae 0x1efc3fb82451116) (w 0x149c47e402b8012 0x354067825501c2 0x1fdc01182a10056 0x8428280290f7e)))) (q (q (q (w 0x4c419440218012 0x1fcc01080130fe2 0x9430b8009003e 0x29a00fc0150006) (w 0xc2358b23019a 0x5400f800f0072 0x4c030400f8012 0x3c18780218012)) (q (w 0x102011c015003e 0x388c401402b817a 0x840a38ce711c2 0x129c429402f8052) (w 0x97412b8d870202 0x9c293893a807b 0x29c06680cf0202 0xdc01e815d0626))) (q (q (w 0x84011802f0052 0xc00f8015001e 0x51a013cb3f004a 0x5401180270052) (w 0x9e0128003003e 0x2e5c3af8b570055 0x28ac22283b90432 0x2014538882914c6)) (q (w 0x3c0108025004e 0x14142b78015003e 0xe00180090046 0x262d780590019) (w 0xc4c21083ff0351 0x3e00184c7062a 0x4540078e330469 0x1ffc157801904c6)))))))) (q (q (q (q (q (w 0x50434340158006 0x41c166821f0db6 0x9f413f85430496 0xc8c0be8cc9191a) (w 0x141407c88250fb2 0x54200fc003055e 0x1d9c6238d4d07d6 0xffc47a87c106fe)) (q (w 0x55c1328171099a 0x7c08a84c716ee 0x59c18a8313002a 0xabc00c882f0a0a) (w 0x66200ac0030ffe 0x3940e3401f844e 0x4cc21b802b0b96 0xf6423f82eb188e))) (q (q (w 0x17ec0748441172e 0xaa4189831508ee 0x1400a80190006 0x97c20440158006) (w 0x3a415488af086e 0x3a413d800308ee 0x1032010c00308ee 0x6a41ff85c701d2)) (q (w 0xc5419e80238626 0x9600c8003002a 0x9400a84250041 0x8622184ce802b) (w 0x2600183330011 0x7d4111828f0929 0x2405e849f011e 0xc16b80e916ae)))) (q (q (q (w 0x4600180108013 0x9ba012c2810341 0x5d44a7827d019a 0x8ec07581ad00be) (w 0xa0407c80bf062a 0xc046a340278006 0x1a241f28c8d18f6 0xa607c8b3f0de6)) (q (w 0x99a017c36f0511 0x16a4347827d0de2 0x13b427485211096 0x14fc16482cb01a6) (w 0x1fdc3fa817d1746 0x541878505167e 0x20040048758806f 0xdc3fa817d06c2))) (q (q (w 0x311a01bc30f0a0a 0x353413083eb01c6 0xffc3e0837f0eb2 0x2ddc0ab88f5099a) (w 0xc5401b84c70626 0xc3c282856f0c2e 0xde0018011002a 0x84c0ad8add1ab9)) (q (w 0x128c0168929090a 0x200a016c5ff01f2 0x65201ec0030096 0x3c59f8213054a) (w 0x14142b78617007a 0x10b418781ed005a 0x4400a826301f2 0x87c083400f806e))))) (q (q (q (q (w 0x332431485430322 0x141407c8b3f02fa 0x206c004875c805b 0x23d426289388013) (w 0x185c18a8313099a 0xc07484c7002a 0xb4004803d8666 0x5401b80111632)) (q (w 0xc007830f0ade 0x1e00180068013 0x1940a280290d55 0xd84003884d0216) (w 0x2cfc0be851b191a 0x200a003c50501f2 0xf2016c81b0466 0x1c01680030ade))) (q (q (w 0x3c01b800907de 0xc0028011061e 0x185c18a8022800b 0x109400c8003002a) (w 0x129464f4005800a 0x1e29f8b6b090e 0x1bc44b680630d0d 0x11c2d3832507ee)) (q (w 0xe644e884e9090e 0x141429f817d16d6 0x78c0f280208013 0xc05f80eb062a) (w 0x12cc240802e801f 0x1fc2008ca9b095e 0x56002801303f2 0x22b45448acd0765)))) (q (q (q (w 0x6634588a9128e 0x113c010c0050e91 0x542228c030047 0xfec2d58a2e805b) (w 0x2a941448373191e 0x240c29980111186 0x842ff86a30192 0x2cfc00a856f1a9e)) (q (w 0xc1168003005a 0x111460181308023 0x3344fb402d800a 0x2fc14082690886) (w 0x322017c003062a 0x2ebc1aa8525086a 0x1a2c385838b015e 0xe2201bc9730966))) (q (w 0x252c094831f0612 0x50c3b484291002 0x128c41b802f006e 0x20a401683330ade) (w 0x8b400180050026 0xc59f80150022 0x23 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,213),(3,172884047721941213509653368899240381136937),(4,21103948884453163631902982277882724393),(5,1148538311436017716),(6,14631420108),(7,101166680703016),(8,136355616071777),(9,17114497145),(11,123709286236281),(12,1416266117774925923131136414349443153814233092),(13,123709286195286),(14,140203840405625),(15,102266461061160),(16,2064508),(17,138544975421525),(18,17180295208),(19,16173948968),(20,1787976883573407748),(21,1080983769148702865),(24,2039920),(25,9798975495),(26,1139527262481096791),(28,116556689252436),(38,56221839806623085169639464),(41,2040039),(42,97868145918004),(43,11208417426),(51,1080983769819791505),(52,139102449025145),(53,1966192),(55,9195020328),(64,16980074548),(72,990895281846394932),(82,9408920468507174019124),(84,2535600816102031415772730137845792),(85,9150657026130956328999),(86,3910989000341916581895),(94,14631444625),(95,11073388584),(99,16711123030),(100,68727664771117),(104,40546038005526804872788159159674912801),(109,139103657689190),(111,120958896726068),(114,9003002003254322176052),(117,828759099466383400),(121,139104395993174),(125,140203907317855),(137,67076048461901),(152,9372081013107238641757),(156,544997683157966889),(167,1080965074632187956),(168,9798992004),(176,1139507474359001140),(182,11611185204),(191,139096744730711),(196,81373592330292),(201,17114710241),(204,12483674284),(205,1564844),(211,140750106329233),(215,12483698833),(221,141303955308646),(225,140753663434925),(226,16174760113),(230,127002116546622),(232,140203235868815),(234,43828800448898920207974504),(239,140199410892852),(243,1157556510840824026),(260,1040401339219894294),(262,9445877012551230283961),(263,1139527262481096788),(264,16175079608),(273,122057670140046),(275,11879702568),(280,999893685343649912),(295,12550823988),(296,12013690932),(305,572023680042459177),(308,846777896022474804),(309,9002857885867223318580),(312,9002857882567748780084),(313,16979255381),(316,16644014200),(320,12415565864),(321,16778747956),(327,1148539960636350516),(340,16980090932),(342,1135023662853726292),(345,8322211925),(351,103363959160884),(366,1067421837673799700),(369,8053940326),(372,9298172439622528737367),(384,47834259382294),(394,2007092),(400,8338666980381257539636),(409,1548340),(418,123709286195285),(434,3763487110841554223108),(435,302088200514816231442559287346),(444,16711622708),(460,572019281995571222),(534,69825095983126),(543,1144038014638342265),(545,1022420481855488052),(563,73751411710888521687638037),(583,132506654711860),(613,131956496638158),(623,140754200477748),(665,4685950410921437724716),(668,17114800180),(759,1040450275138216071),(764,140754200232120),(792,1139544861982810300),(793,15167692852),(833,936828446482432135),(836,1787965337157812228),(841,9003029011654390005852),(850,131951395651636),(864,1139534963693428788),(881,116556286443604),(895,14610298737421724516418),(911,13758505095),(925,4686035995257410584622),(932,16913170556),(988,140202430939286),(998,46731995824133),(1020,36876001003375281740070918),(1041,468412297619251205),(1054,51682885672982),(1117,4685950429614880497685),(1121,69825498669118),(1133,69827377725500),(1143,103366442483775),(1153,69827377856604),(1187,53329065574417),(1188,5839142982),(1203,1139548159443697837),(1213,12818104342),(1231,62128917282833),(1248,572013784035156009),(1254,572025877991931983),(1265,122060489080974),(1285,32039928803546090068017158),(1290,1071978770998018193),(1294,69827377872958),(1306,507923),(1309,47833453936662),(1343,9445876983410548113534),(1346,46731995906053),(1362,572024229395554366),(1371,752158315127275528),(1374,1153054008510218385),(1402,134156593676493),(1420,53332152754193),(1439,67),(1440,139104395952316),(1564,140203907317905),(1565,69825498636373),(1566,563003285574426644),(1606,5838782483),(1625,139104865648760),(1630,136905774579814),(1635,495453140527923222),(1645,1022421581635739802),(1661,32040297760945562395926534),(1701,1117016417612955768),(1703,16912310364),(1704,57430913236219648715071526),(1707,3910984495093021786156),(1728,1153061708514443439),(1744,1148554259388268664),(1754,122058542571662),(1765,122058542899342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596469 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1400982ad0fe1 0x4c10787f0802b 0x20200ac005002a 0xc012402d8006) (w 0x4c00884a30d02 0x2a1400c4025800a 0x282c41186888033 0x141428f85750dfe)) (q (w 0x287455280ad00d6 0x3242998a351186 0x842ff88db1206 0x4400a80231a9e) (w 0x860018025167e 0x1f423382dd03e1 0xbcc53f82c702da 0x140098769062a))) (q (q (w 0x355a011c0030666 0x34431280c902ee 0x46c1418cdb0bfa 0x8640d782df0516) (w 0x1da419981a70046 0x4c44cf85050152 0x844148831106e 0x2cfc18a8681004a)) (q (w 0x4c00a80110946 0x132010c003000a 0x89c3528003017e 0x93c4b380238332) (w 0xa04134826b0b8a 0x2fc18a8445057a 0x1b0401140258006 0x33412783fb0612)))) (q (q (q (w 0xa04134826b0886 0x2fc18a80250552 0x50c00c40238006 0x75200cc44d088e) (w 0x14740c782170a7a 0x1b431881990336 0x54401581610112 0x1d6406d8091035e)) (q (w 0x1c13983150032 0x111c30b844d0a0a 0x111400280df005a 0x9cc03587f70006) (w 0x4640334007857a 0x85a00cc9e3027a 0x11940f38157156e 0x17c12880df04e2))) (q (q (w 0x17bc05b86a502a2 0x6423e84ad075e 0x2406d84c70c66 0x14141398005062a) (w 0x234154819b05e6 0xb40d781610332 0x128c21487590006 0x1c035899f04e6)) (q (w 0x5400280210046 0x840348b3f0022 0x3c00f4007800a 0x9ac037824f01d6) (w 0x2fc18a8333029e 0x1a4a004c0030502 0x3e00183150886 0x11142278b411065))))) (q (q (q (q (w 0x1ff2008c0050fda 0x5600287ed1876 0x1d9200fc0fb095d 0x20d400f81431872) (w 0x20b41998011002a 0x22008c0070006 0x7e00880098ade 0x1ff2010c00704f1)) (q (w 0x8400287ed187a 0x1c00a4023800e 0x113c0018320802b 0x8c06682710b92) (w 0x143f68021062a 0x62010c003000e 0x20f43b2847d011a 0x8e0e5856f128e))) (q (q (w 0x3684033807f057d 0x1d9404680190016 0x3e401180cd1632 0x5b40ef81cb0ffa) (w 0x442b782d70042 0x1fb400a8835003e 0xccc0018007000a 0x2e01880078006)) (q (w 0x31a008c0030311 0x1c40a840158566 0x82c0ef401980da 0x3403e832b142a) (w 0xa3c00c871f0d06 0x440a8400d8006 0xa3c015800d0d4a 0x27043f8400d8006)))) (q (q (q (w 0x1437185390fc2 0x4600180090bd2 0x4200cc0090015 0x3544007401f802a) (w 0x191416383790666 0x14fc00f844f0bfe 0xc008817d0a02 0x1fd445d8c3c801f)) (q (w 0x14c00782e3002a 0x32007c0110bd2 0x88c477400d817a 0xccc41e847d04fe) (w 0x2004044800301f2 0xde429c814f0ed2 0x113c2b7817d133e 0xc008800f002a))) (q (q (w 0x6ec65e84de8023 0x6400780110006 0xde2003c00b000e 0xc15f400b8006) (w 0x460018314801f 0x14e200cc0030665 0xc0ef401f8006 0x8e00186328043)) (q (w 0x123a012c0030e75 0xc141402b8006 0xbe001828e805b 0x37a01bc0030d49) (w 0xc02a403d8006 0x10600180e4807f 0x9a001c0030149 0x203c40487f304c6)))))) (q (q (q (q (q (w 0x10e00280070026 0x1c3f182b30fe5 0xcc0144045800a 0x90c3e6803d0082) (w 0x1bfc0138019088a 0x10b4165802506ce 0xf744e681cd0226 0x1142ff87f301f2)) (q (w 0x4c40780431006 0x143f18b3f0022 0x960038809100a 0x1c01280311015) (w 0x10fc01a80f2804b 0x82013c0050026 0xba400d40219b02 0x14009843f004e))) (q (q (w 0x372c02881508027 0x20c6a5800f0462 0xb42e0802315ea 0xbcc55e81c5046e) (w 0x4633f80110032 0x4c0188211041a 0x9426c867f0c76 0xac0cd80108037)) (q (w 0x6c0098031102e 0x19fc0e14011804a 0x6c24d80208037 0x4c33f8031106a) (w 0x460358011004a 0xe6440140098012 0x2409c880b00a6 0x143f187f301f2)))) (q (q (q (w 0xab2009c011000e 0xd1400287e102fe 0x32ca00dc013000a 0x17e200ac749002a) (w 0x2e213867d0016 0xe62010c0050fda 0x2aa012c7fd01f2 0x9fc50e831f0a7a)) (q (w 0x543fe80f91476 0x4c00d80090042 0x9d43fc4027800a 0x114c1fb402982f6) (w 0x600080d719f6 0x132c237808f0105 0xf40078db5007e 0xd9401d8151006e))) (q (q (w 0x323413e82430002 0x252423e80190052 0x15bc1048301085a 0x3e41ee88210bfe) (w 0x2401080150ffa 0x205c00280130022 0x8c01382c70036 0x6c0128817098e)) (q (w 0x4c00580110012 0x3e01c87ec8003 0x4e407801d1015 0x14040c9853d198d) (w 0x3e4004881702fa 0x4c00b88350ffa 0x1c008856f0002 0x14407f4009800a))))) (q (q (w 0x3401789e30f72 0x15a006c0110ade 0x340e8813f1b6a 0xc0ba897b0936) (w 0x1ff407c800f106a 0x40098009002e 0x1400380110ade 0x1c00f880e8007)) (q (w 0xa000c0030002 0x10016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h107 h114 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4132 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),Z2156,(R u57 Z3111 57)⟩,⟨(R u78 Z291 78),(R u96 Z1431 96),Z2385,Z3311⟩,⟨(R u12 Z566 12),(R u101 (R u65 Z1692 65) 101),Z2654,Z3666⟩,⟨(R u27 Z953 27),(R u101 Z1940 101),(R (R Z2884 u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1201,(R u100 Z2260 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z376 u136 136),Z1507,(R Z2429 u107 107),Z3445⟩,⟨(R u79 Z660 79),Z1782,Z2768,Z3753⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1995 101),(R u57 Z2923 57),Z4033⟩⟩,⟨⟨(R u1 Z92 1),Z1231,(R u101 Z2320 101),Z3231⟩,⟨(R Z429 u137 137),Z1544,(R Z2487 u80 80),Z3503⟩,⟨(R u79 Z776 79),(R (R u100 Z1865 100) u116 116),Z2812,Z3822⟩,⟨(R u85 Z1060 85),(R u100 Z2043 100),(R u121 Z2939 121),(R Z4084 u107 107)⟩⟩,⟨⟨(R u12 Z146 12),Z1322,Z2361,Z3295⟩,⟨(R u78 Z492 78),(R u96 Z1639 96),Z2604,Z3611⟩,⟨(R Z908 u50 50),(R u101 Z1896 101),Z2849,Z3913⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R u121 Z2982 121),(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),Z2165,(R u121 Z3132 121)⟩,⟨(R u79 Z331 79),(R (R Z1444 u76 76) u91 91),Z2394,Z3321⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1712,(R (R Z2671 u36 36) u50 50),Z3690⟩,⟨Z968,(R u37 Z1959 37),Z2889,Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4160,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R (R Z2272 u76 76) u107 107),Z3198⟩,⟨Z383,(R u96 Z1527 96),Z2444,Z3470⟩,⟨(R u78 Z717 78),(R u100 Z1797 100),(R u114 Z2790 114),Z3757⟩,⟨Z1020,(R u101 Z1999 101),(R u57 Z2927 57),(R Z4040 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R u27 Z1566 27),(R u114 Z2574 114),Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1869 100) u116 116),Z2823,Z3854⟩,⟨(R u85 Z1065 85),(R u100 Z2048 100),(R u121 Z2943 121),Z4090⟩⟩,⟨⟨(R Z164 u36 36),Z1335,Z2367,(R u96 Z3299 96)⟩,⟨(R u78 Z504 78),(R u96 Z1647 96),(R (R Z2616 u59 59) u179 179),Z3633⟩,⟨(R u114 Z924 114),Z1905,Z2855,Z3917⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3052,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),Z2169,(R u121 Z3144 121)⟩,⟨(R u79 Z343 79),(R u21 Z1456 21),(R Z2408 u15 15),Z3327⟩,⟨Z618,(R u114 (R u100 Z1750 100) 114),(R u37 (R u21 Z2719 21) 37),Z3701⟩,⟨(R Z983 u91 91),(R u37 Z1970 37),Z2900,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1219 96),(R u37 Z2284 37),Z3206⟩,⟨(R Z401 u80 80),(R u78 Z1536 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3475⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1817 u107 107),Z2794,Z3774⟩,⟨(R Z1039 u116 116),Z2019,(R u121 Z2931 121),Z4045⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1271 121),Z2343,Z3260⟩,⟨(R u12 Z463 12),(R u96 Z1583 96),(R (R u114 Z2590 114) u116 116),Z3545⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2830,Z3900⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,(R u121 (R u114 Z2974 114) 121),Z4095⟩⟩,⟨⟨(R u100 Z180 100),Z1339,(R u78 Z2371 78),(R u96 Z3303 96)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u96 (R Z1655 u80 80) 96),Z2639,Z3644⟩,⟨(R u114 Z929 114),(R u37 Z1910 37),Z2860,Z3992⟩,⟨Z1128,Z2124,(R Z3099 u116 116),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨Z353,(R u85 Z1490 85),(R u79 Z2417 79),Z3372⟩,⟨(R u79 (R u78 Z645 78) 79),(R u114 Z1755 114),(R u101 (R u85 Z2745 85) 101),Z3746⟩,⟨Z993,(R u101 Z1985 101),(R Z2908 u116 116),Z4029⟩⟩,⟨⟨Z87,(R u96 Z1225 96),(R u101 Z2304 101),Z3210⟩,⟨(R Z405 u80 80),(R u96 (R u78 Z1540 78) 96),(R Z2483 u80 80),Z3496⟩,⟨(R (R u79 Z771 79) u80 80),(R u100 Z1853 100),(R u114 Z2798 114),Z3816⟩,⟨(R u21 Z1046 21),Z2031,(R u121 Z2935 121),Z4049⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3291⟩,⟨(R u12 Z475 12),(R u79 Z1595 79),Z2594,Z3603⟩,⟨Z894,(R u101 Z1890 101),Z2839,(R Z3908 u107 107)⟩,⟨(R u21 Z1080 21),Z2061,(R u121 Z2978 121),Z4099⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3307⟩,⟨(R u27 (R u12 Z522 12) 27),(R u37 (R u1 Z1666 1) 37),(R Z2644 u116 116),Z3651⟩,⟨Z943,(R u101 Z1934 101),Z2875,Z4000⟩,⟨(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3103 u116 116),(R Z4128 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),Z2159,(R u57 Z3112 57)⟩,⟨(R Z296 u69 69),(R u96 Z1433 96),Z2387,Z3317⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1698 65) 101),Z2656,Z3668⟩,⟨(R u27 Z954 27),(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4157,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1203 u32 32),Z2261,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),Z1518,Z2435,Z3447⟩,⟨(R u78 Z704 78),Z1785,Z2773,Z3754⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1996 101),(R u57 Z2924 57),Z4036⟩⟩,⟨⟨(R u1 Z100 1),Z1235,Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),Z2488,Z3505⟩,⟨(R u12 Z795 12),(R u100 Z1866 100),Z2813,Z3823⟩,⟨(R u85 Z1061 85),(R u100 Z2044 100),(R u121 Z2940 121),Z4085⟩⟩,⟨⟨(R u12 Z149 12),Z1325,(R u78 Z2362 78),Z3296⟩,⟨Z495,(R u96 Z1641 96),Z2610,Z3612⟩,⟨Z920,(R u101 Z1898 101),Z2850,Z3914⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u121 Z3026 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),Z2166,(R u121 Z3137 121)⟩,⟨Z333,Z1447,Z2399,Z3322⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1730,Z2700,Z3691⟩,⟨Z969,(R u37 Z1960 37),Z2893,Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1216 96),Z2276,Z3199⟩,⟨Z386,(R u96 (R u78 Z1529 78) 96),Z2450,Z3471⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1798 100),(R u114 Z2791 114),Z3765⟩,⟨Z1026,(R u101 Z2000 101),(R u57 Z2928 57),Z4041⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1248 27) 57),Z2335,Z3245⟩,⟨(R u65 Z450 65),(R u27 Z1571 27),(R u114 Z2586 114),Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1870 100) u116 116),Z2824,Z3866⟩,⟨(R u85 Z1066 85),(R u100 Z2049 100),(R u121 Z2944 121),Z4092⟩⟩,⟨⟨Z173,Z1336,(R u78 Z2368 78),(R u96 Z3300 96)⟩,⟨Z505,(R u96 Z1650 96),(R (R Z2618 u59 59) u179 179),Z3635⟩,⟨(R u114 Z925 114),(R u37 Z1906 37),Z2856,Z3982⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3084,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),Z2181,(R u121 Z3150 121)⟩,⟨(R u79 Z344 79),(R u21 Z1461 21),Z2411,Z3328⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u114 (R u100 Z1752 100) 114),(R u37 (R u21 Z2720 21) 37),Z3703⟩,⟨(R Z988 u91 91),(R u37 Z1972 37),Z2901,Z4025⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4165,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,(R u37 Z2287 37),Z3207⟩,⟨Z402,(R u96 Z1537 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1846 100),Z2795,Z3794⟩,⟨(R Z1040 u116 116),Z2020,(R u121 Z2932 121),Z4046⟩⟩,⟨⟨(R u65 Z126 65),Z1288,Z2346,Z3261⟩,⟨Z469,(R u96 (R u79 Z1587 79) 96),(R (R u114 Z2591 114) u116 116),Z3546⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1885 37),Z2832,Z3901⟩,⟨Z1076,(R u100 Z2054 100),(R u121 Z2975 121),Z4096⟩⟩,⟨⟨(R u100 Z183 100),Z1340,Z2372,Z3304⟩,⟨(R u12 Z516 12),(R u96 (R Z1656 u80 80) 96),(R Z2641 u116 116),Z3645⟩,⟨Z930,(R u37 Z1911 37),Z2862,Z3996⟩,⟨Z1129,Z2135,(R Z3100 u116 116),(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,Z1189,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3167⟩,⟨Z370,(R u85 Z1493 85),(R u79 Z2418 79),Z3376⟩,⟨(R u79 (R u78 Z647 78) 79),Z1756,(R u101 (R u85 Z2746 85) 101),Z3747⟩,⟨Z995,(R u101 Z1986 101),Z2909,Z4030⟩⟩,⟨⟨Z88,(R u96 Z1226 96),(R u101 Z2310 101),Z3211⟩,⟨Z406,(R u96 Z1541 96),(R Z2484 u80 80),Z3498⟩,⟨(R (R u79 Z773 79) u80 80),(R u100 Z1855 100),Z2803,Z3817⟩,⟨(R u21 Z1050 21),(R Z2033 u36 36),(R u121 Z2936 121),Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2356,Z3292⟩,⟨Z479,(R u79 Z1599 79),Z2598,Z3608⟩,⟨Z895,(R u101 Z1891 101),Z2840,Z3909⟩,⟨(R u21 Z1081 21),Z2064,(R u121 Z2979 121),Z4100⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2376,(R u96 Z3308 96)⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1672 1) 37),(R Z2645 u116 116),Z3661⟩,⟨(R u27 Z944 27),(R u101 Z1936 101),(R (R Z2880 u64 64) u184 184),Z4004⟩,⟨(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3104 u116 116),(R Z4129 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1154 u151 151),Z2162,(R u57 Z3117 57)⟩,⟨Z300,Z1435,Z2388,Z3318⟩,⟨(R u12 Z570 12),(R u101 (R u65 Z1703 65) 101),Z2665,Z3670⟩,⟨(R u27 Z956 27),Z1957,Z2887,Z4014⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1204 u32 32),(R u100 Z2263 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z378 u136 136),(R (R Z1521 u14 14) u32 32),Z2437,Z3449⟩,⟨(R u78 Z706 78),(R Z1787 u36 36),(R Z2776 u50 50),Z3755⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1997 101),(R u57 Z2925 57),Z4037⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1239 27) 57),Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R u78 Z1546 78),(R Z2511 u50 50),Z3517⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R u100 Z1867 100) u116 116),Z2814,Z3824⟩,⟨(R u85 Z1062 85),Z2045,(R u121 Z2941 121),Z4086⟩⟩,⟨⟨(R u12 Z155 12),Z1328,(R u78 Z2365 78),(R u96 Z3297 96)⟩,⟨(R u78 Z502 78),(R u96 Z1643 96),Z2613,Z3613⟩,⟨(R u114 Z922 114),(R u101 Z1901 101),Z2851,Z3915⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3027 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),Z2167,(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),(R u21 Z1449 21),(R Z2404 u15 15),Z3323⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1735 u36 36) u50 50),(R u37 (R u21 Z2710 21) 37),Z3696⟩,⟨Z972,(R u37 Z1961 37),Z2894,Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1217 96),(R u37 Z2278 37),Z3204⟩,⟨Z391,(R u96 Z1530 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3472⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1801 100),(R u114 Z2792 114),Z3769⟩,⟨(R Z1037 u116 116),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1251 27) 57),Z2340,Z3258⟩,⟨Z459,(R (R Z1577 u15 15) u32 32),(R (R u114 Z2588 114) u116 116),Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2826,Z3868⟩,⟨(R u85 Z1068 85),(R u100 Z2050 100),(R u121 Z2945 121),Z4093⟩⟩,⟨⟨(R u100 Z174 100),Z1337,Z2369,Z3301⟩,⟨(R Z509 u76 76),(R u96 (R Z1653 u80 80) 96),(R (R Z2619 u59 59) u179 179),Z3639⟩,⟨(R u114 Z927 114),(R u37 Z1907 37),Z2858,Z3984⟩,⟨(R u85 Z1111 85),(R Z2112 u107 107),Z3085,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),Z2188,Z3155⟩,⟨(R u79 Z346 79),(R Z1470 u157 157),(R u79 Z2412 79),Z3351⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101),Z3742⟩,⟨Z989,(R u37 Z1973 37),(R Z2906 u116 116),Z4027⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4166,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1222 96),(R u37 Z2290 37),Z3208⟩,⟨(R Z403 u80 80),(R u96 (R u78 Z1538 78) 96),Z2464,Z3491⟩,⟨(R u79 Z762 79),(R u100 Z1848 100),(R u114 Z2796 114),Z3795⟩,⟨(R Z1041 u116 116),Z2021,(R u121 Z2933 121),Z4047⟩⟩,⟨⟨(R u65 Z127 65),Z1305,(R Z2351 u14 14),Z3262⟩,⟨(R u12 Z473 12),(R u96 Z1588 96),(R u114 Z2592 114),Z3548⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z2837,Z3905⟩,⟨(R u21 Z1077 21),(R u100 Z2055 100),(R u121 Z2976 121),Z4097⟩⟩,⟨⟨(R u100 Z186 100),(R u27 Z1352 27),(R u78 Z2373 78),(R u96 Z3305 96)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u96 (R Z1657 u80 80) 96),(R Z2642 u116 116),Z3647⟩,⟨Z936,(R u37 Z1913 37),Z2863,(R Z3997 u107 107)⟩,⟨(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3101,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1192,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3168⟩,⟨Z371,Z1496,(R u79 Z2424 79),Z3388⟩,⟨(R u79 (R u78 Z648 78) 79),(R u114 Z1758 114),Z2753,Z3749⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1987 101),(R Z2910 u116 116),Z4031⟩⟩,⟨⟨(R u1 Z90 1),Z1227,(R u101 Z2311 101),Z3225⟩,⟨(R u1 Z408 1),(R u96 (R u78 Z1542 78) 96),(R Z2485 u80 80),Z3500⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1859 100),Z2806,Z3820⟩,⟨(R u21 Z1057 21),(R Z2034 u36 36),(R u121 Z2937 121),Z4082⟩⟩,⟨⟨Z139,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2358,Z3293⟩,⟨(R Z484 u14 14),(R u96 Z1634 96),Z2600,Z3609⟩,⟨Z897,(R u101 Z1892 101),Z2841,Z3911⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R u121 (R u114 Z2980 114) 121),Z4101⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2382,(R u96 Z3309 96)⟩,⟨(R u27 Z532 27),(R u37 (R u1 Z1677 1) 37),Z2646,Z3663⟩,⟨(R u27 Z945 27),(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184),Z4007⟩,⟨(R u21 Z1141 21),Z2152,Z3105,(R Z4130 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),Z2164,(R u57 Z3118 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 Z1438 96),Z2390,Z3319⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1704 65) 101),(R (R Z2670 u36 36) u50 50),Z3689⟩,⟨Z959,Z1958,Z2888,Z4016⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1213 96),(R u100 Z2266 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z379 u136 136),(R (R Z1524 u14 14) u32 32),Z2439,Z3469⟩,⟨(R u78 Z714 78),(R Z1788 u36 36),(R Z2778 u50 50),Z3756⟩,⟨Z1017,(R u101 Z1998 101),(R u57 Z2926 57),Z4039⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1553,(R u121 (R u114 Z2516 114) 121),Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1868 100) u116 116),Z2815,Z3825⟩,⟨(R u85 Z1064 85),Z2047,(R u121 Z2942 121),Z4089⟩⟩,⟨⟨(R u12 Z158 12),Z1331,Z2366,Z3298⟩,⟨(R u78 Z503 78),(R u96 Z1645 96),(R (R Z2615 u59 59) u179 179),Z3632⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z2852,Z3916⟩,⟨(R u85 Z1107 85),Z2086,(R u121 Z3036 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),Z2168,(R u121 Z3143 121)⟩,⟨(R u79 Z335 79),(R u21 Z1452 21),(R Z2406 u15 15),Z3325⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37),Z3697⟩,⟨Z981,(R u37 Z1969 37),Z2899,Z4023⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,(R u37 Z2281 37),Z3205⟩,⟨(R Z400 u80 80),Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3473⟩,⟨(R (R u78 Z720 78) u80 80),Z1810,Z2793,Z3773⟩,⟨(R Z1038 u116 116),Z2011,(R u121 Z2930 121),Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),Z2341,Z3259⟩,⟨(R u12 Z462 12),(R u96 (R u79 Z1582 79) 96),(R (R u114 Z2589 114) u116 116),Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),Z2829,Z3899⟩,⟨(R u85 Z1073 85),Z2051,(R u121 Z2973 121),Z4094⟩⟩,⟨⟨(R u100 Z177 100),Z1338,(R u78 Z2370 78),Z3302⟩,⟨Z512,(R u96 Z1654 96),Z2636,Z3641⟩,⟨(R u114 Z928 114),(R u37 Z1908 37),Z2859,Z3991⟩,⟨(R u85 Z1112 85),Z2117,Z3088,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨(R Z349 u69 69),(R u85 Z1475 85),Z2416,Z3359⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u114 (R u100 Z1754 100) 114),(R u101 (R u85 Z2742 85) 101),Z3745⟩,⟨Z992,(R u37 Z1974 37),(R Z2907 u116 116),Z4028⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4167,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1223 96),(R Z2299 u173 173),Z3209⟩,⟨(R Z404 u80 80),(R u96 Z1539 96),Z2482,Z3495⟩,⟨(R u79 Z763 79),(R u100 Z1849 100),(R u114 Z2797 114),Z3810⟩,⟨(R u21 Z1044 21),Z2025,(R u121 Z2934 121),Z4048⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3263⟩,⟨(R u12 Z474 12),(R u96 (R u79 Z1589 79) 96),(R (R u114 Z2593 114) u116 116),Z3598⟩,⟨Z883,(R u101 Z1889 101),Z2838,Z3907⟩,⟨(R u21 Z1078 21),(R u100 Z2056 100),(R u121 (R u114 Z2977 114) 121),Z4098⟩⟩,⟨⟨Z247,(R u27 Z1358 27),(R u78 Z2374 78),(R u96 Z3306 96)⟩,⟨(R u12 Z521 12),(R u96 (R Z1658 u80 80) 96),(R Z2643 u116 116),Z3649⟩,⟨(R u27 Z941 27),(R u101 Z1933 101),Z2869,(R Z3998 u107 107)⟩,⟨(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3102 u116 116),(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1195,(R (R Z2196 u59 59) u171 171),Z3178⟩,⟨(R Z375 u136 136),Z1500,(R u79 Z2428 79),Z3417⟩,⟨(R u78 Z650 78),Z1765,Z2767,Z3752⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1988 101),(R Z2911 u116 116),Z4032⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1228 96),(R u101 Z2317 101),Z3227⟩,⟨(R u1 Z415 1),(R u78 Z1543 78),(R Z2486 u80 80),Z3501⟩,⟨(R (R u79 Z775 79) u80 80),(R u100 Z1862 100),Z2811,Z3821⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2042 100),(R u121 Z2938 121),(R Z4083 u107 107)⟩⟩,⟨⟨Z141,Z1316,(R u78 Z2359 78),(R u96 Z3294 96)⟩,⟨(R u78 Z491 78),(R u96 Z1637 96),Z2601,Z3610⟩,⟨(R Z906 u50 50),(R u101 Z1894 101),Z2842,Z3912⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R u121 (R u114 Z2981 114) 121),Z4102⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2383,(R u96 Z3310 96)⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),(R u37 (R u1 Z1678 1) 37),Z2652,Z3665⟩,⟨Z946,(R u101 Z1939 101),(R (R Z2883 u64 64) u184 184),Z4008⟩,⟨(R u21 Z1142 21),Z2155,(R u57 Z3106 57),(R Z4131 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
