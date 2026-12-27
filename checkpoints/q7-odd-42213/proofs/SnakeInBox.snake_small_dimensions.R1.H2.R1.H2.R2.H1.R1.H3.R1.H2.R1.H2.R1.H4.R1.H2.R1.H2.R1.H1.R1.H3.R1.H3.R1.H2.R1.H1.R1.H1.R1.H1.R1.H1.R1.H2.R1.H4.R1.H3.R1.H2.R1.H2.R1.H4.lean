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
private def s2596469 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055115281) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 918828891648401540) (lf 12685107381) (lf 53332622934048) (lf 3260747)) (node (lf 1532059) (lf 15503777927) (lf 62129856897103) (lf 11274838056)) (node (lf 1384489) (lf 62128917192783) (lf 16980582645) (lf 16912449643))) (node (node (lf 2483134469) (lf 11879653521) (lf 68725987057741) (lf 3162371)) (node (lf 114908697059465) (lf 1432213954964701230) (lf 134155586797732) (lf 3342691)) (node (lf 12819030159) (lf 745551) (lf 9372026984762366017742) (lf 12080472116)) (node (lf 483375) (lf 132505178579089) (lf 2039929) (lf 483375))) (node (node (lf 4764803079) (lf 32988906012708) (lf 139103053717709) (lf 3178789)) (node (lf 3556941843) (lf 17248493745) (lf 1108016365720617126) (lf 116557896908816)) (node (lf 1466531) (lf 6241755205) (lf 508966138500743216) (lf 16107724912)) (node (lf 7315234853) (lf 51132995510293) (lf 17114833147) (lf 7315234853))) (node (node (lf 1140924421) (lf 12416622761) (lf 140202833862863) (lf 3244349)) (node (lf 1237015) (lf 1613893) (lf 68727060930637) (lf 14228414548)) (node (lf 1368103) (lf 6375989319) (lf 2023669) (lf 15033262176)) (node (lf 3154436111) (lf 999917878626533526) (lf 9445872513899808129212) (lf 3154436111)))) (node (node (node (lf 1335429) (lf 11216124826914795126824) (lf 14967087323) (lf 17249067257)) (node (lf 11745239183) (lf 12685058221) (lf 9445746397716005191888) (lf 3211601)) (node (lf 10403094669) (lf 14564253893) (lf 69826438291535) (lf 126455112319016)) (node (lf 26940786663433) (lf 53331750395921) (lf 2072821) (lf 136355548954736))) (node (node (lf 10000343173) (lf 8855234388183685070992) (lf 123709890978005) (lf 3252619)) (node (lf 936845489248256140) (lf 17114325167) (lf 61029942616103) (lf 3211631)) (node (lf 122058542629014) (lf 1794253) (lf 9372022478413690945710) (lf 138550545711156)) (node (lf 1417379) (lf 8855446076609906966672) (lf 1153058410315284696) (lf 1417379))) (node (node (lf 10134560903) (lf 6936804533563976614036) (lf 9298167940976811344076) (lf 3211559)) (node (lf 5704425477) (lf 140750240579760) (lf 66527500754985) (lf 131951059927056)) (node (lf 29139809902597) (lf 14832771277) (lf 1153054011731837104) (lf 16913031292)) (node (lf 15906250925) (lf 50583239688212) (lf 17114816699) (lf 15906250925))) (node (node (lf 92918464454791) (lf 1531963) (lf 1827035) (lf 3350935)) (node (lf 1237127) (lf 1745093) (lf 13429788191944845393964) (lf 1925155)) (node (lf 6912548903) (lf 7449731087) (lf 2007219) (lf 138553498501216)) (node (lf 4058562945784431820814) (lf 1108007568218308758) (lf 69827243663455) (lf 4058562945784431820814)))) (node (node (node (lf 1597575) (lf 11879702673) (lf 14967070875) (lf 17249050873)) (node (lf 13892968591) (lf 16980091053) (lf 1153045214564909264) (lf 3277139)) (node (lf 14832607387) (lf 118761216065732) (lf 132507192058063) (lf 136350717116456)) (node (lf 468400752277372936) (lf 15101206735) (lf 2007221) (lf 139654620758136))) (node (node (lf 11074117765) (lf 3557187603) (lf 14832853205) (lf 3350935)) (node (lf 1543675923) (lf 12819341497) (lf 468430992672604198) (lf 3187075)) (node (lf 158336117121040) (lf 1925327) (lf 62129856946225) (lf 15033172035)) (node (lf 1532079) (lf 12470404363979179180050) (lf 1153058410315055288) (lf 1532079))) (node (node (lf 13355835527) (lf 9002857884217955877012) (lf 1576312652513886286) (lf 3244331)) (node (lf 12147925139) (lf 565315) (lf 909419) (lf 11274616867)) (node (lf 95119098552453) (lf 15906611405) (lf 1153054011597390000) (lf 126458065109076)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 68726792364093) (lf 15906349229))) (node (node (lf 9731907717) (lf 4501284810151336230938) (lf 2089183) (lf 3162439)) (node (lf 2214764553) (lf 14295801989) (lf 139104396091597) (lf 16107462768)) (node (lf 6912532487) (lf 14966972615) (lf 2023603) (lf 131956831289446)) (node (lf 11745419407) (lf 1843417) (lf 69827176546366) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 68725987057755) (lf 17249018097)) (node (lf 2951695233922430500872) (lf 16980091053) (lf 1892579) (lf 3318163)) (node (lf 120958896783508) (lf 118761216065672) (lf 132507191861423) (lf 13087703092)) (node (lf 792726454291169416) (lf 15101206733) (lf 2040055) (lf 792726454291169416))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 15101305045) (lf 3244315)) (node (lf 10403094675) (lf 17248542897) (lf 1108016365720846534) (lf 92368640737296)) (node (lf 417827) (lf 1679437) (lf 508967238281003088) (lf 1925187)) (node (lf 3288703013) (lf 1794259) (lf 8389615707) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 4161159206) (lf 15101321435) (lf 3178801)) (node (lf 14295408773) (lf 1614019) (lf 1958123) (lf 1597475)) (node (lf 11342749829) (lf 1695823) (lf 811091) (lf 136353669906516)) (node (lf 3288719399) (lf 14564253847) (lf 68726725247036) (lf 3288719399))) (node (node (lf 9731940485) (lf 68723570860085) (lf 53332690051105) (lf 3342663)) (node (lf 2147647496) (lf 15503843527) (lf 139104127393965) (lf 16912769148)) (node (lf 127004935774343) (lf 14966972559) (lf 1859795) (lf 16107044971)) (node (lf 16040452239) (lf 16711885013) (lf 9445881521099734106334) (lf 16040452239))))) (node (node (node (node (lf 155653) (lf 62125695672361) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 1216014783430647814) (lf 1548475) (lf 53332622835744) (lf 3293515)) (node (lf 1794203) (lf 13893165191) (lf 62129856897071) (lf 13087604776)) (node (lf 26940786663461) (lf 53331750412305) (lf 2040053) (lf 16913358972))) (node (node (lf 2483200005) (lf 16174686377) (lf 68725718556749) (lf 3187075)) (node (lf 114910844559503) (lf 1564859) (lf 1099008066618687652) (lf 3178861)) (node (lf 14966841487) (lf 12175328519692063703106) (lf 9372026984762366017710) (lf 15772057652)) (node (lf 483363) (lf 16175079633) (lf 141303956299961) (lf 483363))) (node (node (lf 2617434119) (lf 32988906012692) (lf 14832804045) (lf 3227941)) (node (lf 5704425491) (lf 104466222612656) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 1859747) (lf 7315497029) (lf 141303419363537) (lf 16643981379)) (node (lf 7315365933) (lf 50583239802948) (lf 16980599003) (lf 7315365933))) (node (node (lf 2751537157) (lf 16711622837) (lf 15101321423) (lf 3277117)) (node (lf 188435) (lf 1459208065340948484) (lf 68727060930605) (lf 15033720928)) (node (lf 3154452519) (lf 7449731143) (lf 2056437) (lf 15772418144)) (node (lf 7449468967) (lf 1108007568621060246) (lf 9335178535360133824700) (lf 7449468967)))) (node (node (node (lf 1597573) (lf 11216124826914795126800) (lf 14832853203) (lf 141304358904033)) (node (lf 13892722831) (lf 1548469) (lf 1013431976714764496) (lf 3342673)) (node (lf 14832328853) (lf 14564335815) (lf 69826438291503) (lf 11275165736)) (node (lf 216195324652584968) (lf 62128917192721) (lf 16980549845) (lf 138554572243056))) (node (node (lf 11074084997) (lf 1466419) (lf 139103322218715) (lf 3260675)) (node (lf 936845489248256136) (lf 2089151) (lf 61029808365607) (lf 3285391)) (node (lf 122058542629006) (lf 1925325) (lf 1974385) (lf 139650057355316)) (node (lf 1532077) (lf 1728595) (lf 1153058410315284664) (lf 1532077))) (node (node (lf 11208302727) (lf 9002857885867424759972) (lf 1826911) (lf 3227943)) (node (lf 5704687637) (lf 140750240546992) (lf 66528037642281) (lf 136349106503696)) (node (lf 10773096719422698307588) (lf 15906513101) (lf 1085498367919390896) (lf 17046683715)) (node (lf 12684992677) (lf 121510330671253) (lf 16846119099) (lf 12684992677))) (node (node (lf 9731907719) (lf 4228358203) (lf 17114587355) (lf 3178821)) (node (lf 2214780949) (lf 14295801989) (lf 16980517101) (lf 1335403)) (node (lf 56627600613383) (lf 14027448519) (lf 2056439) (lf 139653010145376)) (node (lf 11879702695) (lf 15101272277) (lf 69827243663423) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 16174686383) (lf 9224371956933029675162) (lf 141304224686305)) (node (lf 927837190414786694) (lf 2072765) (lf 1153045214430691536) (lf 3178845)) (node (lf 14832279693) (lf 972891882010476680) (lf 132507192058031) (lf 138549740404776)) (node (lf 468400752277356552) (lf 16174948559) (lf 16443416757) (lf 139654889193596))) (node (node (lf 11074183301) (lf 483379) (lf 16980353243) (lf 3178761)) (node (lf 1812111379) (lf 12819341489) (lf 495453140528185382) (lf 3219847)) (node (lf 1335331) (lf 1794243) (lf 62129856716849) (lf 15033983072)) (node (lf 1925295) (lf 1745107) (lf 1153058410180837560) (lf 1925295))) (node (node (lf 11208417415) (lf 9002857885867424645268) (lf 1576329145188302926) (lf 3260715)) (node (lf 14295408787) (lf 581699) (lf 876643) (lf 11275624488)) (node (lf 11611218085) (lf 14832738445) (lf 1007715) (lf 14227955796)) (node (lf 15906218125) (lf 9002984002601856041108) (lf 68727664902236) (lf 15906218125))) (node (node (lf 11342520453) (lf 12819341499) (lf 17114587343) (lf 3211591)) (node (lf 2147663892) (lf 1630279) (lf 139104396091565) (lf 16643981347)) (node (lf 88859811084653856798556166) (lf 16040714439) (lf 2056419) (lf 136354877866086)) (node (lf 16040452263) (lf 16711950553) (lf 69827176415294) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 132503030833321) (lf 68725718605909) (lf 17249018081)) (node (lf 2951695242168969052168) (lf 1564735) (lf 134156258132164) (lf 3162467)) (node (lf 120958896783500) (lf 118761216049288) (lf 140203773452495) (lf 116560312827956)) (node (lf 828759099802157192) (lf 16174948557) (lf 17114783975) (lf 828759099802157192))) (node (node (lf 1105927) (lf 12550824083) (lf 139103322218701) (lf 3293467)) (node (lf 10403111059) (lf 12685090993) (lf 1108016365720846502) (lf 98965710602256)) (node (lf 811043) (lf 5436448837) (lf 508967238281003056) (lf 1597547)) (node (lf 4094042157) (lf 1728659) (lf 8389615675) (lf 4094042157))) (node (node (lf 1122313) (lf 4161159190) (lf 15101321423) (lf 3211569)) (node (lf 14295670933) (lf 1630403) (lf 1925347) (lf 1335363)) (node (lf 12148121765) (lf 5436465223) (lf 811059) (lf 138552693194836)) (node (lf 4228259887) (lf 16577667223) (lf 9445872513900345131228) (lf 4228259887))) (node (node (lf 11611021453) (lf 68723570810925) (lf 53332689952801) (lf 3162443)) (node (lf 155035032051730) (lf 13893165191) (lf 9298240007368015970476) (lf 17046683683)) (node (lf 127005338427527) (lf 16040714383) (lf 1859763) (lf 16108052592)) (node (lf 8781505959783715618958) (lf 16711950553) (lf 9445881521099734106302) (lf 8781505959783715618958))))) (node (node (node (node (lf 286727) (lf 62125695639569) (lf 8255168603) (lf 141304359002353)) (node (lf 9731956871) (lf 16980091067) (lf 53332488618016) (lf 3342667)) (node (lf 14698111123) (lf 15503777927) (lf 69826572574799) (lf 116559507521576)) (node (lf 22542605918217) (lf 62127843434513) (lf 16712114389) (lf 17046683755))) (node (node (lf 4630683653) (lf 132503030800529) (lf 12839366271999406669900) (lf 3195139)) (node (lf 792713258540826760) (lf 17114325179) (lf 134156257886372) (lf 3309933)) (node (lf 104463940632718) (lf 1695949) (lf 8855513644349823500462) (lf 131953475846196)) (node (lf 10994736881380318609442) (lf 15101206673) (lf 141303956283577) (lf 10994736881380318609442))) (node (node (lf 4764917767) (lf 29140413874196) (lf 16980353237) (lf 3309861)) (node (lf 46732801122323) (lf 1153025970829459632) (lf 66528037642343) (lf 126453501706256)) (node (lf 1351717) (lf 7315628109) (lf 141303419347153) (lf 16644595832)) (node (lf 11879686309) (lf 50583239802900) (lf 16980598971) (lf 11879686309))) (node (node (lf 2751602697) (lf 16711622825) (lf 17114603743) (lf 3277119)) (node (lf 188423) (lf 14295867589) (lf 62129722466349) (lf 15435874339)) (node (lf 56628003282983) (lf 7449862223) (lf 2007267) (lf 131956428636256)) (node (lf 4228243471) (lf 1108004269683425430) (lf 9445872510601273245884) (lf 4228243471)))) (node (node (node (lf 1204359) (lf 11879702697) (lf 16846135515) (lf 17249067249)) (node (lf 11745222791) (lf 16980091061) (lf 1153045214564942040) (lf 3162451)) (node (lf 12684845197) (lf 14564335813) (lf 110620845065368920025317422) (lf 15771959336)) (node (lf 468400752277372964) (lf 12396644407632502292496) (lf 16980549813) (lf 139654083887216))) (node (node (lf 13221568645) (lf 434227) (lf 15101305051) (lf 3293443)) (node (lf 936845489248239752) (lf 17114325179) (lf 495453140528414790) (lf 3342703)) (node (lf 122058542596238) (lf 1695939) (lf 62129856946281) (lf 14227767363)) (node (lf 1925293) (lf 6107603027) (lf 9445854497302812229816) (lf 1925293))) (node (node (lf 13355786375) (lf 9002857885867424759956) (lf 69825498701915) (lf 3162411)) (node (lf 46732801122309) (lf 140750106329264) (lf 1925227) (lf 138548129792016)) (node (lf 10773132750418740527108) (lf 14027432077) (lf 9445818464107209818288) (lf 17047249022)) (node (lf 11611185293) (lf 9003002018649834406084) (lf 2072701) (lf 11611185293))) (node (node (lf 11342520455) (lf 4094124083) (lf 17114587343) (lf 3227973)) (node (lf 1543675913) (lf 1613957) (lf 16175177933) (lf 1925283)) (node (lf 3154436103) (lf 14966989007) (lf 2023651) (lf 15435915366)) (node (lf 16040468655) (lf 1777877) (lf 69826438225983) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 1810525) (lf 17249050865)) (node (lf 1187857) (lf 12685058221) (lf 1859683) (lf 3277149)) (node (lf 103364428988556) (lf 114362498449544) (lf 140203907735759) (lf 139649252048936)) (node (lf 101716705222821) (lf 14027448465) (lf 17114800375) (lf 101716705222821))) (node (node (lf 13221666949) (lf 417811) (lf 123709890928845) (lf 3293455)) (node (lf 5570224147) (lf 12819308721) (lf 131407143526599) (lf 9663963152)) (node (lf 303139) (lf 1925339) (lf 62129722695761) (lf 15435874371)) (node (lf 1053944579064430754) (lf 14698586323) (lf 2056315) (lf 1053944579064430754))) (node (node (lf 13355901063) (lf 4228276247) (lf 15101321435) (lf 3309867)) (node (lf 117110136283283) (lf 680003) (lf 1007723) (lf 12080021539)) (node (lf 99517145063557) (lf 15906480269) (lf 1007699) (lf 15772319828)) (node (lf 8707709976289488437388) (lf 9003002017000365523092) (lf 68727664902204) (lf 8707709976289488437388))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 1843297) (lf 3227975)) (node (lf 1476558856) (lf 1468216364241534982) (lf 16980484301) (lf 16644333688)) (node (lf 96218610196615) (lf 13893165199) (lf 2056403) (lf 138553901154406)) (node (lf 12819226767) (lf 2040025) (lf 69826371108926) (lf 12819226767)))) (node (node (node (lf 2483101701) (lf 11879686289) (lf 53332555767885) (lf 17248952545)) (node (lf 2951695242168969035784) (lf 8523341883) (lf 134156258132132) (lf 3228003)) (node (lf 120958896734348) (lf 647245) (lf 140203773452463) (lf 123157382692916)) (node (lf 368675) (lf 14027432081) (lf 2089207) (lf 368675))) (node (node (lf 1543577607) (lf 1482805) (lf 15101305037) (lf 3293473)) (node (lf 7748434236364146507923) (lf 17248526521) (lf 1071983720075411622) (lf 9664225296)) (node (lf 1351843) (lf 6241787981) (lf 508967238280806448) (lf 1925315)) (node (lf 7315267629) (lf 14698569875) (lf 8523833435) (lf 7315267629))) (node (node (lf 1140924423) (lf 3355754518) (lf 17114603743) (lf 3326257)) (node (lf 117110136283269) (lf 1728707) (lf 2056427) (lf 1597603)) (node (lf 12148056197) (lf 6376005711) (lf 679987) (lf 139652204838996)) (node (lf 7449485359) (lf 14967005383) (lf 9445872513900345131196) (lf 7449485359))) (node (node (lf 13758505101) (lf 1423171021246464044) (lf 53332555735073) (lf 3195211)) (node (lf 155037179535378) (lf 1892551) (lf 1957999) (lf 17046986878)) (node (lf 783718705347707014) (lf 8781650092566125265038) (lf 1728691) (lf 16643981419)) (node (lf 1450033) (lf 1794139) (lf 9445881521099733975230) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 11215841098488869093392) (lf 4501428942933745877018) (lf 17249067261)) (node (lf 113809185431687) (lf 16980091067) (lf 141302345474257) (lf 3178833)) (node (lf 12550627475) (lf 14027382981) (lf 69826572574767) (lf 123156577386536)) (node (lf 57727112241189) (lf 62128917192781) (lf 16712114357) (lf 17047576702))) (node (node (lf 4630814725) (lf 16174686353) (lf 12839492372788973043788) (lf 3227907)) (node (lf 936828446616682632) (lf 1564847) (lf 1892455) (lf 3342701)) (node (lf 122056126677134) (lf 1679555) (lf 9372026984762365821102) (lf 136351522422836)) (node (lf 1433773) (lf 16174948497) (lf 141303956054201) (lf 1433773))) (node (node (lf 4765048839) (lf 32988905898004) (lf 16980353229) (lf 3162407)) (node (lf 3556941829) (lf 140750240579768) (lf 62129454243881) (lf 15771762704)) (node (lf 29140078370853) (lf 14027432133) (lf 1153054011731837136) (lf 16912449603)) (node (lf 12685025453) (lf 46734747664404) (lf 17114816731) (lf 12685025453))) (node (node (lf 9740061023700435124228) (lf 136351858458792) (lf 17114587355) (lf 3326271)) (node (lf 1237139) (lf 1679557) (lf 13429734148749316948012) (lf 15436374118)) (node (lf 2751782919) (lf 6375989263) (lf 2007251) (lf 136354475212896)) (node (lf 7449600047) (lf 1108007568620961942) (lf 2089087) (lf 7449600047)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 14832853147) (lf 17249067233)) (node (lf 13892706439) (lf 1548461) (lf 1153045214564942032) (lf 3227987)) (node (lf 14832328845) (lf 14564237449) (lf 140203907735783) (lf 131952670539816)) (node (lf 468396903785332744) (lf 12396716465226540220432) (lf 2007253) (lf 138555109113976))) (node (node (lf 10000375941) (lf 3959857203) (lf 139103053766869) (lf 3326211)) (node (lf 1204243) (lf 17114325167) (lf 495453140528414758) (lf 3252619)) (node (lf 6509830161) (lf 1794255) (lf 62129856946257) (lf 14228676692)) (node (lf 1433763) (lf 5704933395) (lf 1121531563521802424) (lf 1433763))) (node (node (lf 11208351879) (lf 9002839869819446395028) (lf 69825498701903) (lf 3195179)) (node (lf 10182981059645083369476) (lf 1597507) (lf 893035) (lf 139647641436176)) (node (lf 99517413531813) (lf 15906480325) (lf 1153054011731607728) (lf 123159530176596)) (node (lf 15906218149) (lf 8117540287063797563540) (lf 68727732019261) (lf 15906218149))) (node (node (lf 92918464454789) (lf 8254890043) (lf 1827023) (lf 3293509)) (node (lf 2214780937) (lf 14295867589) (lf 16175177901) (lf 16107044899)) (node (lf 6912598055) (lf 16040730831) (lf 2023635) (lf 15772467302)) (node (lf 12819226791) (lf 16711885013) (lf 69827176546398) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 11879686313) (lf 53332555817045) (lf 17249050849)) (node (lf 26940249612297) (lf 16980091061) (lf 13060772241828601151522) (lf 3211615)) (node (lf 120956615032972) (lf 118760544960648) (lf 140203907735727) (lf 12080144436)) (node (lf 828759099802173604) (lf 132506252353743) (lf 16712130791) (lf 828759099802173604))) (node (node (lf 13221798021) (lf 12550840499) (lf 139103322218709) (lf 3277077)) (node (lf 10134659219) (lf 17248542905) (lf 131407143297191) (lf 10939924496)) (node (lf 319523) (lf 1053962173398220994) (lf 62129722499121) (lf 15436636262)) (node (lf 1417261) (lf 14295916691) (lf 8523849851) (lf 1417261))) (node (node (lf 13356032135) (lf 4228177943) (lf 140202833862875) (lf 3326251)) (node (lf 12147925125) (lf 811075) (lf 1941739) (lf 12080930868)) (node (lf 12148088997) (lf 8707854109071898083468) (lf 1007667) (lf 131955623329876)) (node (lf 1433647) (lf 9003002018649834291348) (lf 68727664771132) (lf 1433647))) (node (node (lf 1155085) (lf 1548349) (lf 53332690051153) (lf 3293511)) (node (lf 2147663880) (lf 1695943) (lf 16980484269) (lf 16912449571)) (node (lf 127005338443943) (lf 16040845519) (lf 2056371) (lf 139653412798566)) (node (lf 16040583343) (lf 15101272277) (lf 141304358887615) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 16174686381) (lf 68725987057749) (lf 9482770506747171700960)) (node (lf 114908697059469) (lf 8523341871) (lf 129757540286628) (lf 3309923)) (node (lf 12819062927) (lf 745549) (lf 131407143362735) (lf 126455917625396)) (node (lf 385059) (lf 132506252353741) (lf 2023655) (lf 385059))) (node (node (lf 2617319431) (lf 33538661720085) (lf 16980386013) (lf 3326241)) (node (lf 1220629) (lf 17248526513) (lf 1108012517094375590) (lf 13087408144)) (node (lf 1368227) (lf 7315529805) (lf 508967238012370992) (lf 16107044931)) (node (lf 4094009381) (lf 1744981) (lf 8523833403) (lf 4094009381))) (node (node (lf 2751537159) (lf 4161060886) (lf 1843423) (lf 3178813)) (node (lf 954862087049461892) (lf 1859779) (lf 1941613) (lf 14227767331)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 67076786634802) (lf 126458870415456)) (node (lf 4228243495) (lf 1108007568621060294) (lf 9445872513900345000124) (lf 4228243495))) (node (node (lf 13758734477) (lf 1423205656064114732) (lf 53332622934096) (lf 3244363)) (node (lf 1269907) (lf 1630343) (lf 69826572574823) (lf 98967321215016)) (node (lf 1035923583015338118) (lf 1712209) (lf 9224480056518695862450) (lf 16644923512)) (node (lf 62125695688745) (lf 6376104027) (lf 9445881521099197104318) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3ca3cac4450bc5 0x15a412947978196 0x35c0aa82498492 0x94e2db85f282ab) (w 0x1e662e985550785 0xa9615282a90369 0x1782154c5550be5 0x90a2f0c5e50ac6)) (q (w 0xf7a2f2c22d0196 0x9723cdc59d08da 0x12923cec4b10ab6 0x96224fc49f0aca) (w 0x52c0d2829f02c6 0x188c31486410ca2 0x129600386210c4e 0x17e23cfc1f90125))) (q (q (w 0x96a3d0c56f0aea 0x159c1e747a38aae 0x8b412d43cf87ae 0xf842b783e687af) (w 0x15be22d82f707c3 0x1da23d2c2eb07a5 0x6d23d3c6110c36 0x177a3d4c2a3054e)) (q (w 0x1e4a3d5c5c10c0e 0x16c23d6c6090c22 0x19f22d8c5b30ac2 0x183c24645b38d66) (w 0x131429f47af88ca 0x11c415585fc8f63 0x1e3c30387908f67 0x13ac24d47ad8f5a)))) (q (q (q (w 0x1ede17e84be8f6b 0x17ba3dcc2fd07c9 0xb941e647bb8aaa 0x1efe2e085dc8f7b) (w 0x167423882ff07cd 0x1f0617f83e087cf 0x6d23e1c5710499 0x78412c47c5842e)) (q (w 0xb941e741e183ca 0x1f2611682448f8f 0x1f2e20a84df0bc5 0x1f362c385810e51) (w 0x1a0a3e7c4eb0bc1 0x69419186550d32 0x1f4e11c824c8fa3 0x9223eac2ff002d))) (q (q (w 0xa342ef47d7829e 0x195a3edc58d0fb3 0x6d232bc1a50c62 0xd1c18c47dd8b8a) (w 0x1d1400b47df862e 0x13c42f047458dea 0xbfc1f244f1888e 0x1f5616d87d48fc3)) (q (w 0x12223f1c5bd0be5 0x19540d2443b8876 0x16b62ca85ac8cab 0x17ba3f2c3730a51) (w 0x41420947e78896 0x110c3e34105877a 0x1fa617483d2877b 0xc6a3f5c4df0939))))) (q (q (q (q (w 0x175a3f6c37f00b6 0x8b412047ef8b6e 0x1fce17484a08fe3 0x90a2e5c5cb0afd) (w 0x11043de47f58aba 0x6340a2849c8f7b 0x1fe62e085f88fef 0x19443fdc6af0c4d)) (q (w 0x73c27d47fd800e 0x19fa3ffc49b0942 0x1fee19180070ff6 0x104a400c4df0935) (w 0x10cc20948038206 0x13d424d48058206 0x202627a849c900f 0x202e11d85c50afd))) (q (q (w 0x6d2406c22d04b1 0x1272143c2870532 0x18c4317480f82ae 0x18c63f585d28c5f) (w 0x19ae311866b05c5 0x1f4a3f5c3230cf6 0x2cc07d47d381a2 0x20462db85d28167)) (q (w 0x962409c1450489 0x9942d548158536 0x160c2d448178b06 0x32c2ae82449033) (w 0x160c2d5481b878a 0x207e2b185a8903b 0x20862c283ef0b51 0x6d2411c16104bd)))) (q (q (q (w 0xa3c3d448258b92 0x120a413c2cd0596 0x152439248298716 0x20b626f85d29057) (w 0x189e3148627000d 0x127a314c5830935 0x7ac164482f828a 0x40409441ef83de)) (q (w 0x20ce03280f69063 0x3ca2e5c3b90b95 0xd0c2e9483581c2 0x188c35184e6906f) (w 0xf2241cc3230cf6 0x5dc0da483b817e 0x20fe080811a907b 0x692420c0cb0f91))) (q (q (w 0x32c40d47fd8ffa 0x194632881a49087 0x174a422c55b04b1 0xc8a423c3c50aaa) (w 0xa040da467f8cfe 0x15542eb4849852a 0x942426c3c31097 0x21463ed884f8aee)) (q (w 0x200e2e3846b1005 0x912429c3bb1015 0x13dc2f148558196 0x216627b849c90af) (w 0x1a42dc5570be5 0x4a2311c6230c42 0x19ac310485d81fe 0x9dc1614621800e)))))) (q (q (q (q (q (w 0x209626e88248cd7 0x215242fc41f0901 0x180a430c1350272 0x3da431c5c708d6) (w 0x2fc079486581ca 0x21a62e085fa90cf 0x1282435c22d04b9 0x31c07c486d85e2)) (q (w 0x21c607f811890df 0x175a439c07b0151 0x97243ac2430aae 0xbc41e7487781c2) (w 0x21ee17483cc90f3 0x46243ec2ad0c05 0x2e4093487f8206 0x220e1d983e29103))) (q (q (w 0x2216271827b0ba9 0x114c19185b30d2d 0x16ce2e4887c88a7 0x121243ec1f10125) (w 0xe2c2424887883e 0x222e1fd88189113 0x117c245488d8b2e 0x22461a7849c911f)) (q (w 0xac18d48938942 0x153c1a58548912b 0xb1c1088848912f 0x22405548998596) (w 0x227627f85ee9137 0x227e2cb8499097d 0xf7a450c07b0239 0x6d2451c3b908aa)))) (q (q (q (w 0x16aa452c283051e 0xdcc29345ab8b2e 0x142428587d0914f 0x22ae2c187269153) (w 0x12b2456c1690965 0x16dc2f748af8aa6 0xb3410f87a89163 0x117c24848b3858e)) (q (w 0x22de21e8492916b 0x22e622a842d0919 0x21243d481eb0595 0x8743d441eb8512) (w 0x7ea166c2c7059a 0x7ac3d482110112 0x7ae16682891092 0x2fc2ef85770499))) (q (q (w 0xa261e183c7082a 0x220a45dc10104e9 0xac124488387d6 0x137c25148bd8052) (w 0x230627585dc917f 0x230e3ab84ff0ea1 0x4b2462c04d097d 0x15ec12548c7811a)) (q (w 0x232e24e88c98aca 0x12ea317c62f000d 0x11741f048cd8b36 0x23462cf84be919f) (w 0x234e3c682050d9d 0xc6246ac0850155 0x13fc29d43018602 0x236627e860291af))))) (q (q (q (q (w 0x1e2a1bec08b06f9 0x29246dc6cd040a 0x209246ec04b009e 0x16242ee41ed83da) (w 0x238624c84b891bf 0x17c2471c4fd0985 0xfec2d848e58b6e 0x17f428b882491cf)) (q (w 0x13843f548e98c02 0x6d415685fc91d7 0x15ac30048ed904a 0xdec3cf45ff8bfe) (w 0x1e7e027887c8c03 0x1482294c4d90a51 0x1364292452189b2 0x148e26c85228a4b))) (q (q (w 0x5f22b7c3f10add 0x4fc0bf417d827e 0x149e26c852682ff 0x57a27dc4d709f5) (w 0x13643f2415f827a 0x20862cc88208fcb 0x13a243ec4d9114d 0x133c27344e9899e)) (q (w 0x5ce09b817289cf 0xb8a1d8c2d50761 0xb4c17a42e385a2 0x1436268850c85eb) (w 0x52a24bc4d3092d 0x4d40a6414b826a 0xf9e07483e6829b 0x1fca453c5891011)))) (q (q (q (w 0x162442c47f38b1e 0x21b62c7886c90b3 0x22a2475c4cf11d5 0x163414448a989a2) (w 0x129609a84a48513 0x1a316c62d000d 0x18ac00346258c4a 0x18ae32681a4800f)) (q (w 0x692326c64f0349 0x19ec19141a58ca6 0x194e33e83228c9f 0xc8a33dc6810645) (w 0x1a14191467d8d06 0x1a0634783b08647 0xec2341c6910761 0x1a7424b43b18d1a))) (q (q (w 0x1a3635084968d0b 0x125a347c69f092d 0x1ac432344978d36 0x19c635886708c8f) (w 0x193a315c6b10c55 0x1ac41d8464f8d62 0x125e35884968763 0x1932312c6b30c49)) (q (w 0x1acc329464d8d66 0x190e35786428ca7 0x19b2325c6af0c95 0x1abc33a466d8d5e) (w 0x1a0635786808ceb 0x1a342c6af0d09 0x1aac0d240078d56 0x19ee355867a834b))))))) (q (q (q (q (q (q (w 0x18ea31ac6990c69 0x1a6431e463b8d32 0x19be34c866e8c7b 0x18b233bc6990ced) (w 0x1a6433e462d8d32 0x199e33486668cfb 0x197231fc6690c7d 0x1cf400b465d8cd2)) (q (w 0xcb619680168cd3 0x5a16ec2dd002d 0x1b6400b42d985b2 0x1a6639d80168d23) (w 0x5a167c2cf002d 0xb7c00b42db85b6 0xc9e193801685bf 0x5a199c333002d))) (q (q (w 0x1cbc00b469b8e06 0x1a7e3a480168d3b 0x5a350c74d002d 0x1cdc00b46ab8e82) (w 0x1ac639980168d5f 0x5a359c719002d 0x5419b40178d7e 0x1afe36e8336802b)) (q (w 0xcda005c00b066d 0x1bb435f40118022 0x19a63768668866f 0x1a62348c1330d21) (w 0x1b6c16746998dd6 0xb7e0a182de859f 0x1a3a346c13b0d19 0x4ec24b468f8276)))) (q (q (q (w 0x1a1609d8684892f 0x1a7234dc6d30d35 0x1be434f469d8dc2 0x1a8637e86a08d3f) (w 0x1aba355c6f10d55 0x1b8c35846af8dce 0x1ace36b86b28d63 0x23aa00bc6b7002d)) (q (w 0x22fc2ec46b785a2 0x8c411787fc8d7f 0x1b6612382430292 0x2c00880150e89) (w 0x8b412146dd8efe 0x55c11c824e8ddb 0x1c9427f871e849f 0x1c6603281928e07))) (q (q (w 0x17f42ff81c703d9 0x11c415582cb058e 0x81438c41ed8b3a 0x1c66115825a8597) (w 0x1cbe1d783ad0ff5 0x1f72399c44b07d1 0x1cde2f085df0392 0x1cee0b2816b0ff9)) (q (w 0x6d239ec5c10bf9 0x189a3a0c21d0422 0x11343f1474981c6 0xe041c383228e9b) (w 0x1f8e068869c8fbb 0x15023fdc57507c9 0x22ea3e5c4850f96 0x134429d47fd846e))))) (q (q (q (q (w 0x4d40c648eb899e 0xee440248ef826e 0x2f2402c5c308d2 0x8e4478c3bb01ce) (w 0x23d606880ff11e7 0x1bd43bf87410d95 0x23de075825a8deb 0x2fc075871904a1)) (q (w 0x19f435284e88e33 0x23ee1a183c891f3 0x96a427c84f0bc5 0xf1a47ec0e3046a) (w 0x105c1e148ff817e 0x105c22684809203 0x24162ce873c9207 0x4b2483c0270791))) (q (q (w 0xaac4824909810a 0x18da482c60708e2 0x5a42584637800e 0x35406e82ce9217) (w 0x243617b879a81bb 0x243e23784690db9 0x962488c0790159 0x10743e849138aae)) (q (w 0x17cc23f85050b7e 0x2b248ac74d0bea 0x235248bc07900e2 0x10541e248d580d6) (w 0x246e26f85389233 0x12b248ec2ab0591 0xe54056491f89fe 0x1e4038800b1243)))) (q (q (q (w 0x249603d80a49247 0x14e2493c3870909 0x1d22494c4cf09a2 0x13fc29c474981ca) (w 0x1f0607487c09257 0x133c26a85d50f01 0x24be32f827c925b 0x1992137c26f0c56)) (q (w 0x199613582a1034a 0x17642e984d504dd 0x24c614d82c884df 0xf42499c4d50ba5) (w 0x3a43f0493587da 0x24de2dd85d68fc3 0x1d1249cc59d0c05 0x1d1249dc91711aa))) (q (q (w 0x17c249ec0e701d2 0xf0a49fc1db03ba 0x17d24a0c2d505a2 0x3e24a1c1db03ba) (w 0x1ea41644945817e 0x764489893e928f 0x183448e491383b6 0x1a1e32786869293)) (q (w 0xbf41ef494b871e 0xfb41f1494d8b3e 0x18143fc494f8766 0x24ce26789328c0b) (w 0x254609b8135031d 0x33a4a9c1bb0bb1 0x11425840cf8c6e 0x18c06480f88c6f)))))) (q (q (q (q (q (w 0x18de021863692ab 0x251a4abc4710f25 0x23424a3c6fd0f0e 0xc7c1c748d185fa) (w 0x30c213431f8642 0x19fc33d86270d2a 0x1d1c30a873e871f 0x1a5627987a8884f)) (q (w 0x21462c6828d10a1 0x256626a84d10bdd 0x12e24adc5bf0be5 0x257e287895d85fa) (w 0x17ba4b0c3b307a9 0x258e227848306be 0xb62067c0b1019d 0x17c4324965806e))) (q (q (w 0x259e011818e90cb 0x1ee24a9c1bd12a5 0x4624b4c3b307da 0x4f44b2496b817e) (w 0x25b622785f292cb 0x1cb24b7c5bf0be1 0x43c0544971929e 0x25d600a82da92e7)) (q (w 0x25de19d833f0f31 0xaac474821f0591 0x19d433f49798c1a 0xb2434a855092f7) (w 0x25f62b986028d2b 0xf0a4bfc3b307d1 0x10cc36e4981875a 0x243c1f04983888e)))) (q (q (q (w 0xa944744985927a 0xe9c34a49878c1a 0x253234ac615044e 0x17ba4a6c3ed0766) (w 0xbf418c498989fa 0xe4c1cd86dc9317 0x263e03c80a8931b 0x25924c8c5c50bb9)) (q (w 0x113433e49938022 0x113433f4995889e 0xeb44804997889e 0x2666238875c9203) (w 0x266e1d983ef07a1 0x21224cec4710e95 0xb340f5889903ee 0x22661c4848483d7))) (q (q (w 0x87e10f82130369 0x267e07082f307d1 0x26861f48579097d 0x1b843aa81eb0d81) (w 0xbdc17f89749347 0x5400886aa92eb 0x40c08a49a58ef6 0xbdc23783de934f)) (q (w 0x12e40f9817c9353 0xb418849ab897e 0x3541e9402d8632 0x26b60b4818c81ab) (w 0x7dc29249af828a 0x26c6024831283ef 0x2924d9c3bb05b9 0xdbc29349b5810a))))) (q (q (q (q (w 0x26e64a0872c936f 0xbd24ddc4710c05 0x19bc35249bd808e 0x972352c4e705c6) (w 0x18b43a489bf82e2 0xf7a4e0c6550ca2 0x16744af49c388ce 0x27161c8849092bf)) (q (w 0x7d4049446388c6 0xcbc22c8129024e 0x49e27f88b08127 0x23120fac437079d) (w 0x13b42a848c58096 0x16b630485ac938f 0x21a24e4c58f07a5 0x22409248698c0e))) (q (q (w 0x273627f85f49397 0xc524e7c44b0f81 0x56c24e49d186fe 0x126424e49d389de) (w 0x275e068869a93ab 0x209a4ecc2e9079d 0x2572141c2830e82 0xf124edc5970932)) (q (w 0x14142f749dd8196 0x27861d983cc93bf 0xb324f1c3f50b5d 0x1d0416142838506) (w 0x279e30485fc93cb 0x276243dc3f710f5 0x35c4eb49d987ee 0xe444d8856e93af)))) (q (q (q (w 0x10a41e584350022 0xe8c24843cb85fe 0x100c1e249b187e2 0x4e412c49e987fe) (w 0x32c1e349eb826e 0x1f3a4f6c2d105aa 0x117c4d847cf8c2a 0x107c39889ef8c3a)) (q (w 0x105414587cf0e8e 0x1c5c1df873f1372 0x16dc3a349f193da 0x123430786170e96) (w 0xf3401a83d093e7 0x25024fbc58513eb 0xa4c2ef49f9883e 0xb54116855e93f7))) (q (q (w 0x13f44ed49fd85ae 0x27fe2c783d093b7 0xb5c16a89f30abd 0xe8c1f8848893e7) (w 0x21e606c88789403 0x280e05c80d9059d 0x12e249ac58b1269 0x28162cd851b05f2)) (q (w 0x281e2cd850f0bf1 0x282624583990015 0x282e22d83910915 0x12644aec59f12b9) (w 0x13ac2c485da941b 0x5400582ce941f 0x284e20a89409423 0x284e50984390e59)))))))) (q (q (q (q (q (q (q (w 0x1fa2127c591049d 0x285e1d98a158b1e 0x167c17e84991355 0x286e0e7815e9433) (w 0x1ee250ec2930bc1 0xb4c48547b98b3e 0x16244fd4a1f85ae 0x11942ff49fb8c0e)) (q (w 0x2e406b82ce9443 0x1e562c587949447 0x16242e082910bb9 0x190c0a5429189ee) (w 0xecc1f687e8944b 0x289e50187e98b1e 0xecc17883ed07a5 0x282c5044a298b22))) (q (q (w 0x1054398845f07e2 0x28a439689b913f2 0x288c39c80ff059e 0x27b4513872c9413) (w 0x1d1c0818a090e2e 0x282e24c87f29413 0xbb4128857b0941 0x2fc2c68a2382ba)) (q (w 0xb4414b82d5078e 0x24d2513c9ed0e2e 0x28a622289358766 0xb3c513872d1406) (w 0x16a2501ca0901fe 0xf8a504c59907ea 0x932513c59907de 0x165c2d44a2b84c6)))) (q (q (q (w 0xf7c02a83e2945b 0x28be1fa87c080ab 0x16641d983ef00a9 0x1cb44f687169463) (w 0x1cfc093874a9467 0x160c2d486190c12 0x28bc22583f50b32 0x28d630885a8945f)) (q (w 0xfd451bc5810b32 0x280c51787471473 0x5ec1bb8526945f 0x420bdc4bf0972) (w 0xf941f0836d0772 0x16641fa83190fbe 0xfa23efc04b00a6 0x13ac24e4a3b81d2))) (q (q (w 0x12643ef84be947b 0x1ce45178735060a 0x2062517c5991406 0x7dc2fe4a3f8b2e) (w 0x161c51541f78bf2 0x2906174849a9457 0xecc1f6858b0f79 0x290e09788288f7b)) (q (w 0xa4c08e807d0d7a 0x26e41e38415017e 0x11bc00887bd0e5a 0xb5439c844b0822) (w 0x1fc0084a4585a2 0x4b4046808f036a 0xa4c0808103023a 0x26e41e38415017e))))) (q (q (q (q (w 0x29143e083ed0e5a 0xb5439c86db01d2 0xf9a03fc29b05a2 0x187c4fc872d07da) (w 0x11d4295807f0e8e 0xe6c172831080ff 0x1f04208846f0022 0x1cfc4f8872d07da)) (q (w 0x1fe39c82ff00fe 0x1d2a4e7c9cf04a5 0x1cb41f689cf07ce 0x208c2614a4593f2) (w 0x1cd42cf83e90af2 0x17c422584fd09fe 0x1e8c07482ff0be6 0x1d1c21386070e96))) (q (q (w 0x28bc501807f148a 0x273c12a855e80ff 0x443de87470b6e 0xfb43e0841108de) (w 0x95616b82d50e72 0x441c5807d0d79 0x1ce4225846f0906 0x1ea446381b48823)) (q (w 0x213a213c7390db6 0x104421381d3039a 0x404081858d023a 0x1c5c05f80eb0526) (w 0x27b41e384150e8e 0x1cb44dc89f913e2 0x38416882d504aa 0x1d1c4fc8970839b)))) (q (q (q (w 0x1d2c4ce86070b3a 0xfa20e6c0e1039a 0x73403f42558606 0xe4c18d407f9406) (w 0xf340858a14839b 0x42e1d983ed05d2 0x42a181c46f0f81 0x12fc39a410b8b1e)) (q (w 0x132c0da8a1f03de 0x15ac2b985c5039e 0x1f6c42885e10e02 0xa2420a80bf04c2) (w 0x1c5c17f8941078e 0x1b6c14989f113da 0x1d1c16882d50e72 0x280c085872d13f2))) (q (q (w 0x1fe517874300fe 0x1f02047c08f0259 0xfc43e0410b88be 0x10e44ec41ef88be) (w 0x1fc0f787308513 0xe64245407f9406 0x109e22e89b08823 0x124a35ec4ff11c9)) (q (w 0x1cd61f883a30c3a 0x1cd23edc3b707a1 0x171410f47359426 0x213e0088a109047) (w 0x213a428c4eb1321 0x74c27d484f8e72 0x2852463c49f03a7 0x1fc4794941876e)))))) (q (q (q (q (q (w 0x25c624c84a091e7 0xd340ae82ed118d 0x117c085848b059e 0x105408c8297022e) (w 0xfc403f88f31372 0xb5447f83bf0e6a 0xf2c1e6410b85a2 0x37639c80dd0766)) (q (w 0x7d421a85790ffd 0xba406e83cf142a 0x1ce42c8810b0e5a 0x1f6206ec73507e2) (w 0x1624460410b8c2e 0xf2e06e8a3283eb 0x10e4116845f13e5 0xf2c06e871707e2))) (q (q (w 0xdb41b785fe81bb 0xf3e17483108797 0x10d62cf82fd0981 0x104a39ac14d0325) (w 0x105424247d9885a 0x227c3ef89aa9183 0x1f7e24c82fd0b32 0xe84463c07d0159)) (q (w 0xa5e14b81f48743 0x1522479c3930a9d 0x126a47fc55106de 0x1fb424249918932) (w 0xc0c42747ed81f2 0x3642218431059e 0xecc50a83cd01a6 0xc0e1f6858f05d2)))) (q (q (q (w 0x37439889f90e5a 0xf1c20a896a81bb 0xa4c181872d1372 0x1d1c03f82d105aa) (w 0xe4c1e7407f81ba 0xba44f040dd85ee 0xee423483e28607 0x213e1dc83e2879f)) (q (w 0x15e42508a1b0935 0xdfc247496b8ace 0x11742fc499d8896 0xb5c169891e9373) (w 0x247e083827485a7 0x1a724e7c0710625 0x1d54008800b002a 0x278615687fc93b3))) (q (q (w 0xf841f183051365 0x8dc12549b38b3e 0x8343e249ed82ae 0xd141ff83228f8b) (w 0x25a62cf896893e3 0x27ce14e829f0fa1 0xdf201bc03702bd 0x183c0f6437d872a)) (q (w 0xa4c30a85e093f3 0x213620f884c9407 0x42440c0b71101 0x6d2508c3910732) (w 0x177c2ed81d104e6 0x32c222875683a3 0x1dec00589a484e7 0x284e2218431134b))))) (q (q (q (q (w 0x270a181c58f0605 0x17724e1c59d0772 0x22ec3e24a1b8526 0x28be2bd85730592) (w 0x1492519c1c10bb1 0x902522c1f906f6 0x1a42519c27b1466 0x4dc12e4a478472)) (q (w 0x13fc2574a498272 0x293609d81371497 0x23ba525ca4b0dc9 0x285c36f4a4f840a) (w 0x294603280f8942f 0x1b442648a190dc9 0x1f140bb81969433 0x9840ab89ed036a))) (q (q (w 0x132c26286d10dca 0x4cc27584f70dde 0x294e146858d0dd2 0x2162504c58d1411) (w 0x7f41644a5582b6 0xc343f04a5791de 0x15d410f85510936 0x1774428859f0932)) (q (w 0x132452986ef0dca 0x1b4452b8a190996 0x4cc14d828d04c2 0x2824379858d0dd2) (w 0xa6c4f54a1993d6 0xa5c41182c494af 0xa3450c86e90266 0x295c162429794ae)))) (q (q (q (w 0x1ba409989ed0f8a 0x208e1468a190b1a 0x23bc14d81fd0589 0x208c36884cb13d6) (w 0xa5c3778a19051a 0x232a14bca090de6 0x181c14b482382ae 0x2c0ae88a69197)) (q (w 0xdec29346918d22 0xa5c30a812d03f2 0x7cc25f41f99196 0xa5c30a8527114f) (w 0xf74504c59f1196 0x126450443dd8af2 0x15fc11c86909413 0xf745048305096a))) (q (q (w 0x167c0fc846908de 0x1f9a1eec58d0dd2 0x1bec1ee81f90b6a 0x283446584fd14ae) (w 0x1bbc5258a4901c2 0xa5c09d81370c2a 0x208a0fcc8cb0df6 0x132c368826114a6)) (q (w 0x185430886ef0de6 0x7e414b858d051a 0xa5e2c389e283f3 0xf76301857507d1) (w 0xa5a25ac44b1139 0x274214bc2630b32 0x1324257469180b6 0x21244f681b48fcf))))))) (q (q (q (q (q (q (w 0x88c277819702ee 0x127413086e90266 0x232e24c859102ae 0x212412588bd148d) (w 0x65c0cd817902ee 0x22f613086e90266 0x13ea504c0e107d1 0x128445e82e7042e)) (q (w 0x164424c8157093a 0x26da45ec1f91196 0x1ad4055812d08e2 0x23bc527829b03fa) (w 0x14c462804f13d6 0x12fc25c89ab03e6 0x167c37784cb0932 0x1b4417e82970de6))) (q (q (w 0x1ccc2f746b5917a 0x14c2db855f0756 0x257c4d584fd0df6 0x4ec09c84bf0972) (w 0xbf42cf81f90dee 0x7e624c86b5117a 0x9842c8828113d9 0x295c14582c28503)) (q (w 0x4cc14087c504c2 0x293410541338dd2 0x19e4333865d0542 0x12c4032836305ea) (w 0x27ac4778951095e 0x67409d8005026e 0x1b4426481a3033e 0x1bcc0fc86e50266)))) (q (q (q (w 0x14544794005852e 0x1443086d48267 0x4ee20e8926826f 0x21d20cec36d0925) (w 0xdbc294419f883e 0x1b7a0d1c5490aa2 0xa4c27841f990c2 0x1b541f681f88417)) (q (w 0x4dc50b41f9800a 0x4d409c8245017e 0x1600286d503f2 0x1a1209ac2d70d1d) (w 0xb5c346413785ae 0x7e616b84968273 0x266a0e9c35503a5 0xecc51342a18b0a))) (q (q (w 0xa46303829085af 0x82a181c3ed0605 0x89c4a4420b8c2a 0x125e2c7887a86ab) (w 0x2142278c59513cd 0x163408545298b12 0x3761f680dc8217 0x208a32ec4cf13e1)) (q (w 0x133c47c46678b22 0x1a360a18a2e8d0b 0x12f625e856d0981 0x1a32260c42312ed) (w 0x1d4365468d89b6 0x1b43a2468f8e22 0x107419146b58e22 0x544c946d1882e))))) (q (q (q (q (w 0x5ac02f818e8dab 0x188600286208dbf 0x1b96135826d04b1 0x7740ed8845095d) (w 0x1ba63038a1c83b7 0x1bbe2ce83b907d1 0x1884191841b0785 0xf0a379c0050c5e)) (q (w 0x53237bc423106e 0x147430146fb8372 0x2c00a80168e67 0x1232411c6c70022) (w 0x100c23f419d833a 0x78c29f48458802 0x15544ef485183b2 0x14fc0de868490c3))) (q (q (w 0x100c341487b8a72 0x167c17e88a2917b 0xbae17589ce9147 0x122a3d1c7a30be1) (w 0x15e41ea48cb9232 0x1445448ef8aca 0x23ce00289149153 0x1cea36cc0050db1)) (q (w 0x14311473b800a 0x1e00280068c47 0x1cba312c0050c49 0x14317472f800a) (w 0x189e00286268c5f 0x1952316c0050c59 0x1432b4655800a 0x194600286508caf)))) (q (q (q (w 0x1932315c0050c55 0x140d2464d800a 0x9be002826e834b 0xe3a3e8c0050fa1) (w 0x14067438f800a 0x19960028664819f 0x27023a4c0050e91 0x144f948f9800a)) (q (w 0x24563168654800b 0x19e03386230c65 0x18ce0a5862d0c89 0x5400580110d61) (w 0x8fc42549198ec6 0x12ba425c41f0792 0x5a4493c25d0ab6 0x5bc14f880c92a3))) (q (q (w 0x25de275855092bf 0x109241ec13f1079 0x18ca212c64f0d26 0x18ce12082430046) (w 0x1f4447281e31019 0x9e4211841b000a 0xd7429c469384f6 0x12fa4c9c5050bde)) (q (w 0x266e2cf8179060a 0x9d62b9857b04e9 0x16ae2d586bd0edd 0x27063bd82230e19) (w 0x135c26c83a30a8d 0x135c26e88de939f 0x277e20f83c491bf 0x136c26b858f1481)))))) (q (q (q (q (q (w 0x1b1c113877a93cf 0x27b64f3875493d7 0x27c626d84d912b9 0x27ce15982b911bd) (w 0x28ea50bc0bf0f91 0x5a412c4a19860a 0x3841eb4a27845a 0x16062c085dc945f)) (q (w 0x177626284c91381 0x64427f806513d5 0xaac3c3816911ca 0x27c43b7829b03fa) (w 0x1af43bd82230e1a 0x1dbc14d82ab0f0e 0x17744f9878313e2 0x16024e0c9f10ede))) (q (q (w 0x1fda2c0c4d709ba 0x1e1a3fbc4db09ae 0x1e0c14d82ab0b56 0x18a22d5c5830b02) (w 0x1dec2a385b1061a 0xacc4e0877f0b56 0x135c26c82b50572 0xc342d842b389b6)) (q (w 0x12742a3803704c6 0x6b430c85830c52 0xae626d84d709b2 0x1272186c12f0909) (w 0x136c26b81fd135e 0xae43bf85dd0e1a 0x26be06580f48b57 0xdfc48c841f0619)))) (q (q (q (w 0xcac26c8547139e 0x270626b83350662 0x273e24f82e10791 0x5a40c68145047e) (w 0x24643c3841f0fde 0x1e0c4e0861d0c1a 0x163c2c487230eaa 0x1dfc2ee85ab0b22)) (q (w 0x7f411388230572 0x135c19a83310656 0x212c1e142b98e1a 0x8fc2eb45ab883e) (w 0x1fac1d685b9078a 0x11fc1c383810b56 0x187c20f86030896 0x27a432945ab9232))) (q (q (w 0x1bcc1c680c50d12 0x13841ae80410ab2 0x14fc25984af0bde 0x1e1c27f88d70b6e) (w 0x13742d584750c1e 0xcd4198832b09b2 0x1e0c3bd8739099a 0x1d540c681910292)) (q (w 0x160c2c481690e46 0x7f42b085910b1e 0x1c343bd84c70566 0x6b415c8229012a) (w 0x131c3fb40418366 0x1c320d9c70d0ef6 0x1a1c1c6422982d2 0x10411481b28b57))))) (q (q (q (q (w 0x278a020c2b903fa 0x8a62cc81b38b06 0x17763f78277058d 0x1e1c343c59d0bf5) (w 0x137420f85dd0fef 0x237a2eec75509b2 0x17743c1884b8526 0x270626c8a208bbb)) (q (w 0x10542eb85b70fed 0xb1c13b84d909ba 0x26742f749e38f06 0x1e1c27f85b70a7e) (w 0xa4c3c189e31382 0x131c2ee8763058e 0x112c1f884908bbb 0x16dc29f85ef06fe))) (q (q (w 0x131c4e0878709fe 0x124cec70d0ef6 0x138c1c089c1889a 0x235c29f85ef09c2) (w 0x133427f85b70d7a 0x24643fb84c70e72 0xaec46f8783133a 0x136426e81fd0bba)) (q (w 0xacc19a83310656 0x10438682b90ef6 0x135c17484a28083 0x26b22eec58f09b6) (w 0x1042ee8145098e 0x1c3415c877b03fa 0xae627187d08083 0x6423fbc16910d5)))) (q (q (q (w 0x18442c0499d82d2 0x32c34983c88b03 0xb843aa87830bca 0xe1424f87f311be) (w 0x135c26684ff0f62 0x127246fc73909b6 0x237c3c385fb0ac2 0xaec13287230efe)) (q (w 0x7f4160819504c2 0x136c26b84d909ba 0xcc411088230566 0x88c3bd832b066a) (w 0x135c40741958082 0x136434342bb89b6 0x9e4376468789ba 0x237e2ce89ba901f))) (q (q (w 0x24e24d6c4d909ba 0xe2c09784830896 0x208c343860f1232 0xcac19a83310442) (w 0xacc02082230ef6 0x286a343c4dd09b2 0x26ee3c184d709ba 0x185c48c838b0f61)) (q (w 0xcc4110882303fa 0x1dec27f832b066a 0x1a1c3c380410446 0x27ac2c489ba93d7) (w 0xa4c2c049bb8f06 0x16063c189bb0efe 0x123a2d8c3f50b61 0xdfc1c5876313c6))))))))) (q (q (q (q (q (q (q (q (w 0x13fc44e87b10896 0x16c43bf85b70b9a 0x1dec0ca86870f0e 0xcc411088230446) (w 0xacc020832b066a 0x1dfa159c58103fa 0x14fa247c4c50452 0xcac30d89190716)) (q (w 0x123c27f83350662 0x194c34b84508b63 0x32c4f1c9e91377 0x279c33387550e46) (w 0x235c3d884e1070a 0x1dfc30f8475113a 0x135c266848f0b62 0x16dc2e684ff0e72))) (q (q (w 0xacc15f87870ef6 0x208c0ca86870b02 0x7f402082210446 0x10619a83310656) (w 0x13e02780530259 0x6563b784db12b9 0x642020c4d90082 0x20443c142b380ca)) (q (w 0x16aa195c415086e 0x1ce4266841b083e 0x127401b849a8663 0x136c26b81ad006f) (w 0xcd609b855e835b 0xf0a1c2c59b10d1 0x133422784770e5e 0x2e416d44378e72)))) (q (q (q (w 0x216c12c4035806a 0xf222c0c161091f 0x164415d45ab8196 0x13742ce89b88577) (w 0x106c2e945b189b2 0x15c412546678b72 0x140c3e846878ac2 0x9942c181ac9047)) (q (w 0x16dc2ea41ad84c6 0x6b60d6822890b7 0x1f42434c29b0d79 0x1042a449b984d6) (w 0x23e24f3c4d709b2 0x1dea4f5c0c70182 0x1d2432849e793ce 0x121420f89ec93e7))) (q (q (w 0xdfc1d386c7025e 0x135c26c80410a96 0x18543c1861d0ec6 0x214334477b8ef6) (w 0x107c4ee40af815e 0x277639783c48cd3 0x17ba117c22f0481 0x279a50dc44f0a12)) (q (w 0x106c4c0477b8ef6 0x1a8e31586a293cf 0x17c05580af0c5d 0x10439c805b00c6) (w 0x28863a480f2815f 0x212a447c3f1111d 0x9ac472484b8c2e 0x106c0024a418fa2))))) (q (q (q (q (w 0x175c523c739099a 0x1dec2828a498b6e 0x101c06180fa9497 0x1f4431d83ad078a) (w 0x3ee13585d10caa 0x6fc0c980650661 0x1ce4266841b0fa2 0x18f40984331867a)) (q (w 0x291c4724a4d8caa 0x1fbc2ea84e30a5e 0x1e0c260835d0b6e 0x291e3bd87631096) (w 0x9407880cb0e69 0x18ac4c089e90c82 0x1cd639c84cd0fa2 0x18c02f80f113b9))) (q (q (w 0x174439a81df0322 0x17b4135853b09c6 0x1dec2658739099a 0x26ea39ac1ad0efe) (w 0x293e2e989dd87fe 0x291a529c9f10edd 0x1d8c42587830e6a 0xc4057473586ba)) (q (w 0x1b1c1c680ad0d16 0x5140c9805b00ca 0xd7439a87550bba 0x1ec435e84e106fe) (w 0x294c27f88d7113a 0x212c3c185b70082 0x6b43bf84cb0ec6 0x26e2018c70d0ef6)))) (q (q (q (w 0x174c2ea841b0846 0x94c2f785050a62 0x2be2db8739099a 0x175432e863f0261) (w 0x2bc2db87390fde 0x13341358a4c871b 0x138421185d28c7f 0x1e0c31f838c8d17)) (q (w 0x7fc10287631096 0x22b21c6c77b0406 0x13fc1c6873586c2 0x1e0c2db889d0d7a) (w 0x1dfc26587631096 0x10921c6c77b035a 0x1ce426687ef07fe 0x5a417a84b2884b))) (q (q (w 0x109413586570cf2 0x1c340a286df099a 0xe343aa85dd0e6a 0x227435e853909c2) (w 0x1e0c2db8a5309fe 0x1dfc26587631096 0xc410181ff035a 0x17521c6c77b0e1a)) (q (w 0x14cc29b88e50c7e 0x8140ff8203071a 0x212c3c185b70062 0xc6386877b0ec6) (w 0x16dc2f78a4b04a5 0x138c07d884b0f06 0x141c1298739099a 0x1e0c2db85ef0a0a)))))) (q (q (q (q (q (w 0xcc207dc77b1096 0x174c2ea854104d6 0x6b43bf877b0996 0xcc427080fa8663) (w 0x94c2f785070a0a 0x1dec42587830b6e 0x13344ee87ee81f7 0x1d8c42587830e72)) (q (w 0x197c065827c8663 0x13343e8862b13d2 0x2194316438d8e72 0x27a42af80c3026a) (w 0x26ec4aa87390806 0x1ce4266838d04da 0x141c19884038b6e 0x150429f84e309fe))) (q (q (w 0x1dec265884b0f06 0x1d8c07d81ad0efe 0x23942718a488663 0x1d8c42587830a5e) (w 0xa7c1c644258ef6 0x14bc472842504d6 0x1d8c425878309c6 0x13341988a4f0ef6)) (q (w 0x212c3c185b70e72 0x14fa198c76301f6 0xcc2212c35d0a0a 0x16dc07d84250d16) (w 0x132c3b1884b0f06 0x27b43bd81ad0efe 0xe3207dc70d0062 0x1882198ca4904d6)))) (q (q (q (w 0x105446583c30186 0x223c1f8855902d6 0x1dbc25684b3074a 0x2394198836113e2) (w 0x1b1c39c853109c2 0x7fc057844b040a 0x132c42587830406 0x5ae3bd81ad0efe)) (q (w 0x108c19886bd0805 0x5ac4c985d30baa 0x1e0c2db8955015e 0x6b43bf84cb1096) (w 0x1d8c3bd820303fe 0x1fbc1ff8004815f 0x13841018739099a 0x3ec29885ef11ca))) (q (q (w 0x1d8c42587830b6e 0x9f20b5c77b0e1a 0x18ac32f8267047a 0x9dc13582c304fb) (w 0x7fc02084cd02d6 0x14c4472829b0406 0x1d8c425878301f6 0x5ae0d6870d0ef6)) (q (w 0x12cc50a81891289 0x27c43b783b307d6 0x14c42f7816b06c2 0x1d8c42587830b6e) (w 0x1dec0d6877f0996 0xc407d80af0eaa 0x9ac13e416b8e1a 0x212c3c185b70baa))))) (q (q (q (q (w 0xa6c16184cd035a 0x80c0ff804104a6 0x1e0c2db85d504ee 0x626386877b1096) (w 0xfdc13ec3a50915 0x5ac19581890896 0x81436380af0eaa 0x1dec386803101f6)) (q (w 0x3243f540318ec6 0x15542de83c3078a 0xe1c1c0852f0bde 0x1dec39c84cd08fe) (w 0x27c427f876e815f 0x2bc23d80fb8a7e 0xa4c2c485e3082a 0x1dec26584d709ba))) (q (q (w 0x178a0b5c1ad0efe 0x120420a81898526 0x1f2a195c4d709ba 0x632198c4dd0526) (w 0x70421b8193007e 0xcc41c386850fd6 0x25542c4832b089e 0x1ce4266816b1206)) (q (w 0x1dfc3c1877b0996 0x1634133416b835a 0xa6c20a82c30bc6 0x133426e88f308fe) (w 0x1dec020873909ae 0xcae0188293035a 0x59e32881670c4d 0x15542f8829d04ba)))) (q (q (q (w 0x3ac06180c90aba 0x133423c83c90786 0xd1424243318e72 0x113c43d83430662) (w 0x14c429b832b089a 0x1ce40b581ff0406 0x1dec38684cb0062 0x5ae3c181ad0efe)) (q (w 0x135c26e82930f29 0xc0a198c7830657 0x1114181438d882a 0x5ac1988754874b) (w 0x132c46b8a5282d7 0xcc63bd81ad0efe 0x17bc2de85bf0fa1 0x13341c383810a66))) (q (q (w 0x16242f144038e72 0x100c23f84150526 0x7fc3c184d709ba 0x100e3bd83310406) (w 0x136429c84ff0329 0x6b43bf877b0996 0x109614e896e832b 0x6541c385330fa2)) (q (w 0x80c201844d089e 0x1ce4266833103fe 0xcac3aa43318ef6 0xc40b583308657) (w 0x132c07d416b8e1a 0x3ee0d6877f0ef6 0x3ec297893111c9 0x179c2e6861f0082))))))) (q (q (q (q (q (q (w 0x1fbc13b852b08ea 0x3ee0d6877b083e 0x3ec0ff85311481 0x1fbc057844d089e) (w 0x138c39c84cd083e 0x2be4f6877b09c2 0x94a07dc38d0fdd 0x173430f80411262)) (q (w 0x9dc29584750bce 0x16dc3bd80af0baa 0x11dc0ca4331835a 0x16dc05785d30662) (w 0xc6386803102d6 0x2be3c3860f0b61 0x5ae2dc83ff0ba5 0x65639185930afd))) (q (q (w 0xcc63c382ab1359 0xaac30140318062 0x9e42ea44038b3a 0x6ec3e844378b76) (w 0x16c627180048a67 0x1fbc2ea84230836 0x17762db8739099a 0x195c1d684e10645)) (q (w 0x1a4c13d83c50ba6 0xb0c13087230196 0x1ce426685dd04ee 0x1dec14d80310082) (w 0x177614e829f0b6e 0x96c115822d0329 0x13741d9888301c2 0x1644251419589b6)))) (q (q (q (w 0x25743b7463f82ae 0x1dfc26d84d9098a 0x6f429c46c7835a 0x51442087228dbf) (w 0x135c2c4849d0576 0xcac3c1803109b6 0x49c52942bb8f06 0x1e1a195c77b0576)) (q (w 0x137414d832b11be 0x94c198432b89b2 0x18fa195c2bb0656 0x135c1ff898105c2) (w 0xcc6195803109b6 0x14e226bc64d0c91 0xcf627085d3067a 0x17b419e88850009))) (q (q (w 0x1a5c345865289b7 0xa6c2f8850508a2 0x1334198828b0586 0x1dec19580410e72) (w 0xaec2db803104c2 0xb0c13b80fa8663 0x3ee15d80410536 0x1af40ca859f0edd)) (q (w 0x112c198875501f6 0x1d8c01882610656 0x1d8c057877b0576 0x1744483814a81f7) (w 0x177431589930c82 0xc40c084cd053e 0x65615d85b70ef6 0x141c198c4d702e5))))) (q (q (q (q (w 0x17c435e825b0086 0x9ec13c8195101a 0x13342f288410196 0xaec2db80310302) (w 0x3ec391822d0ef6 0x2be3b180af13da 0xa6c130828b0589 0x179c30f80310082)) (q (w 0x6b423a82bb0b9a 0x294a018c77b0a56 0x2bc01880418d7a 0x1e1a018c77b0576) (w 0x137401880fb8806 0xc6195844b09b2 0x16dc226844f09b5 0xaec1958739099a))) (q (q (w 0x24e43c341958ef6 0x136426e829b032a 0x1c8c057832b0896 0x1dec15d80410062) (w 0x112c26c84dd01f6 0xc63bd86c70656 0x12ba020c0810239 0x13fc44e80af8aa6)) (q (w 0x18ac32f827e81f7 0x6b62108898832b 0x1f4215dca250ca1 0x107c2eb432b8276) (w 0x13361bf83128807 0x135e1b2835d0a7d 0x22c226cc0270325 0x17c07a44db86c6)))) (q (q (q (w 0x177614d88e489bb 0x1de231fc2d10c41 0x6ec2a0468b8a72 0x63c37d81908d8f) (w 0x18861a086208df7 0x198a386c1010249 0xa3c4744663834a 0xe8c188472392f2)) (q (w 0x1ce61cc89a48e6b 0x13622a2c5450621 0x17044fd44d9803e 0x1d8e00d89668eab) (w 0x6e00d80230325 0x64e26a84d30abd 0xd8e1ad83630a71 0x256a3b7c1490f91))) (q (q (w 0x51c252477b853a 0x13dc251477f845a 0x1e1e04280588f07 0x1e562df826b0be5) (w 0x18861e28621078d 0x194209ac1350abd 0x8ba3e5c20303fe 0x3343b7422f84f2)) (q (w 0x20e0f28082819b 0x64a0f2c5570ba5 0x13ac501476f845a 0xc8c1a185409097) (w 0x1cec25748838fba 0x17a427f81348e77 0x22663378644826b 0x1fae012807f0fd5)))))) (q (q (q (q (q (w 0x57a465c5730935 0xc415248df89ee 0x6d601881b4854b 0x209a3d4c0310f51) (w 0xc414348278062 0x21260188848850f 0x22923ffc0310ffd 0xc445948a58062)) (q (w 0xb3601882cc9167 0x2a474c03111d9 0xc439b400b8062 0x1d0601887408e6f) (w 0x52008c0310021 0xc434a40158062 0x23b601889228d2b 0x7aa479c031130d))) (q (q (w 0xc410f41eb8062 0x241e0188974843f 0xa0a491c03113c9 0xc40e842838062) (w 0x1f1601887c483a3 0x28423efc0310fbd 0xc436a49318062 0xc6018883c8dab)) (q (w 0x53241ec9330f01 0x2c359414d8382 0x256e01e8190928b 0x1a7a497c62b125d) (w 0xe44498800b002a 0x18343b249678732 0x5c425949758c1e 0x261e2dd892e92f3)))) (q (q (q (w 0x17fc4a485171149 0x145e155860d0446 0x544a2c0111289 0x26e615582c6935b) (w 0xb0a35fc2770d7d 0x1a6a4eec7a90f8a 0x1f0a4f2c00b002a 0x1e401c47c38ac2)) (q (w 0x175c2ab82408073 0x166c157873293db 0x27c604480a48e67 0x6d24fdc05d01ed) (w 0x46403d8a038202 0xf1a508c287023a 0x16c2664a258682 0x22ea266c0f90906))) (q (q (w 0x9c3104a418ad2 0x72e0e585e0948f 0x101a2f0c34b0629 0x291c12244078b72) (w 0x444f24a47878e 0x2926281853e93cb 0x2772525c1df02e5 0x293608c89dd8202)) (q (w 0xb0c1a982210101 0x27743d48a4d022a 0xa043e2819a86a7 0x85c3d4428182ae) (w 0x30c064862e93bb 0x293e28385f0949b 0x90c529c1bf0295 0x2966170831494af))))) (q (q (q (q (w 0x79c52dc1c3125d 0x236622588d894bb 0x1c7a52fca450255 0x276e44e85ef13b6) (w 0xd4a530c15310b1 0x55614581550fae 0x1b721a9c5130975 0x20944f047d7885a)) (q (w 0x4bc36549e1836a 0x299605586ca94c7 0x16ba457c4ff115d 0x138415c4a678b2e) (w 0x10b421e80148573 0x13c615584f094d3 0x19a535c1e30be1 0x10fc2464a6d807e))) (q (q (w 0x1f5e21e87d694df 0x29c627682e7093d 0x2512343c1570d0d 0x1ea24a2c42d14d2) (w 0x29143014a7389ee 0xbb424f4a75825a 0xe6436e4a7782b2 0x29ee0b0825c94f3)) (q (w 0x1f4241ac0cb1069 0x29da53ec4230836 0x77c3324a7f89be 0x139a541c25d1503) (w 0x4bc44446a38d46 0xab615688309113 0x245208bc103022d 0x22c055483182e2)))) (q (q (q (w 0x9fc14f8662922b 0x9dc08e4663837e 0xb9c46585da950b 0x6522edc58909ea) (w 0x2a1e13588cb837e 0x277641389dd058d 0x1dfa544c41d0789 0x1ea4094477f8292)) (q (w 0xa4614882a49517 0x1cf2546c2930f55 0x17ee2e085fb06ee 0x1b4239ec12f1065) (w 0x4bc5284833949a 0x2a3e3d482c894a3 0x153a548c26311cd 0x22ec10f4a938a22))) (q (q (w 0x2340da4a958592 0x126c46f84a0811b 0x57425048df8b12 0x14c25f4a9785da) (w 0xb9c47f86d49533 0x127424d85c3043e 0x23fe294821e8dab 0x50c51ec5891479)) (q (w 0x15cc36a4a9b827a 0x13ac2c481f50a52 0xa1c28e83848a53 0x132c37f43858522) (w 0x132c3b846d58e4a 0x5644b84a9d8e12 0x8f41334a9f85da 0x1ff2551c1811543)))))))) (q (q (q (q (q (q (q (w 0x13d43df47fd8546 0x25de1d189768f7f 0x188603f82310c41 0x179254dca9b0de1) (w 0xa1a529c84114a6 0x201a2a4c5490a26 0xe4c549480785ce 0x85610a889a9527)) (q (w 0x71601b81c50939 0x90244dc3830905 0x70c29d4aa5828e 0x13dc0e58858954f) (w 0x208e28088228397 0x111c1ce807d06ad 0x228a1abc4f505ce 0x119c377485987e2))) (q (q (w 0x228e2c88a968ddf 0x1cba4bbc61312ed 0x131446b472f85aa 0x2676264899c952f) (w 0xa024d0c59f1341 0x21244f0428184c2 0x556130815493c3 0x208a15cc4cf0571)) (q (w 0x5bc0ed482389a2 0x1c8e155872283b7 0x1bca168c2d11105 0x183439146f38e5e) (w 0xb4647582d08e47 0x153e1c985190a9d 0x220e1cc83910015 0x23ae239851b06f9)))) (q (q (q (w 0x912554c1030251 0x13243874aab8292 0x143c4664aad898a 0x233609f81430dfa) (w 0x2abe2b985650bbd 0x2ac639284c50e3d 0x2692559c2e31301 0x8c4122445788ae)) (q (w 0x10bc22089e4956b 0xe161c287aa956f 0x1cde16482110e6d 0x1eae03c80d90239) (w 0x2ae621784410db9 0x7462b9814303a1 0x21c255dc0d30d65 0x5416c487181a6))) (q (q (w 0xbc417783370022 0x22ec27c81b485df 0xa7c0b1880c85e3 0x2af604280a689f3) (w 0x2afe1a3836f0021 0x17ea4eac58913a9 0x98434342918522 0x7d62b981f48bf7)) (q (w 0x17ea343c5c3141d 0xcdc16e45fb851a 0x146028812c941f 0x3ea560c29d0ca9) (w 0x13fc4a84ac382d2 0x245c46a869a958b 0x17bc0f3850c958f 0x1a2a286c5550552))))) (q (q (q (q (w 0x2452345c4cf09a2 0xba418a4915872a 0x1b403986aa9593 0x146404881fa9597) (w 0x4f40a187f28123 0x2b3e1da8802959b 0x13618d804d0621 0x2a5a568c44b1585)) (q (w 0xe6c00541b98372 0x118422b4ad38726 0x11741f883de88af 0x107c181875288c3) (w 0x2b563c0883d082a 0x134626984d10fcd 0xf7a288c51111c1 0x1fd41e247e78ace))) (q (q (w 0x59e0b181668feb 0x97239dc8230e75 0x31c0b388e18e92 0x290256bc22d0182) (w 0x15c0be4a418ac6 0x22ea02bc4bb0972 0x1ffa25dc56b0ae2 0x123256cc5610ada)) (q (w 0xbc040442b8856 0x118a017c11b0232 0x241c39a4adb87e2 0x5400589a505b2) (w 0x10aa56ec3f10022 0x15843f3442b88aa 0x11862ce84608fcf 0x185c1f8845f14dd)))) (q (q (q (w 0x1fee2b587fa95bf 0x2b8622785050be9 0x247a567c431159d 0x1442142c5c5050a) (w 0x2a92288c59f05f2 0x1064191491f84f6 0xf400f872e954b 0x3cc07c83c9078a)) (q (w 0x15c42be83de803f 0xb6c16e83de807b 0x17644c385d295c7 0x195c35384e8930f) (w 0x2b96411853889d3 0x2762573c44b1161 0x12fa4ecc0cb100a 0x167c17e813f0286))) (q (q (w 0x2bae216833695d3 0x2baa4eac4eb13a9 0x4f44044aeb887a 0x1042404c5890286) (w 0xdec1ee4411887a 0xdd6096859d06ea 0x3141eec3af0789 0x2b0e2638ac2818b)) (q (w 0x13ec0a1813d1125 0x50c09e81a9093a 0x19fc5268a888353 0xd6417a86750cf2) (w 0x12b40238809066e 0x3ec2a985550b7a 0x131437586db0bde 0x21ea449c80509fe)))))) (q (q (q (q (q (w 0x5c1c5812f0276 0x202419b82f706fa 0x1b6c00780090026 0x112c226844f0b9a) (w 0x148c27f88051126 0x129c0d7852b0dfa 0x25ec17a4523898a 0x12bc4de84ac9013)) (q (w 0x148e48285229127 0x1b842918ae90dcd 0x4c0048745159a 0x1fa434e4523801e) (w 0x3c00480130196 0x16440d4497b817e 0x14ac4bd86d7137b 0x22fc2e9497b8a46))) (q (q (w 0xf141e4855505c2 0x14ac4de48bf883e 0x137c09e89ce937b 0x2b34370841f108e) (w 0x148e29186f912f6 0x14ac51c85830351 0x239a291c5230353 0x26f2370c61b04ca)) (q (w 0x2b7c37c48e78b9a 0x148c37188e70df3 0x131446886e691cf 0x6a43a28143027e) (w 0x4fe00780130012 0x14920d4cad70ca1 0x14ac15585ff15b6 0x1b8c307845d035e)))) (q (q (q (w 0x1a4a292cae90a46 0x1bac36d85d11326 0x2409f88e70d66 0x1bf42db800f0026) (w 0xfc07a413f8a4a 0x9c25280e504ba 0x4fc1e283c9075e 0x179442080cb04f2)) (q (w 0x221411686eb0db6 0x239c35986fd0b6e 0x3c00980090a4a 0x10e41d98496827f) (w 0x1a7429186e3094b 0x3c0098009027e 0x4fe29186e30df2 0x137c0e98a850ba9))) (q (q (w 0x58426186ae83a7 0x1e8c12f84fd09fe 0xb6c16f83e901c2 0x2462291c13f05ba) (w 0xfb434e452588c2 0x224c2ac83c28db7 0x1433b86e38686 0x14e43d881bd0caa)) (q (w 0x13fc262829f053a 0x6d414584ba8dcf 0x1f4406581b70d66 0x1b9c1c3847b003e) (w 0x222400b812d0112 0xa6c09f82cf0d32 0x113435783db0896 0xa7c1f6869d089e))))) (q (q (q (q (w 0x16643a2859f053a 0x1ec40de87d087b7 0xf6c23b841d0a72 0x113422783ed0d3a) (w 0xa7c14e82cf0d32 0x167c35784c509fe 0x18b21edc5990e8a 0x2462375c0c30192)) (q (w 0xccc19683db07e2 0x1aca1edc13f064e 0xc5a0aac0cb02aa 0x1be609f82db05b2) (w 0x2fc1e981550d39 0x1a6c37c805b01ea 0x4fc16e82d9158a 0xb6c1f080e1098a))) (q (q (w 0x15841ed844b027e 0x167c35785990e8a 0xb6416f880082ab 0xe1c40443d3827e) (w 0x24641e9853906c6 0x154c2de8adf095a 0x49c44e81710d3e 0x1584167869901f6)) (q (w 0x13fc2cc8745098a 0xccc0aa859f0d5e 0x55609f8327065a 0x27221edc2b90ba5) (w 0x7cc29346f987d6 0x14ac3d1c4bf0972 0x4fc19682db05be 0xf7a400c1550bce)))) (q (q (q (w 0x2b7c1f8869f15ce 0x4fc16e82db1013 0x200435784ff02aa 0x113c0de800491cf) (w 0x14e43d883ff068a 0x13fc26288891052 0x1b72414c38b025e 0x7ac00b8829103a)) (q (w 0x554167869904c2 0x239c48c88010d5e 0x4fc1998327065a 0x38456883e883d7) (w 0xb7416d881d958a 0x1a6c263813f02aa 0x7ae40086af03d6 0x1a6c2258a091589))) (q (q (w 0x17144918261113a 0x20a430f8017051a 0x1a6429585a1098a 0x179c16e82db059e) (w 0x200435781550536 0xc9c19688e71232 0x16d40f5813f0666 0x25ec14b86dc92f7)) (q (w 0x55416e82df0afe 0x4fc1998327065a 0x25ee30887fe8aff 0xc9c16c82df0a56) (w 0x1a6a4dec1eb027e 0x5c4918261103a 0x187c2628829051a 0x15fc11b89bd0e8a))))))) (q (q (q (q (q (q (w 0xb3c34c852b03d6 0xa6c2f382dd05b6 0x246440086af02aa 0xccc193832d11ce) (w 0x27020f5c591027e 0x2214458833d1436 0x13fc16786990b6e 0x1abc26281eb0d66)) (q (w 0x162434f457f9002 0x160c36e481d8afe 0xc9c1968333103a 0x202448c481d827e) (w 0xb7416d881d1013 0x4fc1938333065a 0x200435784ff02aa 0xb6c2bf8808903b))) (q (q (w 0xc9c199832d05ba 0x1abc27f8155027e 0x11e4373457f9002 0xfb434e879708f6) (w 0xb3c34c844d089e 0x200435781eb0d66 0xc9c19688e71232 0xb6c1f480e10666)) (q (w 0x4fc0aa8ae305ba 0x1e5c23e83c49013 0xf4c34e89d90a72 0x1a7c40e84ff07da) (w 0xcb447389190afe 0xfa40708333064e 0x55457182dd05b6 0x202444e8555027e)))) (q (q (q (w 0x1abc26281eb0d66 0x274429c457f9002 0x5c34d807507a6 0x3ec4148257158a) (w 0x239c48c857f0896 0xccc1678699098a 0xc9c19682db05b2 0x200435784ff027e)) (q (w 0x2b0c34d43d3903a 0x49c34f8611102e 0x200435781550896 0xccc19683d30dba) (w 0x205a2bfc13f064e 0x9740b4869b12f6 0x14ac2bf83e901c2 0xb7416d82d905be))) (q (q (w 0x207440086af02aa 0xccc19683d30dba 0x1acc116813f064e 0x224452415583d6) (w 0x164429587fe83d7 0x1abc2cf852287a7 0x94c22586bd0aff 0x15fa400c1550d3e)) (q (w 0x17cc2f8844b09fe 0x17ec34d457f82aa 0x167c12c86af02d2 0x554400844b0a46) (w 0x130a291c57f0aae 0x1abc27e859f0b02 0xb7c29189cd0bea 0x148e09f815505b6))))) (q (q (q (q (w 0x96c07083ed07c1 0x112c16d85f10aae 0x1abc09f84ff139a 0x291a2bfc1550b3e) (w 0x155416788fd0196 0x148c359880d02e2 0x1abc27f85f10aae 0x15fc34e81550b3e)) (q (w 0x17d447186ae8aff 0x3841f4844b139a 0x8b4406825b02c2 0xb6c16f85230d66) (w 0x15fc0aa813f05ba 0x13c623884f08a47 0x15fe29184710d41 0x17941eb8a331505))) (q (q (w 0x1aca2fdc22d0b03 0xb7c20f85fb07a6 0x1a7c07082d90d32 0x15fc1f48327120a) (w 0x167409f82dd05b6 0xf7c36d85230d42 0x4fc16e82db0afe 0x149429186a10b3a)) (q (w 0xb6c199832d064e 0x148c350813f05ba 0x148e2c187fe87a7 0x14961c582050a81) (w 0xf322bfc5971355 0x7744c345fb87f2 0x173c29c854112a6 0x173e1ce83148a83)))) (q (q (q (w 0x269436dc00b07a5 0xe6449880151003 0x205e0358abc9013 0x16a240ec41f0f25) (w 0x40413a45a98c32 0x238e276849a9053 0xf3a473ca8307ad 0x110c1e643cf81ce)) (q (w 0x285c06d872a9263 0x254e3ae87e9028a 0xdce1b9837707c1 0x2a4bdca991355) (w 0x3524c3c4430862 0x1ea416140d58b26 0x2dc05d81148b27 0x3561db80d48177))) (q (q (w 0x213a4deca8304b5 0x160c4b849c188aa 0xbbe23482ee9393 0xf4239ac2fd0e69) (w 0x130424249cd8862 0x265432a49d1883e 0x241c17b800a93b3 0x1acc4298030920f)) (q (w 0x266c2cf8a610f6e 0x2ac42c48499153e 0xd244d640318daa 0x2512204c40906da) (w 0x1ffa1cbc39f072e 0x141453e439f85da 0x266e21989ac90a7 0xfd42cc87cd1469)))))) (q (q (q (q (q (w 0x16f444e47cd8e52 0x19cc33a8653132e 0x3a40738ae28ceb 0x186c44549b39366) (w 0x238a51ac5991117 0xd844dd48e385ce 0x6760ce89ac94c3 0x1b5c541c4710e45)) (q (w 0x165440f85fc9513 0x1c9c30483f508e2 0x814159481f8556 0xa7414f892e8567) (w 0x16a44ed87249533 0x207c39587cd0b6e 0x22ae45587270b32 0x28c4177c46f05dd))) (q (q (w 0xf344fa80d30d66 0x1c6c2c283b30542 0x276e3e68415083e 0x2a7e39382650fbd) (w 0x17c414e829f07b5 0x160c2d487250e06 0x22ac226844f153e 0x16dc38b859913b6)) (q (w 0x1c9c3e6881f0e56 0x160c2cc85ae87b7 0x224a1edc3db0e4e 0x40c095481f8cea) (w 0xf6c1fa87269157 0x276e20f85d287b7 0x1c9c1ed8a350e39 0x271e1cd89c687b7)))) (q (q (q (w 0x1cac544c59d1511 0x84c14388fe953f 0x2646276899091ff 0x1aca55ec12f01f1) (w 0x4bc4604ad181ce 0xe441ca871d0d76 0x23061a4899b06fe 0x1c7420a837f0909)) (q (w 0xb0c0f5812a9337 0xaac1d3861e83d7 0x168436b828303d6 0x14b44154ae78442) (w 0x204447284df09fa 0xa6c15582b70e56 0x6642ae8a7a856f 0x37c05f8033078a))) (q (q (w 0x38445280bb022a 0x4a404f80a10112 0x88457382b70256 0x266c09786bb0dae) (w 0x10241a48449081e 0x230439484150e36 0xe9c36a409f8e3a 0x266c09786bb013e)) (q (w 0xe444a2409f8e3a 0x27e04f83490143 0x2ee1c888591359 0xba42c784990ffd) (w 0x14b6218809e856f 0x26b41c982b71561 0x23041a4809f0a5a 0xade18686ba813f))))) (q (q (q (q (w 0xe441ca830d8e3a 0xd2420a837f135a 0x29fc133452d8862 0x13f405182c30a72) (w 0x1ccc301812b114a 0x28e1bf86d70556 0xf4c05184990f45 0x10342d080e701d2)) (q (w 0xbf420583e9081e 0xcbc1d4859f0812 0x14b405d88c10892 0x27e1a4809f0e4a) (w 0x183450340a3872e 0xdfc1d382b6872f 0x1c7404f8415056f 0x113c373409f8146))) (q (q (w 0x297c30140a38d7a 0x102e2ce82ab0753 0x1c6c20580a30e55 0xff4206840f0862) (w 0x222435d8395135a 0xdfc390871708fe 0x1c941a48409082a 0x27c38f88c10e52)) (q (w 0x27c050871c813f 0xe8c186409f8692 0x10541bf809f074e 0x2863d0879a813f) (w 0xf7a04fc09f07b5 0x28e2cc83ef0766 0x285417485790a45 0x28c224430d87f2)))) (q (q (q (w 0xdae1a4832f06d6 0x14a21fcc637137d 0x26b2204c615050e 0x15442a7809f0d0e) (w 0x185447f8409138e 0xc4204c4eb0dae 0xc62e687cd0e4e 0x102e234846f1359)) (q (w 0x622206c61511fd 0x1caa291c09f0b86 0x1ba4296c87b0e06 0x4bc242841d082e) (w 0xe4450686bb0e3a 0x26b41ac836f072a 0x102439280310e2e 0x27c181871b06fe))) (q (q (w 0x15cc0c446378b9a 0x148c31b8687900e 0x14b2291c09f0b12 0x121420e8417151a) (w 0x283435d871d025e 0xd641b783950722 0x16240188717135a 0x1c6c1bf84090e4a)) (q (w 0x14b62e6809f0606 0x18de27e8a0d0e05 0x148c1a588050a59 0x10ac2ed819c8a47) (w 0xa420cec3f10c2e 0x1b5c3d442918b3a 0x69c0e881ca8a5b 0x28720e5c5890a5a)))))))))) (q (q (q (q (w 0xa4c39b41d19236 0x72c0e8838b0d76 0x67438e87250dae 0x102431b85890062) (w 0x72e36b82910e56 0x4bc09d890310f5 0x1c9401887170716 0x7462e684090c6e)) (q (w 0x127407380e912c9 0x15cc2ba83e90936 0x14b62c485e30ad6 0x2ac070805b01ed) (w 0x14ec3d481fd025a 0xa4c29684df09ee 0x18dc36b840b0116 0x181c39581d10d76))) (q (q (w 0x102439283590396 0x1c6c0ce871d0062 0x5522edc5230606 0x17d44c780e701d2) (w 0x1ea423d81fd025a 0x137c27b85390a76 0xa4c205808b0a5a 0x18dc0e886bb0bb6)) (q (w 0xd640e586070e56 0x148c36b89ad120e 0x67438e84090e4a 0xc618180310e36) (w 0x5562c484f50d0d 0xc60aa88050061 0x1ef417489070621 0x39c1e9415587da)))) (w 0xc6401683e100d6 0x33b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,314468809833471633322033012780),(3,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,468400752277233669),(15,32039928803546090067722260),(22,118761216065669),(23,8117486230121823289488),(24,139102986338356),(26,7342691439533838475398),(27,9003074081739215569064),(28,7231862348606625349765),(30,122060287819955),(32,66498447197157975984832644),(38,118761216049287),(39,122058542735495),(40,999908531435126919),(42,1108007568621060231),(43,9076870067985174610088),(51,19948751844240868136501252),(63,67),(65,1216014784571498502),(70,837764099563708551),(71,999912929481638023),(72,8892262993116286804134),(73,8302021206160155213958),(79,121510062096436),(80,77380661366792630654591174),(81,136904097571014),(87,554003234286264358),(89,155035032051733),(93,8523409186882627993652),(98,50583239565331),(102,46732801286149),(103,25389877416324768745963524),(106,972894630655205523),(110,16174981327),(125,4685981958661636603942),(130,1126021967399051411),(133,1139548159779504309),(139,120960977109132),(147,572025879736934494),(153,1153061708514320560),(154,122106193763040056035655730),(155,26643054691),(156,27381252195),(157,508960089911697440),(159,1335409),(165,1315075283132653572),(166,1315111018065862660),(170,1139530566788055202),(175,810742502202318980),(179,262463237744544753136515039236),(181,68726725271643),(185,10847144907794660253702),(189,628947897750357090497287733383),(190,95668787273862),(191,126455515504774),(196,1139548161054703836),(201,7181320242),(202,4575269945379467411500),(206,8191327260609050976369),(207,4612122914324513988628),(209,77380624486822979638263982),(210,1806001728584532012),(212,262463237744585288282276175893),(214,563003284902903825),(217,16712122552),(218,102266259734690),(220,38387859393796452441759781),(226,9003074081739215610024),(230,1085486271345229960),(232,626452066226194968032378781713),(233,76171182140351086490263674),(237,57181517258799),(240,3355828239),(242,68726725247027),(245,67102393580119028158120081),(246,140754602623138),(247,1843335),(250,1153060609002856636),(251,633902378359595187678180262094),(252,26106183779),(261,16980517069),(266,1085481871150817416),(271,132503634845858),(276,2039992),(279,68723436593188),(292,846777897163456660),(295,828761848581095571),(297,69827377741886),(298,9076797998844989325447),(311,4612172457768168833068),(313,9335133486711153532949),(314,1022421581635739802),(318,1013431976714764433),(320,99517145038984),(321,140749837713553),(322,1139515171880190099),(323,139100905914530),(324,15101239444),(328,1153061709319626914),(331,2039989),(336,136903963353236),(338,140200551743650),(340,69825297276990),(342,140202632241302),(345,508963935249285137),(347,8892271994812681125940),(348,309519165997544756919495245870),(349,32038674249289998237212676),(357,508963935249268753),(358,1153024871049216145),(359,80273342496835),(360,1010193228048634083570570797104),(361,572019282063188035),(363,136904097570966),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(369,178125984538628),(373,7969952820925654245509),(375,14967021765),(376,5132068671379934140420398895186082),(378,179225630400518),(384,1040450275138142343),(385,1802453),(390,9298280541412520460436),(399,1513271053555212304),(401,15053020595190753755202),(403,923326993851793540),(405,153825244086824922074596353730906146832416),(406,932334193106534532),(408,262474118076930293647676858374),(409,986377388634980484),(410,1787996129121157170),(411,119860593524899),(414,4612235519711716900941),(425,9076883578784056729766),(426,140203907317905),(427,16980222097),(433,508966138500735047),(437,76171514123198722517639375),(441,131406136729750),(442,1148539964663251094),(446,1071978770998018193),(450,9408979022453518598306),(454,1744989),(455,20605184100368234123130393486312914948),(459,1148555360108077278),(463,9298258023415256023173),(464,1085480221950484616),(466,2072789),(468,631424986976148929156377723034),(472,1751949738708197394),(478,118761551667348),(485,1153061706366836926),(487,135254628827283),(489,80273342496881),(491,4161183766),(493,12080578612),(494,50583239294995),(496,122060287819926),(499,17114529927),(508,468430992672440327),(513,563017030140862524),(515,4612109407376003186714),(516,139104395624500),(517,122609238179892),(518,139104395600034),(520,123709958062285),(530,8523726907),(531,140754603090145),(533,1153060607929049304),(538,15973802150),(539,68726724976693),(541,77380587521269540660576461),(553,38085074455495893286748226),(555,9408920465212465315952),(560,140202833756358),(561,140752589619407),(583,69825297104934),(587,123709823819986),(591,15839297700),(594,1843413),(602,1004372544080191591),(605,135802438254779),(606,130857387475110),(608,68725181653069),(614,65289300052602024003633172),(616,544994385696464934),(619,508963938873499696),(620,468412297619251205),(621,572025878461669447),(622,22541464928263),(627,1639371844329504812),(628,37480722275684918933962796),(632,17114808569),(636,69822545518633),(637,1135039063399170220),(646,110621398472192531379150926),(648,16175128783),(651,1148550411030175906),(656,1144046262788341966),(657,139102248140852),(658,4169450606599229218833),(659,1144046262788145326),(660,1153060609002537122),(665,2150158270771006118243477641109550),(672,2535605767862188588822876356321332),(674,9482711951703530848452),(676,633901773564598946089993109666),(679,1153054009650970799),(695,15101190294),(703,9187519004479382159494),(704,311998672742902907961233260566),(713,846777896827977890),(724,1121531563522007256),(725,50583239688245),(726,1148554810553467064),(728,21104030014093391959346481739516624959),(729,1148553160883421371),(741,9076897086833690108082),(743,923346788416626824),(750,105011884302446),(752,1067465824917815432),(754,5704745013),(765,9187577547977010069700),(767,1153061708313116862),(768,131401304367238),(770,9408979023553701462238),(784,25692699171557777468342276),(785,1751936540138848260),(786,1769950938648330244),(787,1787965337157812228),(788,136905037201604),(789,1751958533056086060),(790,1823994134176776196),(791,1842008532686258180),(792,9003029011654390005852),(793,163426221028544491710826299398),(794,3318031),(795,1080962875139153972),(797,3318043),(798,3318049),(799,342311506039324676),(801,3252517),(803,3186983),(805,3252519),(806,1769972931565568044),(807,14352044320389790793794),(808,1783483730447679532),(809,14499618272979467206722),(810,1819512527466643500),(811,1842030525603495980),(814,15053034108739421585474),(817,38387970042710955477385253),(818,4649056922774018572332),(819,68726725238869),(820,563003285440184373),(821,104465954111549),(822,3252549),(823,3318085),(824,3187015),(826,6632662411320140293001569326694466),(827,3318087),(829,14794766178158820032578),(830,14942340130748496445506),(831,14610298737421724516418),(832,1787978535727161362),(833,1801489334609272850),(834,37480722203628425615786028),(837,131948576833616),(838,1153046311928823977),(839,1116968032187777040),(840,108864805150729),(841,2576175536713549185944262510354485),(842,1139543209493676177),(844,80273342496875),(845,756685010740740136),(846,954843394345042004),(847,1134987379439861884),(848,1143994578694602878),(849,33853944816841031409844268),(850,4132561606656395673604),(853,1080944183911415920),(855,1035908187637710950),(856,1008886589873487968),(857,810728206269186100),(858,9150242661430939549736),(859,37783101318059662709923844),(862,572025879736934462),(863,73752813807623138194727004),(867,4169450606598088532013),(872,123314344747336099095494722),(874,8855247895680609230900),(876,2150098844208105591415721020260358),(877,8043708269820587851889),(878,1117012568181407864),(879,4169459613797343174701),(880,16711950505),(881,6612337910546153313054603182981197),(882,4094124070),(885,1824004582758588422),(886,4026966036),(887,140202431004822),(889,2535563669437339004807910449528836),(890,1116994974048518160),(891,563017029335531597),(892,1013427028241186964),(893,88255421988844984502124548),(897,8855473082259450224692),(902,104466155225230),(908,73751411787505791117041685),(913,1148553161084747938),(919,32039670540121858879045636),(921,1148555359436914863),(922,1085494518890561732),(924,8855450585157538005104),(925,10323037394719604420295150453715546521963369480196),(926,53329065590801),(928,102266460979345),(930,1116972980930379896),(932,218257487486980),(934,69825498669118),(938,17114833116),(945,468396903785209861),(951,7181320245),(957,8523595835),(959,2576128482901506729126833940480006),(961,9335151503864080212132),(963,7305658333200229924999),(970,69825297096763),(971,46732801212438),(972,563009333223923780),(974,468430990793293846),(975,113260906021007),(977,76775866424604137023455430),(978,9002984002601855647877),(979,141303955292256),(980,12819202210),(981,990909028627521669),(982,141295700902008),(983,140202833838296),(984,4464621033075656753200),(985,140754603163894),(986,1139544862318411972),(987,135255434215590),(988,127008090243222),(989,69826371108947),(990,16980287693),(991,9445881522748867059900),(992,14899937415),(993,1112492474403037332),(994,102266461036706),(995,990910679573176468),(996,3557064724),(997,14610330271413866733609),(998,136901278269492),(999,139104395952316),(1000,262470492037476332793191841836),(1001,1098981675520925843),(1002,109412279795844),(1003,1117016417478754424),(1004,9224385468831423414426),(1005,9003002018649833898131),(1006,123314603042287727034376258),(1007,16711999656),(1008,135254427451527),(1009,7822234720708013883476),(1010,1144045712428294318),(1011,134705074340038),(1012,1745044),(1013,3911115110478942609429),(1014,7969876198701979140116),(1015,69827377725500),(1016,4026966052),(1017,15168348324),(1018,414377898989232148),(1019,56628405936150),(1020,9445881522749001547998),(1021,138003206422678),(1022,137451571470517),(1023,9298258023415256023236),(1024,8855419053362740609158),(1025,140202498285778),(1026,2072795),(1027,139104597328077),(1028,1080987620258488526),(1029,76473634987712128386293907),(1030,4161183782),(1031,68723436593172),(1032,69827377856604),(1033,90713266470932),(1034,12818202662),(1035,114358941220999),(1036,140754200477912),(1037,414377898519330836),(1038,9372080965826292457557),(1039,172882219972604732501983094768178708447298),(1040,17181909205),(1041,279808000370424893023302664236),(1042,1148555905367113890),(1043,140749837828258),(1044,124807321977019),(1046,130300517498972),(1047,15839297573),(1048,2150190453584585906418744278794244),(1049,262472608211103519599786893318),(1050,83018832584736),(1051,563017029805252677),(1052,277331515939624790701357154348),(1053,81919790981188),(1054,16912310364),(1055,120958897053836),(1056,5704687652),(1057,50583239565348),(1058,53332421533776),(1059,563009333223923732),(1060,103915996954786),(1061,16980517084),(1062,563003285440069692),(1063,1108007568822435990),(1064,508963937866604583),(1065,172884213875458018691234231915361341915180),(1066,46732801359908),(1067,9335178535359059820717),(1068,15503991003),(1069,69827377856572),(1070,122058542596243),(1071,563003286044188704),(1072,572019281391935567),(1073,1148553160883396798),(1074,2751725575),(1075,9999482902),(1076,860257356205662311),(1077,3557081110),(1078,124259109470341),(1079,29139205685253),(1080,120960574783635),(1081,936845491127328910),(1082,563000534983155732),(1083,10133848102),(1084,120960776315013),(1085,2515298598550982996049172416266306),(1086,1144046262788087982),(1087,120960977436820),(1088,122055791108238),(1089,123709689569413),(1090,563017031214342189),(1091,563003285440167968),(1092,62128917282833),(1093,16712122593),(1094,140754200355041),(1095,15101296848),(1096,1099002567651270820),(1097,12027772589199156068430),(1098,972891881876004997),(1099,1153054011731583152),(1100,2662693),(1101,436900846203306001),(1102,572024230469492830),(1103,136904701427878),(1104,990895283725566097),(1105,15168086149),(1106,12685000866),(1107,9076874571584802177199),(1108,314470321470415540720478142508),(1109,122060489080974),(1110,495453140528185385),(1111,4686026999605779816518),(1112,69827377872990),(1113,1153054008375967906),(1114,140752589619408),(1115,1153045214162190541),(1116,140752589643992),(1117,1126004373065261234),(1118,1801492083388342290),(1119,73752813663472761250160660),(1121,8855473099851636269140),(1122,1108012517093875847),(1123,936861434247258248),(1124,1022420481855627428),(1125,4575269945379467411493),(1126,132506654630014),(1127,1148541614534738070),(1128,15503999142),(1129,9372026932528314458153),(1130,114361021636743),(1131,4685981960860727042096),(1132,9408965512751395758175),(1133,9298239956233342033961),(1134,792725353370058887),(1135,9335070422577039343748),(1136,1787965339305558020),(1137,134156593676493),(1138,69827377872958),(1139,38085074302353163111727126),(1140,77380661402821424854696098),(1141,1148544912465641617),(1142,981896880765149317),(1143,1022438075987951764),(1144,97866870849683),(1145,9408947495606255190178),(1146,1482899),(1147,34088216174613),(1148,2150190453584585924434242635448324),(1149,490942942623146004),(1150,507923),(1152,53332421550148),(1153,572010485097603104),(1154,2089213),(1155,119860459266210),(1156,999903580948406407),(1157,468430992672604201),(1158,140202229776591),(1159,136354408792184),(1160,936845489248206981),(1161,8523227183),(1162,113811265822856),(1163,114361021636741),(1164,1008926177124515936),(1166,140754602655920),(1167,562979093835259945),(1168,932341889620869256),(1169,7010609527006506008721),(1170,792728651904958600),(1171,495453140527923222),(1172,62129588469840),(1173,4685981960860727042128),(1174,16912310332),(1175,3910984495093021786156),(1176,9002984002601856114884),(1177,8389484636),(1178,139102986608788),(1179,68725651243067),(1180,1148555359906676926),(1181,9150521906049252991096),(1182,136349576364152),(1183,69827176046639),(1184,118761551200403),(1185,69825296998447),(1187,9445876983410548113534),(1188,140203907317936),(1189,277330608654923736974124138512),(1190,15503966421),(1191,135254830129302),(1192,495453140527947798),(1193,139649050722388),(1194,46731995906053),(1195,138553431408764),(1196,8523702366),(1197,3837138962656239214599),(1198,15973802210),(1199,69825901010991),(1200,1098999269653250196),(1201,572024229395554336),(1202,108312969494662),(1203,1135030815786934396),(1204,15503892630),(1205,950367285595668612),(1206,572024229395554366),(1207,69826370846779),(1208,134155922342052),(1209,8154397726069541183630),(1210,141304357847136),(1211,139104395993264),(1212,495453140528185351),(1213,9076838540037124849815),(1214,9408947493957323702462),(1215,1108007568419635350),(1216,50583642480708),(1217,1139547059999326328),(1218,9150557950242924298360),(1219,121510330744965),(1220,131400163344478),(1221,127008090226824),(1222,1117025213370474616),(1224,1099010815733375172),(1225,4686022496006420889679),(1226,122408425186410819356295234),(1227,119688342092277903713206338),(1228,122609774608468),(1230,544992182982221832),(1231,1108007568217268247),(1232,1040453573002182806),(1233,9445687830027510120464),(1234,1080983771162443888),(1235,120409140920460),(1236,135254427451599),(1237,9076838540037124849798),(1238,981897982156111924),(1239,46732801130504),(1240,140753663434974),(1241,9076838537839309504644),(1242,792713258406576263),(1243,1144046262788169902),(1244,140754602655928),(1245,32040076422541273222185026),(1246,4649056921673768730646),(1248,1108009218089877654),(1249,140202431152326),(1250,1153045214564909263),(1251,140753663271088),(1252,136904701411492),(1253,855780146803818641),(1254,9002997515050207035540),(1255,1062939678187626516),(1256,563003285440143392),(1257,1099010815397634221),(1258,139104396042404),(1259,815243901531111464),(1260,2576128492272046993798201285656620),(1261,563017030879158357),(1262,1153024871049273506),(1263,563003285440184340),(1264,1148517422460141730),(1265,262472306053435592238002880532),(1266,981897982156013608),(1267,68725584339012),(1268,52232909922324),(1269,2150190453584585937947240675246101),(1270,563000534983155748),(1271,1974497),(1272,792729751416569992),(1273,32038969451239472898433028),(1274,9003002018649834406021),(1275,9187469459386929922181),(1276,140202833543330),(1277,17593662578695),(1278,8187830325),(1279,990910679573217428),(1280,1153054010859307228),(1281,95669055668379),(1282,140203236540623),(1284,1108007568218308631),(1285,15503892644),(1286,1949927),(1287,65894242622850078675615876),(1288,9335043388883439091857),(1289,1080985420899663984),(1290,118761551708308),(1291,9999654948),(1292,1108012516826038407),(1293,572024229798355023),(1295,57181517406249),(1296,1787965338097451012),(1297,1098981675319328901),(1298,418881500093194260),(1299,56629010014249),(1300,16980287636),(1301,1121499673456427156),(1302,1153058410180960472),(1303,10133946421),(1304,136904097570951),(1305,563000534513369133),(1306,2040033),(1307,16980582616),(1308,2072825),(1309,1108007568218308743),(1310,139104396001444),(1311,140754200355032),(1312,134702926627003),(1313,62128917299217),(1314,131957436235919),(1315,210474592093025682629977063430),(1316,4169432591649823129647),(1317,10847144917140509089798),(1318,1842018981268070406),(1319,572024230469156911),(1320,53329065574417),(1321,1315097823993462788),(1322,139103388999853),(1323,88253540411941717050294276),(1324,114362497957957),(1325,4021867623168180912174),(1326,33551713361930227492012084),(1328,32040076422541273087926338),(1329,1116971880478941217),(1330,74961075454353280875823120),(1331,1121530463137759416),(1332,123709890871443),(1333,572024227046481959),(1334,19948751938817560292696068),(1335,1153060607929073880),(1336,16174915748),(1337,139104127279266),(1338,631424986976148929156377723030),(1339,15839076485),(1340,9150598490336890830968),(1341,11207589910),(1342,2535563671855448907461402672087084),(1344,4649056922774018555943),(1345,140204243296418),(1346,120956212314173),(1347,4575269946479180365861),(1348,140203907252276),(1349,999893686149136534),(1351,1153024870512427170),(1352,140754200305845),(1353,1153054011261837488),(1354,77380476912845098375856290),(1355,4686017992406793510960),(1356,4685950410921437724716),(1357,16979878000),(1358,8855473075661977755750),(1359,132503231774772),(1360,136351858360373),(1361,136351857418281),(1362,1010196854899879905402200621122),(1363,4169459613796068098093),(1364,122060489080982),(1365,238718270792957957),(1366,1080956277666685031),(1367,1153060608063275196),(1368,8855473082259047522356),(1369,11953904540962991472644),(1370,29139474219027),(1371,9335047913926496157736),(1372,9335169515514951745656),(1373,7859123705255805616180),(1374,53327656263688),(1375,1076480171736342663),(1376,14905541226988338266156),(1377,572019281996005417),(1378,4685981958661636169750),(1379,7674638260566366494760),(1380,117111948624008),(1381,1080956829100482672),(1382,1745059),(1383,17114554581),(1384,810730955048255540),(1385,132505782591621),(1386,16912310369),(1387,982956430162043181591093911573),(1388,1135042911891194052),(1389,17181712591),(1390,8302016731151454191728),(1391,2072801),(1392,572019281593229374),(1393,74357129233535011038216324),(1394,18777536198221792417160497933645725740),(1396,1892515),(1397,123709890871459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596469,get4 s2596469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc440857b0179 0xf4c4b588df01ce 0xc3c038807500d6 0x1ec3d4812a8397) (w 0x22c0e580a7021e 0xd640e886bb033a 0x1c6c22389ad120e 0x102439286d702aa)) (q (w 0xf0c3f583c4821f 0xe1c1c085550b7a 0x43c225847f0bde 0x1c9420a87210c6e) (w 0x1b5c0aa871b0812 0x556482872a821f 0xc42918805021e 0xfc430b88b48063))) (q (q (w 0xc629180310e3a 0xf0a087c6070521 0x1264453419d94b2 0x1484293859f05fa) (w 0x11b42ce86048397 0x297445841d18a2a 0x94c3f7826b0ba6 0x1bc48842918b6e)) (q (w 0x124404f848c8a43 0x32439783c28a47 0x16f62ce88f28a5b 0x11c407482ab1211) (w 0x2b222edc12f0d76 0x24c22fac06d05f6 0xf842b0840b05ca 0xecc1f682ff07ca)))) (q (q (q (w 0x10e443c43e581d2 0x117430785228817 0xf9406c8aba8a47 0x2dc16d43e58fd2) (w 0x2de0518a3105ae 0x23c216bc0e915a1 0xd42094107820e 0x10c408b4035879a)) (q (w 0x18162c78960822f 0x20fa054c0850151 0x1a1e1088741114a 0x1ca20fbc5c703ed) (w 0x2dc15046e78062 0x2de1d983ef13ee 0x1f2212ac0e904a9 0xa8643780c7003a))) (q (q (w 0x1c321f7c39d102d 0x18fa374c7410546 0x1c361e383c50682 0x1aaa39bc59113a5) (w 0x4fc37846ab87a6 0x34406b86aa8f37 0x16440ad87828f43 0xeb420d84068f07)) (q (w 0xb941cd831a880f 0x20ae1358a5a902f 0x574126823907a5 0x1bc211cc2490b22) (w 0x28241fc13f119a 0x1224575851505ee 0x182c1d1845d07e2 0x2a6a050c13f0de2))))) (q (q (q (q (w 0x1afc128413f827e 0x32c1e086d70b22 0x50c09e8141017e 0x292c12e414385c2) (w 0x14b41e443c184b6 0x14b6080812a8a2b 0x41a305caad1539 0x162440341078476)) (q (w 0xa1615182848d7f 0x1cd22d4c5830b51 0xecc37c46f187e2 0x14a630a85288df3) (w 0x13a21bac47306e9 0x167c4d94473899e 0x2ee1cc80ba89d3 0x20aa1b5c36d06d5))) (q (q (w 0x1324456436d899e 0x201e19b8adc8e6b 0x2b12415c0c11569 0x24a42a0486f898e) (w 0x1f1e06987c68a83 0x229e3c584c50ee9 0xf0c1e289330fd5 0x230617389908fd7)) (q (w 0x200608180ff1001 0x9ec42d81c10fe1 0x21641738806919b 0x1bc629586f10a22) (w 0x237e2dc83ff0bad 0x22d422f888309d1 0x2932479c85907e2 0x23fe07c80f701ca)))) (q (q (q (w 0x96a484c2ed0941 0x1eda488c26d04d6 0xfba3dbc59f0932 0x1ec08d43ef80fa) (w 0xa9c3d488a51237 0x1f6e06987da9253 0x22c226dc36109b5 0x12ca1afc35f06ba)) (q (w 0x1c4a498c1df03ce 0x2a443e646e18dc2 0x11d43d3825d045a 0x22d2370c6e102d2) (w 0x3842cc89c112ce 0x11d43d383fb0dc2 0x11d43d3888c8dc3 0x235a370c6e10eea))) (q (q (w 0x5a43ce47a7898e 0x1044483479d8992 0x1f6608187d88f9b 0x10a61da8429092d) (w 0x173a24bc12f0d99 0x40c1d445cf85ce 0x25ec1f443a98b8e 0x12641dc859f08d2)) (q (w 0xb9c2f0849a911b 0x11fc46c853e8bc3 0x290413a81c491af 0x17242fe82bf0202) (w 0x16841ed41c58b3a 0xf6e3758654857f 0x1126192832f0891 0x15e44b5802b0fe5)))))) (q (q (q (q (q (w 0xc8c27386668fe7 0xdb42eb44e78d4e 0x215a1b6c5b71022 0x12dc30146a78b12) (w 0xcfc2e9485787d2 0x235246cc42108fe 0x1a1a46ac227074e 0x1b5c05280a7013e)) (q (w 0x251614988b2814f 0x113c22687171071 0x1c6c20f87210522 0xf2454c88f692c3) (w 0x274437b83430aba 0x70c2db841f0e42 0x175c2e981c312c2 0x1ca438d841f0b6e))) (q (q (w 0x2a24395852b0062 0x267c25849618e3a 0x15741d5855904ba 0x259e01282e28963) (w 0x22c414f833d13b1 0x107c2db881109c6 0x18dc39488e5084a 0x1c6c38b87210062)) (q (w 0x1c744b087250daa 0x5324c7c2bf0e4e 0x260400e82e31132 0x135c2298191031a) (w 0x70c33281ff02c6 0x1c5c39085d70ba6 0x22660188729083e 0x135c171866d0f95)))) (q (q (q (w 0xf141e187eb004a 0x16e62aa85b90b76 0xafc15582670585 0x1f2e0fe85bb8e56) (w 0xaac2dd81c50e81 0x1f2c29f838b0d76 0x9dc225872b0dae 0x16e42e984df0bae)) (q (w 0xc4394841f0e42 0x1c9c37f87250daa 0x1edc38f41c5857e 0x256a2ddc16102d2) (w 0x940e2863f0a62 0x157411a83c50786 0x174c44c825904be 0x1c9c36a87210b72))) (q (q (w 0xc4394841f057e 0x71637f87250b76 0x13842e985410bb1 0x1faa12cc41f0982) (w 0x130633385d30aaa 0x1914327866f1565 0x63400e814d0c82 0xe0426085370322)) (q (w 0x16ec12c81c508fe 0x1c840188729083e 0x1bfc39286d50e2e 0x25844c782bf0e4e) (w 0x5361f2871d0e36 0x71620f829f06d9 0x1c7411182b70a95 0x14ac31b4259829a))))) (q (q (q (q (w 0xadc12c8724856f 0x239427e881109be 0xf9438d841f038a 0x71638e80310e52) (w 0xae400286c710b5 0x53436b851684b3 0x1aca15bc1c50e56 0x7140aa451790ba)) (q (w 0x145e16b851682ab 0x1aec15582210a42 0x11fc09785db06fe 0x1ca420f885f08e2) (w 0x1c741f2871b02aa 0x16e60e2872b029a 0x1c7c2ae82fd0339 0x3dc01f892704ba))) (q (q (w 0x14bc29a86f301ca 0x1aec03a837f0e2e 0x30c064814d1112 0x16e4443835d003e) (w 0x1ca44e88721083e 0x1c741f2871b02aa 0x2744443835d0982 0x554394841f0b72)) (q (w 0x32638e83e50e36 0x9740cec1610f6d 0x211c2a080eb1562 0x107c2e985d903ca) (w 0xf9438d81550e52 0x11ec29582bf0e4e 0x130638e85b90192 0x145e2dc844b0a2d)))) (q (q (q (w 0x22940ea8a030235 0x1e404f80a70112 0x145c03781590a42 0x176c15584c109be) (w 0x222435d82210192 0x714395814d0dae 0x1c6c0aa8729083e 0xada053c71d07ca)) (q (w 0x29c39285b90896 0x1874500845f014f 0x13f42ee40c9814e 0x137c111854d0592) (w 0x9dc459881104ce 0x102439485b70bae 0x2a7c053861d0dae 0xafc064809f082a))) (q (q (w 0x32619781f6813f 0x29c29183f1014d 0xfc43e6414d8e56 0x53404f863682ab) (w 0x2ec01684e8838b 0x112c05386d707e2 0x1b9c0a681c51162 0x71620d836c8177)) (q (w 0x7120fbc3e50e35 0x3ca0e2c14d053e 0x1bac10380f5012e 0x5c432686550cb6) (w 0x1cd425984e304ae 0x26ec26d899309ae 0xa7c45881f7038a 0x2ac4472833d053a))))))) (q (q (q (q (q (q (w 0x1c8405d871f0e06 0x1c9405384750e2e 0x16dc15f8727013e 0xbf404bc14d0dce) (w 0x241c16b89c08177 0xe641838a7715b2 0x14e426f803107e2 0x29c36b87350dfe)) (q (w 0x1c7c04b82f30e4a 0x2ec558814d0e06 0xdfc15f8727013e 0x1ca420a836c838b) (w 0x5bc0e28031111e 0x154c2f880a70966 0x1c0c04b82f3095a 0x27c05d8ab10e3e))) (q (q (w 0xc60a682bf0e4e 0xc204bc40d12ed 0xa34018409f9092 0x2ee1a08836814f) (w 0x1cda0a6c0db0fd1 0x184c21d41c58932 0x229434389f083ef 0xade218887e851b)) (q (w 0x1215fc2a71149 0x14b216bc2a910c2 0xc1e3a0821d0f52 0xc21b6c8af1139) (w 0x27144d24297852e 0xf9621e842d08ae 0x123424984550e71 0x119c064440995b6)))) (q (q (q (w 0xfd42cc88188877 0x27d443886aa88af 0xecc4d487e11426 0x21540a488e08983) (w 0xa7432884c10eae 0x1cfc3bc85f3053e 0x1c3c116891f0b6e 0x5a43ef87708a2f)) (q (w 0x21dc1f145218e1e 0x145c22586310af2 0x1d5c42a8145083e 0x148411685b70982) (w 0xaf42d385a30b4a 0x18443c586090f1a 0xc361de830c8983 0x145e06c80d30d55))) (q (q (w 0x8a2290c0d90f49 0x28d422b87650982 0x99411444c1852e 0x32c0cf44c18982) (w 0x15a42b18a94833f 0x16641fa85a88a47 0x1d5a260c4c10a6b 0x25d4258894f0cd2)) (q (w 0x24140f684710f16 0x1e6c2ce87f701c2 0x3b40c741ed82d2 0x38c072877f0f92) (w 0x5a440687f7053a 0x182c0f6878d0a83 0x1cfc3bc82670e1e 0x7b63b88789047a))))) (q (q (q (q (w 0x26a22a6c1ef0d55 0xba4509844315b2 0x168e1f683b30606 0xd7c45883670131) (w 0x107c34988a90262 0x291c1e483ad0846 0x9c150801d0042 0x294c10480030002)) (q (w 0x1934321863d0cb6 0x179413c86510caa 0x257c46680cb1082 0x168c3ab45a5845a) (w 0x1dc439f87790b4a 0x11643ec45a38f16 0x253c2b888f08b4b 0x169e07380d301fe))) (q (q (w 0x21e42b089a9130d 0x1f042d386ab0a42 0xc7a290c3ed0766 0x6042d1431f825e) (w 0x185c53745a38f1a 0x2af43b245a787e2 0x1d42d3805b0d92 0x1f1422581610332)) (q (w 0x65413487950dca 0x17343bc879b12be 0x21040df81450196 0x76c0f445a78bca) (w 0xa7c0f0850b02de 0x9cc49a87568b53 0x1f244208273817e 0x179413982428b73)))) (q (q (q (w 0x14844614273845a 0x1e5421285a70896 0x16a42e687791196 0x9cc2dc822d0ee2) (w 0x16ee15087488b4f 0x7a22d3c5a703d9 0x784285816f1226 0x12a421241e1853e)) (q (w 0x9cc0f088cb0dca 0x173411687790b72 0x1dc43c685a30b4e 0x1aaa0f4c4c103da) (w 0x284c43c87c707ce 0x7b61f683b3121a 0x171c23381050fa9 0x21e40f689a51386))) (q (q (w 0xfb41d9890d1426 0x137c4e741058f36 0x1f2442381ed828a 0x1022254c78b083e) (w 0x1d944ba83f107ca 0x4143ab80cb0952 0x9e449b4105920a 0x7a608281e887cb)) (q (w 0x1a4a204c79b11e5 0x10441e2880706b2 0xeac3ab80cb0bca 0xbf442c83df129a) (w 0xfc439f87790b3e 0x102430b845f0f16 0x77c46543df8f1a 0x102612e825b1222)))))) (q (q (q (q (q (w 0x19844cb877b04fd 0xd0401384090e92 0x8fc11683c7078a 0x198c15445a3837e) (w 0xeac1f4844b0ef6 0x3844b487570b46 0x9cc2cf82fd0812 0x1cfc3bc85cd0b72)) (q (w 0x32c2544273845a 0x3844b482a98eae 0x99c34688d08953 0x9740b0823d058e) (w 0x9cc254825b0536 0x2b5c0a545a3845a 0x9dc37687f1018e 0xa7432886430b46))) (q (q (w 0x12a412e825b03be 0x9cc3c5861f119a 0x4143c683df0eca 0x130439f877903d2) (w 0x9c3524105845a 0x7a63e488470792 0xf5c12e81df1061 0x24143c641df845a)) (q (w 0x1674233884e84e7 0x2594015831287bf 0x1f9c01e839104a2 0x1aac3cd8907134a) (w 0xac216887e8057 0x117c14587a10822 0x7bc082803111ea 0xbee17d83108057)))) (q (q (q (w 0xc2015c3f10055 0x1e6c14044a9829a 0x93e12782819596 0x1b241a7812f0999) (w 0x163422383ef0bc6 0x11bc234861f134a 0xf9c07487fb0896 0x1e844ee82ff0f82)) (q (w 0x93c05f87650f36 0xac018828b0e1e 0x1aaa127c4c1020a 0x9340ae857d0fc2) (w 0x9362c887c30492 0x11bc23483ef0021 0x1e8452887c10d92 0x93c47a824d017e))) (q (q (w 0x1d9408280310516 0x1e84511424d8056 0x11c42ce83e715c6 0x93e47a85910f36) (w 0xe3a1a7c5911445 0x120448184830706 0x4bc528876310be 0x1dc430586c902d2)) (q (w 0x44506833907de 0x112c23784690396 0x1cfc3bc803b0f82 0x1aaa1f3c78d0e1e) (w 0x93c1f387a1069e 0x934130828b11ea 0x41401884c10f12 0x1d5a126c02b0eca))))) (q (q (q (q (w 0x414018824d029a 0x441f786c8829b 0xa02126c3590706 0x93e082803111ea) (w 0x44c08489290249 0x1ac04286e9014a 0x1e8452880e90d92 0x4b2084c79b017e)) (q (w 0xe543d4801108d2 0x1ba405280ab00f6 0x3a4035808507de 0x57403880388227) (w 0x1e6c08986ab05da 0xd3c018403991ea 0x18fc36885148503 0x1cfc3bc8389049a))) (q (q (w 0x265c139878a849b 0x12142418887083a 0x19fa139c73f0ef2 0xe241c1824d07fa) (w 0x1d2414086ab04e6 0x255443288ff0186 0x4bc0328a510e7a 0x1c3c08480390d92)) (q (w 0x1d5c14588f5049e 0x1cfc3bc814d07da 0xac3b281050062 0x52405d86a48057) (w 0x4162e9881b0792 0x107c2ae85551466 0xde4092410993be 0x70412341258252)))) (q (q (q (w 0x93613d885b029b 0xfa2084c0cb0211 0x1eec1e2424f920e 0xa4c294802a84e7) (w 0xdec4394281827e 0xd3e0d389b70a4e 0xde612180c10c65 0x2aa21c1c4fb006d)) (q (w 0x1b843b443e788d6 0x21e43ed83d2899b 0x10f4216800a8a4f 0x168e06b87e28b1b) (w 0x12c18c8543136d 0x126444f857f03e6 0x15fe4a98a0a8a87 0x299a2d3c6191459))) (q (q (w 0xecc2fd45b984ca 0x2afc18c45db8b0a 0x150a18cc317097a 0x12642cb805710fa) (w 0xed44e64057947e 0xbe617c88ea8a87 0xc022eec8911391 0x126435f4301918a)) (q (w 0x224157812a8be7 0x45403d89e08bf7 0x4436d46138bf6 0x220c0164633934a) (w 0x193e0058a0e8c6f 0x12602480530631 0x161c2cb82630b5d 0x10b431943198062)))))))) (q (q (q (q (q (q (q (w 0x18ca2cbc43d14d2 0x12642ee45af802a 0x146c23687f88bbb 0xc661fa83188c67) (w 0xae2327c0110c9d 0x293451046638a0a 0x199e03f886512aa 0x1b42334c63f0a29)) (q (w 0x1a3622789970cce 0x10ce21984470b5d 0x111e1fa8611147d 0x16ba308c0e114f5) (w 0x182451f46a59386 0xd2c44a815e8d67 0xe0c01b82e70bba 0x1acc2dc8057034e))) (q (q (w 0x160c2238319047a 0xde2c185a70932 0x27d420980b905b1 0x204c3184057879a) (w 0x2e6065841f045a 0x1bb201bc3f5006d 0x8b403f891f0352 0x69e21c87da82bf)) (q (w 0x3220d4c44510f1 0xd41e840c98b3a 0xd62e1842f0b16 0x123218cc28b0061) (w 0xfec23185350b2e 0xe6445b43838c36 0x118c1c1845913ca 0x1ae21c1c61b07f6)))) (q (q (q (w 0x19145294399825e 0x17243a043d18c5a 0xfee304891d09e2 0x276c2708995024d) (w 0x1c542db895f0caa 0x1b4c385870107f6 0x9dc35c80370e12 0x1c3c0cf827904f6)) (q (w 0xfee1c187070a6a 0x248a209c28b0ff9 0x1c24369828b10d2 0x1c5429a870f006e) (w 0xc413185870b5a 0x3a4374444587ea 0x28ac16189d7010a 0xa2c22282370546))) (q (q (w 0x1ae41fd803104c6 0xe0c38386d3025e 0x113c226832a8547 0xcae20f848112be) (w 0x1c541fdc6091031 0x166413d82790656 0x8a41318031033e 0x1c2438587010546)) (q (w 0xe0c38383f5006e 0xfea131c5350e1e 0x25ca151c3f50b2a 0x1c1a195c12b060e) (w 0x1c221fdc383025e 0x14d4387803710d2 0xcaa222c2a30e2a 0x1ae4045836b08de))))) (q (q (q (q (w 0x110c21883fb13ca 0x1c142e683830da6 0xc32195c44504c6 0xba4382430d8b9a) (w 0xbbc05b436b84c6 0x1c141b585da816f 0x28a177c32b04c6 0x10c4240844b120e)) (q (w 0x1c1c36984150886 0xe0c131870505de 0x16641d987e08147 0x1f6c18680d90d36) (w 0x1c142c285350146 0x1c4a051c3f504c6 0x28e1fa80a3146e 0x1c8a131c3030e09))) (q (q (w 0x11c4387859d0da6 0xc36221830285df 0xc411580e10b01 0x11c420988bb055a) (w 0x20941868705083e 0x8743a088a50556 0x1ae403e80ad0422 0x1b4c385837f0716)) (q (w 0x1c54482871305de 0xc5425b87b68457 0x112c30582e70b66 0x1c1420f847f11ae) (w 0x1d041558825061a 0x2b40fe8211043a 0x167438986d300fa 0x87605187110a56)))) (q (q (q (w 0x222420a841f04c5 0x876389821d0d72 0x21e43e380550d35 0x1c1422583b307da) (w 0x2224097841f0906 0x8741a4839d0d72 0x1c4c177859d0456 0x181202ac715120a)) (q (w 0x3e438280bf05ca 0x22240978415083e 0x110c1f687c6843b 0x11c4073885c8457) (w 0x1c434d82638556 0x16c10e86b900d6 0x241438982ef00aa 0x179401840558e2a))) (q (q (w 0x99a10ec2770516 0x1a1c161811d0f42 0x87444486b900f2 0x14843828449083e) (w 0xdd413180e90d36 0x14ac23a86d30556 0x11b405189050e26 0x1792145c2ef13ca)) (q (w 0xc42ae84e311ce 0x2fc3d089df108e 0x1a6c3008079022a 0x384074812b043a) (w 0x180c382841504c6 0x2b3c40183e70206 0xee42e384670556 0x1c4c38580550516)))))) (q (q (q (q (q (w 0xbbc295859d120a 0x3fc09240558e2a 0x4ae10f8948824b 0x12443d783cb0b2d) (w 0xfc415584650c1e 0x1c5402a87070a56 0x5bc0b883da843f 0x87c213870e82e3)) (q (w 0x1c5402a87070c1e 0x1ae4149869480ab 0x1b4c4e883890e26 0x23fa10fc9ef0e0e) (w 0xc8c4a58a4d00ba 0x1c04242821f003e 0x154481852b0e16 0x14a202ec9ef0e0e))) (q (q (w 0x17420f87130526 0x1c1c38283590da6 0x41c0da421f93de 0x153c43981079102) (w 0x1ae4113808b158e 0x27bc38386d3025e 0x87e06e821f0726 0x2b1c4398519020d)) (q (w 0x1ae4113808b06fa 0x27bc38386d3025e 0x107c02e82f70726 0x1c1410f86150e26) (w 0x27bc383835901ba 0xa04389405d88de 0x41e40289e481bb 0x154295825301b9)))) (q (q (q (w 0x41e105810681bb 0xeb420380b313bd 0x70c32a87d10c76 0x204420188d90f2a) (w 0x17ac0838713083e 0x174385870101ba 0x142c28489ef0e0e 0x9b445440b380aa)) (q (w 0x20e206ec6f70abe 0x87e295870b0e02 0x107c05d80eb0791 0x20e44e889ef0e0e) (w 0x1424295870b04b6 0x70c06e855d0bda 0x12ac201841f1022 0x1c1c059844d0bd2))) (q (q (w 0x376380805513de 0x17406e81070e25 0x2034372892e81bb 0x107c40884030386) (w 0x17a406e81070e26 0x1c2c28580b30bda 0x1544f7870700ba 0x1c2427e8a0c8167)) (q (w 0x2ec41c40b38166 0x1c2c54c40dd8386 0x3742d5425b80aa 0x113c22681c304b6) (w 0x2044458840311ca 0x41c389841f0b6e 0x14ac38587010166 0x1544f7870700ba))))) (q (q (q (q (w 0x37600282528167 0xc0a083c1c3043d 0x41c19c89e50862 0x175c059870500ba) (w 0x41e02a85b70ba6 0x79c3268689063d 0x22c4240847f0f2a 0x14ac385844d0e9a)) (q (w 0x1c1c2e985d70386 0x87e02a85b713de 0x41c1af844f08fd 0x1544f78707043e) (w 0x1ae41138ac6820f 0x27bc383839b025e 0x4bc46a86b8843f 0x279415b80d90d36))) (q (q (w 0x27bc3838871043e 0x366059870500ba 0x137c2a583a70731 0x9dc45285d50426) (w 0x258c45884fd01b2 0x1542db86d3089e 0x27bc3838107082a 0x1f6c2b480bc81b3)) (q (w 0xa3c04040bd81a6 0x45e19482b7022e 0x3e407980610e91 0x1ae40978117017e) (w 0x40c05e869b11aa 0x106406c867f076a 0x1c1c38584210e02 0x1c14083841513de)))) (q (q (q (w 0xbfc18940618166 0x1a6c05f80f900b6 0xb943e383bd043e 0x105403089e50736) (w 0x1740598705020e 0xef410f886680c3 0x1c1408384150f8e 0x93406e40bd8166)) (q (w 0x36c079803108f2 0x28542108419017e 0x38405e89e5076a 0x154385870100c2) (w 0x41c4f7870701b2 0x21e402e80b30e0a 0x1c14083841507da 0x1f0402b40618166))) (q (q (w 0x24d44f285c308d2 0x162c1d983ed0f7a 0x1c143698713156e 0x15e02e80b300c2) (w 0xb343f480db04cd 0x22242eb86b904ee 0x11d430f85b70da6 0x15c38785e70b9a)) (q (w 0x1761c680a300aa 0xfdc34d858f034d 0xfdc205805d0e0e 0x1c1a030c05d0e0e) (w 0x176030805d03de 0x17602e83a50e25 0xb841e18833078d 0x231438383ab062a))))))) (q (q (q (q (q (q (w 0x26ac2b7824f0076 0x1b4c385870112f6 0x167c17e805d0e0a 0xc941b783770932) (w 0x28340e58359065e 0x15c05187110c16 0x14fa01dc0550bce 0x1faa030c5071286)) (q (w 0xc205ec41f067a 0x29a406f40d981b6 0x14fa06dc4390b1a 0x3e206ec507127e) (w 0xa540184107803a 0x53e0a78030822f 0xc2109c24b0061 0x924018421f84a2))) (q (q (w 0x37e11e80de8493 0xc2125c5910061 0x34401840d781ae 0x946130803081a3) (w 0xc211bc2370061 0x56c018415782ae 0x5760ae803082b7 0xc212dc8c90061)) (q (w 0x1c64018426191ea 0x9b64d1803084cf 0xc2145c9d70061 0x8f44b5410b8216) (w 0xab64f08030852b 0xc215bc7d30061 0x228c01842ef94aa 0x35606a8030861b)))) (q (q (q (w 0xc218fc7370061 0x8e401843298f42 0xcae3c180308473 0xc2197c23d0fe5) (w 0x168c01840398072 0x7160e2803086d7 0xc21c1c6130061 0x8f406d40318826)) (q (w 0x8f607284dc81b7 0x26ea1c6c4991211 0x16dc2f8825306ca 0xe663a480f486cb) (w 0x16ba1cdc4d90d6d 0x27ca1e5c4310886 0xf6e116825d09f2 0xf6a1fdc0c71555))) (q (q (w 0x5240a3880d053a 0x101e09d899487b7 0x14ca209c42511f1 0x14ec0b5826b127e) (w 0x22c4472885b1326 0x1d120b5c5b7067a 0x2022175c06b05d6 0xfc44c543918722)) (q (w 0x1116130854c884f 0x26c41c888590191 0x124a064c45d0922 0xfc43eb88b914f2) (w 0xe2c532444795b6 0x16744bf445986fe 0xe0c2fd809e88c7 0x21e40698326813f))))) (q (q (q (q (w 0x171c23385f88707 0x29c29444658b3a 0x12460e58a0c88ff 0x107c1e480bb03d1) (w 0x23ec0f440bb8b6e 0x1bd449241e9908e 0xc6a0d5c1ab0d96 0x18544a244ab95a6)) (q (w 0x78c0f3880c896f 0x132c0ff853f03c7 0x13c62ab85d489bb 0x2852285c1ff1491) (w 0xba40398029065e 0x1b40e68010865f 0xed414a82dd11c6 0xf3443c87db0af2))) (q (q (w 0x736174858f159a 0xa5416e83930be9 0xba456683b70c9e 0x441c982fa852b) (w 0x5c09787ec85f7 0xb6c3588311074e 0xa5450a80bf01a6 0xbec21c8415159a)) (q (w 0xba40e684430862 0x5c19784aa802f 0x5e17481cd0862 0x193c17d830d0659) (w 0xef450a85430af2 0x3542c78acd01b2 0x5e1f682e9002e 0x3561db83b50c9d)))) (q (q (q (w 0x1d120e6c56d12f9 0x163c20581a7009a 0x10a41c883f705d2 0x2502026c0170ece) (w 0xbac18940d381a6 0x22c49d830706e2 0xfbc06a41a7872a 0x69c1e583cd0a4e)) (q (w 0xba42c78acd01a6 0x4bc36580170f12 0x3e4069c3ed009a 0x3563f4805b017e) (w 0x1b2c045830708b1 0x120444484850896 0x3540698acd0796 0x105402680170f12))) (q (q (w 0x18c07c404d8606 0x2ae417b831681a7 0x354174830307da 0x69e1ca85ae81ab) (w 0x23a14ac15b043d 0x28c388408f81d2 0x177c13b85e485d7 0x17438286170216)) (q (w 0xe1c33a82f48217 0x131427f853906c6 0xbec26f818885f7 0x16d4023810b0e0e) (w 0x131407d889d06da 0x1c0438580a30e22 0x11e09387130b12 0x1c1402380b30e1d)))))) (q (q (q (q (q (w 0x472023c05500ba 0x4b2051c07901ae 0x25ec0bd848f0536 0x72c1bd81611356) (w 0x167c50687b705fa 0x17438280b30932 0x26aa07dc0550bce 0xfc437883910602)) (q (w 0xbf42cf849910b2 0x11c07d87088217 0x3ee17e888c808f 0x15d42f18a730259) (w 0xdec143897b07d2 0x1b4c2c486bf13ca 0xbf42cf84990896 0x3ec3db8a0d03e6))) (q (q (w 0xcf42d840fb808e 0x2394226844f1022 0x15401d870f0b6e 0x107c380870b0166) (w 0x3ec389805d0e0a 0x283408584fd0e0e 0x214405740fb808e 0x122a0bdc4ff01ba)) (q (w 0x107c383844b0746 0xc320c4c05d0e0a 0x24c073869b0bca 0x7bc20889e51002) (w 0xd641b084ad092a 0xfc413e805d0e0a 0x1c3c27f80470896 0x17444dd80fb0e12)))) (q (q (q (w 0x62438784ff02d6 0x108c1ff870707e2 0x11c380870b083e 0x3ec384805d0e0a) (w 0x15640b883c48127 0x11441b084b3095a 0x1c04447839107fa 0x1a5c295805d0e0a)) (q (w 0x2654383870b0c9a 0x1af4135829f0caa 0x1c0438584ff067a 0x20442db85d70386) (w 0x5c602b870e82d7 0x1c24023809302d6 0x764057409381f6 0x1974371416b927e))) (q (q (w 0x193432b84730ce6 0x76644787068313 0x14e4103837f0716 0x19340c4865b152e) (w 0x1c1427f8701084a 0x11ca0c4c70b00ba 0xc741ae8539084a 0x135a0c4c4ff0312)) (q (w 0xf12103c35d0dbe 0x19b42ac83c312ce 0x13fc23b8997103e 0x1ec41bf81d904fb) (w 0x1c0438584e5037a 0x17438284ff040e 0x1c1c1c3827c837b 0x6f429c837f111e))))) (q (q (q (q (w 0x1c14380870b040e 0x17c20dec4ff00ba 0xcfc3428405053e 0x5ec0b5835d152e) (w 0x1c0427f81bd0312 0x3ec384804702e2 0x1272023c03b0126 0x11c175409392ca)) (q (w 0x57410f404780aa 0x97c0b6892e81f7 0xf5a0b6c0e51222 0x7a021c80d0086) (w 0x87a0b8c3c90676 0xa2c01c417b9076 0x222435c86d30226 0x11c20a80b30e1e))) (q (q (w 0x224a01cc05d0e0a 0x190427f8a1b0ce2 0xb844b8814b0e12 0x6fc01385550ab2) (w 0xf141e487f5028a 0x105401c80cb1086 0x154059870f008e 0x162401d805d0e0a)) (q (w 0x11342ac80bc8073 0x13fc0938a1b103e 0x72c2708a0d0e12 0x1c4c22485b71022) (w 0x1c04385803b0072 0x1c3c23a8047082a 0x1c1402a85e70166 0x138c54c403980ba)))) (q (q (q (w 0x1c2c40887ef11ca 0x1c3c27f8047082a 0xe4383810b0e12 0x10fc389403b80ae) (w 0xe438380470076 0x10b44f2403b80aa 0xe43838047087a 0x13844f1827280af)) (q (w 0x154387881109fe 0x1054380870b0166 0xec065810b0e12 0x10fc389805d0e0a) (w 0x1c1c02b8359008e 0x2fc10f40398072 0x11e2e280308077 0x2b8a02ac6fd012d))) (q (q (w 0x5419b80110016 0x167422e81d103ee 0xfc421583a300aa 0xe4445a40558c2e) (w 0x185c1f8842b00aa 0x15e1ed884080ab 0x17614f8a6b1019 0x188a04bc41f108d)) (q (w 0xf02059c0e301ca 0x2cc43589af007e 0x2f652986410c8e 0x42e14f88cd1581) (w 0x2f2089c2fd08c1 0x55c01c40bd845a 0x60455089b882af 0x62614986070b42))))))))) (q (q (q (q (q (q (q (q (w 0x1aaa0cdc19b0071 0x112c3bd41bd93de 0x76600b874e83a3 0x7de30d86090ed5) (w 0x11b45028573072d 0x9f606b821e84e7 0x2462145c26b12dd 0x241a175c46f08d2)) (q (w 0xbfc1d987bd006a 0x38c0728066806b 0x2a17dc0f301f2 0x2484056840f0692) (w 0xaf4160811d022a 0xa94164411580f2 0xa7c52742a58c1a 0xc4e270892a857b))) (q (q (w 0x279a07dc0d701f5 0x34408c431785c2 0xe0417a40d181fe 0x24c2c487b48233) (w 0xb7c355858909d6 0x115422d83368127 0x151c3f287e6863b 0x105440884df093a)) (q (w 0x284350861d0912 0x4fc173869f063a 0x1aac57483f10746 0xb640d7896505be) (w 0xf24065824a8143 0x107c3cc84df093a 0x1ac41708acd0d3a 0x259451e869f0142)))) (q (q (q (w 0x28616c86ab05be 0x21341e482770075 0x50420f85ab083e 0x24e049869e8077) (w 0xa120a0c3a30721 0x3641b541af8476 0x8ee22f82ea81b3 0x10ea09fc13f0a51)) (q (w 0x166c31942858b3a 0x3261f880c885b3 0x142a175c4cf0d45 0x133c41c432f898e) (w 0x5ae0ee816a866f 0xea20eec5070cc5 0x166c42b433b88d6 0x74e2e681d286c7))) (q (q (w 0xe216ac2d505ad 0x86401c4217842e 0x86e10d80388433 0xe20a8c1510071) (w 0x83401c414f829e 0x8861108038841b 0xe2111c2230071 0x94401c426584ca)) (q (w 0x896112803884a3 0xe2107c20f0071 0x1bc01c407580ea 0x1a6034803880df) (w 0xe2036c06d0071 0x5dc01c417582ea 0x5e60bc803882ef 0xe20a9c1530071))))) (q (q (q (q (w 0x1cc01c415982b2 0x65e0cb803880e7 0x5f201cc1990071 0x36c1e6417d8302) (w 0x36e2c786f907d6 0x12fc25c81f302f9 0xb6c16f81818b3e 0x174c0e182ea8333)) (q (w 0x107c20181e705af 0x22c412988d90ef6 0xdae2db844b0476 0x107c20188d905ad) (w 0x1dec0f389ef1232 0x1aac1e988b104a6 0x16dc1968333064e 0x158425841e78126))) (q (q (w 0x137c19b849b0dee 0x286c22685d30386 0xb5e2db841f0806 0xdb61f881410621) (w 0x5a41b582d703cd 0x24c1e982df059e 0xdb448c81990d5e 0xcb419980a105b6)) (q (w 0x1aac00b869d064e 0x126c26f81e483cf 0x1fdc0b4824b04ba 0x167423883e901c2) (w 0x246420f81e70d42 0x1abc00b869d06da 0x1aac05082df0332 0xccc19382dd05b6)))) (q (q (q (w 0x12820ccc093065a 0x1a820f2c24b02ae 0x79e4088277054a 0x5140a984df13da) (w 0x79404984a10936 0x1aac11182df0142 0xb3e0a28842854b 0x137c27781e70bb1)) (q (w 0x107c11182cf093e 0xb7c05081e50d56 0x285c1ea41e78126 0x51416e82a5082a) (w 0x2840f2858f0942 0x79e16f81e70d3a 0x187427787a90a45 0x9dc0a284a1093e))) (q (q (w 0x8b406582430f92 0x79c35880db0d3a 0x28416f819903ca 0x36e19682dd0d56) (w 0xb6c050836d0d61 0x1aba0ccc1e70666 0x36c0cc84c90302 0x206206dc2db05be)) (q (w 0x18a42cc83f50a8a 0x28416f80db0e8a 0x1aaa06dc2db0d56 0x18745004181802e) (w 0x107c358831d082a 0x24c06584df108e 0x36c09e849f09da 0x12e20ccc6ab0142)))))) (q (q (q (q (q (w 0x1aac287883f05b6 0x20820f3c6a105be 0x1aac0cc869d0c32 0x6060c0869c854b) (w 0x163c25142cf8332 0x79e2cd81e685af 0xb6e3a283d30981 0x128c26f8143012d)) (q (w 0x92c06d813d0076 0x24c16782df0142 0xee0c081bd0d62 0x1a82049c4df012d) (w 0x7412240a183ce 0x3e206dc0c701ea 0x1574310413d892e 0xf1c1a082e28287))) (q (q (w 0x1bac1ee862c8303 0xfa418483e283cf 0xb1612882c485bf 0x113c23b80dd0fa1) (w 0x4d206ec5b70842 0x23bc16b42338466 0xc04016803a85af 0x283424c81cb06de)) (q (w 0x1d7a171c2fd0b3e 0x1d3a180c1690f6e 0xc2605f80cb0fd2 0x13f42ad88151271) (w 0xc760b488ad1216 0xc9e24c815910d9 0x1cc45618a611159 0x106c26384ff0ec2)))) (q (q (q (w 0x994114432d8846 0x28c422581268453 0x40404682da8667 0x236094812d01fe) (w 0x29c450288631231 0x1d7c3b284990a1e 0x62c26484cb028a 0x943e4418b8322)) (q (w 0xd141754025804e 0xb6e03489b4804f 0xb12175c59d1505 0x1bba162c2230556) (w 0xe2185c3df0616 0x53c0cd415182a2 0x53e0ba804b036a 0x10342758549027d))) (q (q (w 0xd060bb835282eb 0x15420fac1f51479 0x6d210dc4ef0436 0xb242e4851d042e) (w 0x65a1a9c5fd0bfe 0x2c01d414f829e 0xb3a005c0150022 0x460098009001e)) (q (w 0x75200ac0170055 0xdae0a9807b0432 0x162427b81530939 0x7240e7819a82a7) (w 0xdd41f3800a8393 0xdc62a983f8839f 0x32c42181ed012d 0x1f404385ae83db))))) (q (q (q (q (w 0x2a043c0a90156 0x3c0de40a98116 0x9220dec0130012 0x24143b440d981b2) (w 0x85c10682ac8723 0x94418c82ab0586 0x941e443938f36 0x6f60de89f8872f)) (q (w 0xb3a1d4c4fd1271 0x43416d828d00de 0x88416181eb0222 0x10842e88ae4821b) (w 0x28cc0f441118832 0x38453a41e9845a 0xfe4012863e83d7 0x1fc2dd80f2859f))) (q (q (w 0xed60a0888e85b7 0x28ea1b5c4f706d5 0x9242be832905fe 0x15ec0bd42ff8426) (w 0x92c24f849d05c2 0xc3c0e484fa82f7 0x55c0f2849d05ce 0x3c01d430f8496)) (q (w 0xe2004c0130012 0xaac335400f82c2 0x4e0cd81450fe2 0x6d42968a450b65) (w 0x11c40098217041a 0x4e2ce879b0556 0x1b403982630331 0xe2009c013076f)))) (q (q (q (w 0x1f5409681590f3e 0xb9c18a831b07b2 0xbb401d43bd8016 0xbdc1ba831501d2) (w 0x2a1217bc471077a 0x5140ac87f101be 0xd2c1a68349093e 0x158c2504315868e)) (q (w 0x180c0e6815905da 0x16bc074836f0076 0x11c42ce8315039e 0x245c0438198839b) (w 0xb0447441998442 0x66417b8217041a 0x11c4131833b039a 0x1e6c009859d0556))) (q (q (w 0x1efc0054013876e 0x181c0878589050a 0xe740d341cd8f36 0x183c06441998332) (w 0x69e05381cc8193 0xb9c3ea890d0d49 0x794186830f0afa 0xc6412d82b70426)) (q (w 0x92c0ab82510f36 0x4e009839283cb 0xb9c27a882f0fe1 0x73414285af04ee) (w 0x43e3cd8607021e 0x23e441181db0a75 0x904063827b0ba2 0x8b43e4882b045e))))))) (q (q (q (q (q (q (w 0xa8417d41db898a 0x9ec088847d0716 0x44626286ed101e 0x81c1b0897906f1) (w 0x8b452184530a02 0x1f415581ce840f 0x1f4146811c80fb 0xe40b0886b01c2)) (q (w 0x81c360822100ea 0x51408880bf047e 0x105420c842103b6 0x1cb43a9879b0bce) (w 0xac262810f0eb6 0x5fa088c0130ea2 0x3840eb812d010a 0x584406886b0cca))) (q (q (w 0x5144cc80390556 0x1d4c2f386ed0f92 0x75e03a82210026 0x28cc2eb837106f1) (w 0x173c0e741db845a 0x12cc40682f30536 0x77c0f1816f01c2 0x3040ed827911f2)) (q (w 0x1b0403a81d7018e 0x1d6c08888891466 0x1d3c3968753021e 0x4c3a884c5045a) (w 0x9ec15d40138056 0x43e37687c9101e 0x4e1c980c90025 0x86c14d8a2f0615)))) (q (q (q (w 0x119c2e385bd0bfa 0x88c09989c70016 0x4c2ce80110c1a 0xc6430682c48023) (w 0xe32008c0130022 0xee440580a102b2 0x16240a9800b036a 0x5dc0bc84990d7e)) (q (w 0x17dc17840138f6e 0x15942bd8aaf0bc6 0x17042cd84bf097a 0xbc42f14111850e) (w 0x3841b185670afa 0x584406886b0536 0x170421985af0222 0x446402828708e2))) (q (q (w 0x18dc1dd804905b9 0x216417e8113119e 0x10cc1c2411387e2 0x181c16c80090b12) (w 0x6413180a08267 0x179c3db8179017a 0x566008807f094e 0x19840b086e504fd)) (q (w 0x1194139800a82df 0x25a0ebc50f0c1a 0x225c0eb41db8196 0x75e111860d0a1e) (w 0x128426f82e10f31 0x2820efc24b093a 0x2b2103c06d00e6 0xab2056c07b0432))))) (q (q (q (q (w 0x166c24c81c50682 0x4409981e48433 0x440eb815903cb 0x1a4074878682b3) (w 0x3a10dc30502f2 0x3844d3886b0066 0x2240e785af114a 0x1e448b80a5073a)) (q (w 0x88410d82f90142 0x179c13182070556 0x284300812c8143 0x2034070829b1332) (w 0x1edc0b0817910d6 0x242f3849912ba 0x440eb81590022 0x56600481128143))) (q (q (w 0xabc044820f03f5 0x7920bcc51d02ee 0x4405082190142 0x2860c480118012) (w 0xf842ba82f30639 0x1c320ebc59d07c6 0x32c1fd80e301ca 0x1fdc2ce84b1045a)) (q (w 0x44265847102d2 0xf74270863e83cb 0x76c1fd823d0792 0x7943ba841f0196) (w 0xac11680110142 0x19e41ad82f48143 0x1994317832f1262 0x17941fd80e301ca)))) (q (q (q (w 0x289c3fb8391123e 0x1d7c3b284c9045a 0x179c05087310ec2 0x2a8c0de40a18022) (w 0x28605080110b42 0x2a0433281ff0319 0x644348853e837b 0xbf417c811083cb)) (q (w 0x14c17381ce8223 0x14740b0817d03ca 0xbf450687b709fa 0x9dc15582c303fa) (w 0x16842658aa30bca 0x442029c0a10022 0x294436484710e66 0x243c585c10196))) (q (q (w 0x14c3b280a10022 0x4442e682a88223 0x282029c0530eca 0xea2029c05302b2) (w 0x5a412f89510536 0x44602981a68143 0x5662ce81eb0141 0x2fc07980e30e19)) (q (w 0x25540c68145043e 0x28ea079c4cb10ca 0x4520d3c6ab0faa 0x69c06b807180e2) (w 0x236c48e82c301af 0x15d42bb80f303fa 0x5a413184b102b2 0x167400482ab043a)))))) (q (q (q (q (q (w 0x44412587750996 0x1c32079c0530022 0x3bc078825d046a 0x5a44ce806300be) (w 0x1d0406b891c80bf 0x5642ba85c91246 0x125c155831904c6 0x14c2ce800901e6)) (q (w 0x1dd43b480110996 0x179c08889570222 0x5f206bc13300c7 0x28343db851d009e) (w 0x255c077c2ab009f 0x4403180d70bce 0x2194061866880c7 0xe1c499801f12aa))) (q (q (w 0x107c240848506ba 0x2544298826e803f 0x17c07581ff0406 0x17e0b484b113be) (w 0x21402c807d11b9 0x1aac3ea80e900d6 0x1d04491891d00e2 0xc64130809f0202)) (q (w 0x107c265805e80b3 0x18fc00c81a680bf 0xf2411e84e10756 0x107c04b89df07ba) (w 0x1c405f805880e3 0x98409786c50012 0x7c2ce805f0556 0x11c4008805300c6)))) (q (q (q (w 0x17e06186f2803f 0x25c1e485370735 0x277c1d684cb083e 0x3bc00f40638702) (w 0x69a00fc4710022 0x15dc07d80718012 0x56413085630aea 0x132c2ce83190556)) (q (w 0x7c00880530ebe 0x1940ce818a80fb 0x73a04bc59d040a 0x16419480e907de) (w 0x2404b86c300b3 0x7c03e82ab00a6 0x118200fc4710022 0x1e7405082f30aea))) (q (q (w 0x11740eb80e108ba 0x92c08b829480a7 0x7e064801e80fb 0x172a04bc3290471) (w 0x7c015409f846e 0x25e18c8096803f 0x221c1c0805f00c5 0x17e09d886512aa)) (q (w 0x6340788145117d 0xebc2af40638322 0x44c3a840a1846a 0x32609981cc8187) (w 0x126c019835103a5 0x73c16f80710942 0x158c2b985750b6a 0x1d443fb815901c2))))) (q (q (q (q (w 0x179c4cc84cb0b3a 0x443ab82630556 0x13c00f89050eb6 0x4415585e71332) (w 0x164360404f803e 0x26640048a5100b3 0x1d3c02782ab0bce 0x1bea06bc01f0022)) (q (w 0x1d8c05980ed0c82 0x3ac39e805881d7 0x243a8816901ae 0x179c4cc84cb0e5a) (w 0x1d5c3a7804f0556 0x2a02cc01f0022 0x3a402586ef0bc2 0x126428d851d02fa))) (q (q (w 0x16417e8a0d0f6e 0x13e008804f0496 0x241f880530185 0x7c3ab804f0996) (w 0x2417540118022 0x2c412e401f8022 0x70c2e9404f846a 0xe6432840538bae)) (q (w 0x1a403786aa80b3 0x2c6217800a80d3 0x7c00b8521003d 0x35e3a4886a8187) (w 0x27fa061c4710185 0xc4402483490706 0xfb41d982fd12d2 0x2aa024c00905ca)))) (q (q (q (w 0x2a611283a10152 0x9fa055c28b0329 0x3be1218245028e 0x3c61218a870489) (w 0x263434780a90d95 0x107c02687588153 0x2dc2ed40f38f1e 0xdaa05bc4150012)) (q (w 0x15ac2d240fb8532 0x1e9a088c3b91382 0x44e51380050406 0x45e3c5841f0ead) (w 0x4ce3ba841f0ea1 0x108415c87530225 0x289c14f829d083e 0x1e0406580f08227))) (q (q (w 0x113422781130eb6 0x8b4513829f1586 0x44e01b813300fe 0x45c08982650365) (w 0xcb43af41138b32 0x13343b28229006e 0x28e405b81130e9e 0x1eb422b41138a6a)) (q (w 0x20743ae413b8b9a 0x4ec05b82a302b3 0x7dc22b40b78226 0x13405bc113016e) (w 0x4ee15382c88227 0x6d20c5c90f0119 0x4b2044c089035e 0x294a0d3c1f1106a)))))))) (q (q (q (q (q (q (w 0x19140658841020e 0x1d0c3be8995020f 0x19f408341b3883a 0x1d0c3be84830702) (w 0x11e40d941078f12 0x1ea4073818a8367 0x8840cc835711da 0x4bc365868f01f6)) (q (w 0x105c40281b3020e 0x1d9c0898759083a 0x282207dc009016e 0x13f44ae87970af2) (w 0x41e17e859f0896 0x24ec22c80ad0111 0xe2c365868f0442 0x1a32044c00906fe))) (q (q (w 0x37a0c5c41d08f2 0x6bc3438a1100f2 0xa4c49182c30362 0xa40d541b18012) (w 0x46c07f811f01be 0xa9c3d48a1100f6 0x62c52186cb0362 0x1d0c3be84151546)) (q (w 0x3ec00487590526 0x2dc3b381130f12 0xa614984150f9e 0x105401487550f21) (w 0xafc0944029816e 0x2407380ff10e2 0x1d9c01480f281bf 0xc9c01d4029816e)))) (q (q (q (w 0x2de1d9859f1432 0x21e406f87d507c1 0x205a06fc00907da 0x37c487822b0d6a) (w 0x37e1f68879127a 0x1eac03c806f0519 0xa3c48d40f38012 0xec028846281f7)) (q (w 0x11c41558263127a 0x15cc1cf893c80a3 0xee42d281110ac6 0x44e1f88411076a) (w 0x117c0148adf082a 0x141c429411b8052 0xfc41d18492823f 0xa408d861d082a))) (q (q (w 0x186c1f9848c8237 0x117c014811b082a 0x1bc49040298052 0x22c096893d00f2) (w 0x1ea44e5406f8442 0x3fc0d780fb036a 0x1b2c347819901ce 0x20140448485025e)) (q (w 0x1d9c00487890052 0x6aa03cc0d50eb2 0x22c03787a900ea 0x11bc242812f0d96) (w 0x1d9c3c480290112 0x1e600480791306 0x1202044c0e707d1 0x21a416440d5880e))))) (q (q (q (q (w 0x35409786cb0442 0x9dc13c827b0caa 0x257c0268759033e 0x1d0c3be80290ee6) (w 0x11a402440d58f12 0x2a3a07dc94d121e 0x1b2c3478221015a 0x9dc443837f0716)) (q (w 0xfa208dc009033e 0x2942bc81230242 0x1ec17e868f12ba 0x88416487a9069e) (w 0x9dc08d812f0d96 0x167c07d8759033e 0x1e3c2f3861f01aa 0x243b3878900f2))) (q (q (w 0x3562388520814b 0x144079806f0795 0x4bc36584710556 0x1b2c110893a80a3) (w 0x98c443837f0716 0x3ce3c480d50eb2 0x98c19d80690331 0x3cc09786cb0556)) (q (w 0x1e43c780d50eb2 0x2943c8859d0ece 0x11c413180b680f3 0x26840cc879e816f) (w 0xbf43778375025a 0x35613182ab08e2 0x1d641318207106a 0xe205bc791016e)))) (q (q (q (w 0x45401980d50c22 0x43401d88a506a6 0x88410d817900d2 0x1d6423882ab04c6) (w 0x2dc09780510d96 0x2943c8859d00f2 0xce0048767045a 0xb64c6802d1309)) (q (w 0x1ea42798a930345 0x201409d82c90dba 0x18541498223120a 0x14600480330416) (w 0x110c21889070059 0xb600480df07da 0xba034c1a70121 0x542017c0091406))) (q (q (w 0x49401d407980e6 0x23c0bf8079127a 0x1d642248069005e 0x40c36e806f121e) (w 0xb4111890f0252 0x1b2c34780ac80d3 0x1ea444381ad06fe 0x12044ca833900d2)) (q (w 0x195413b8743106a 0x9e43b9895f04f6 0x1d9c17587910dda 0x1d643be878f0052) (w 0x2a2a034c009005a 0x11a408180ad01ce 0x2a434783a71276 0x1d9c034812f0d96)))))) (q (q (q (q (q (w 0x2402880330446 0x1e7c300843480d3 0x2c1dc88ab1432 0x17c2037c59f0a22) (w 0x1e62db8253020e 0x245c05688350119 0xa6c03783a700ea 0x1e44111890f00f2)) (q (w 0x243ac878f05d6 0x19544ca848080df 0x23c14f8078811f 0x1d0c3be806f0672) (w 0x1e44376827b04f2 0x1e3c014876705d6 0x222037c0090eb2 0xe9c49d83b908d2))) (q (q (w 0x1bc09786cb0152 0x1a42cf80fb05fa 0x14401982230ece 0x9e413d865080a3) (w 0x32c016875880d3 0x164a016c03300a2 0x22c1ca830710e6 0xa4c36e890f1546)) (q (w 0x1b2c1ab8009100a 0x1d9c3ac80cb14a2 0xa0a019c02d009a 0xcc30f80091546) (w 0x1d640658a510d96 0xce016804d0ece 0x1eda028c2930191 0x16cc0428a4502fa)))) (q (q (q (w 0xb0c4918211060e 0x11c4155859d1546 0x1e3c0cf82770012 0x2944365803300a2) (w 0x1d9c02687590196 0x16743d94033805a 0x2455184b680a3 0xa4065810480df)) (q (w 0x1bc3c785b70a56 0x9ec00482eb0f22 0xb4037878f033e 0x1343ac87670066) (w 0xce149813e805b 0xfc42b781110db9 0xbb4243831a809b 0x24f403984470226))) (q (q (w 0xfc422f8411009a 0x1be0168adf005a 0x1ea203cc0090369 0x2441340898012) (w 0x23e00488a48117 0x1d02048c0090599 0x2448340a58012 0x2b600489228153)) (q (w 0x13a205bc0090e45 0x2437440c98012 0x37e004815481ab 0x4aa079c009049d) (w 0x2425b40fb8012 0x416004847e8207 0x23201ac0090069 0x24009408d8012))))) (q (q (q (w 0x41e004814e8027 0x1dca004c00902e9 0x38407387f705c6 0x111c30783f1009a) (w 0x117c01683f10822 0xb2026c06f005a 0xb1a016c04d13de 0x13604582170112)) (q (w 0x1be0b2816b0321 0x29202bc16900ad 0x146028891d0b92 0x1fa2086c2290059) (w 0xfd41d987e10a2e 0x15c3ad41138b32 0x1e4c3ba87810226 0xb403f80371472))) (q (w 0xf2c2934113821a 0x16141d989a90fc2 0x79a08ac3f50b32 0x141c32a83fb00fe) (w 0x46e13c822d123e 0xf141c083870e5d 0x1218a72 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,314468809833471633322033012780),(3,1805979735667294212),(4,140754468872423),(5,14631420108),(7,792723703497818151),(8,140203840405625),(9,9335160513812784726056),(10,1745008),(11,1974485),(13,468400752277233669),(15,17114497145),(18,4630945797),(19,4132561616001506328620),(20,8053825589),(21,1966192),(22,16643981365),(23,8117486230121957654672),(24,16778747956),(25,2072817),(26,1139532766012678343),(27,2040039),(28,792724804889280552),(29,9798992004),(30,122060287819955),(32,66498447197157975984832644),(33,4161183751),(35,16980074548),(36,127008224485581),(38,140750106329128),(39,2550308883),(40,140754602655889),(41,68727664771117),(42,16980385918),(43,38387305946425598014824489),(44,262463237744553761983762071556),(46,69827176079407),(47,2535600816102031415772730137845792),(48,4685981958661032509487),(49,40546038005526804872788159159674912801),(51,19948751844240868136501252),(52,14610384314609596538926),(54,9195020328),(55,4685941425711475925000),(56,9076879070235553054852),(57,9195003944),(58,9731907624),(60,12483674284),(62,97868145918004),(63,67),(65,1216014784571498502),(67,72543592894139377095082119),(68,1564844),(69,17181376688),(70,8191210147224308711544),(71,1548462),(72,140750106329233),(73,1067421837673799700),(75,1080965074632187956),(79,9076897086833690107956),(80,67076786659347),(81,990895281846394932),(82,12483698833),(83,16980090932),(84,14631403719),(85,38387970060748993486766124),(86,855787295777161361),(87,554003234286264358),(88,1139532216055480524),(89,213859440975876),(91,140204243296478),(92,73752813487830726515269685),(93,314474553042857115393682931732),(94,3763518633292515835908),(97,2089081),(98,50583239565331),(100,127008492945540),(102,46732801286149),(103,25389877416324768745963524),(104,120958896726068),(105,22542136016901),(106,97316846575758),(107,1787965339506884612),(108,6936804524215174332468),(109,29140413759493),(110,1416267480067650672120021707233110163949305900),(111,123709958078663),(117,31434506514407811365134357),(119,95509714803323903571992596),(120,37480611401553047779131412),(121,9076798003243237605526),(125,140203907317946),(129,16980517048),(130,16980516916),(131,56221839806623085169639464),(132,4612190474917672034345),(133,14905541237436584550453),(134,8053497896),(135,37782842811416859837104132),(136,123709756735638),(137,1144046255069921333),(138,136905305530481),(139,9298239993615932465245),(140,12027786096148270866438),(141,172884213875458018691197338424464808157190),(143,21104030014093996422269803700605632556),(144,153825908923968939997057049019374339407876),(147,572025879736934494),(153,9298194957618987671645),(154,122106193763040056035655730),(155,26643054691),(156,27381252195),(158,9297807599672186011656),(159,16980517052),(160,15101280465),(161,3136185211349763145732),(165,1315075283132653572),(166,490925348289355796),(169,139103388934184),(171,11073388584),(172,9372081013107238641757),(173,11611185204),(174,11074052148),(175,37782842842948655171092521),(179,262463237744544753136515039236),(182,3910989000341916581895),(183,1783517269981634604),(184,32039928803547739469381652),(185,10847144907794660253702),(187,127005338427432),(189,8707709969686982205492),(190,95668719894569),(191,126455515504774),(192,11953909041263882174468),(196,1148557001320996905),(201,7181320242),(202,4575269945379467411500),(203,828759099600830504),(205,828759099466383400),(206,1892391),(207,563003285440004149),(210,1806001728584532012),(212,139102718173317),(214,563003284902903825),(220,38387859393796452441759781),(222,2555863416549360395674800162676772),(226,132506654711860),(228,1067454278367510568),(229,139654084813006),(232,14966317115),(236,132506184319060),(237,563009333559468085),(238,314474553079813667132507963450),(239,8338666980381257539636),(240,69825900986415),(241,7449518127),(243,14942277077604128309252),(244,4612190472168892964884),(246,563003285909970997),(247,1843335),(250,1153060609002537124),(252,26106183779),(261,16980517069),(262,11879702568),(265,9002857885867223318580),(266,1085481871150817416),(271,9002857882567748780084),(272,11879456808),(273,16174686248),(279,68723436593188),(281,122106193763040056035655739),(283,12550823988),(285,14966947936),(286,2751627271),(292,846777896022474804),(293,2007092),(294,572025875709927444),(296,12415565864),(297,69827377741886),(298,1108007568218382471),(300,11602063196714194305989882131078354211758986969134),(301,1022420481855488052),(304,1204276),(307,73751411710888521687638037),(310,9445687830021000298512),(314,1022421581635739802),(318,9002857882567748657204),(320,2072688),(324,15101239444),(328,4686036002956072681524),(331,2039860),(336,3557031941),(337,2089209),(338,1121476580557750325),(345,508963935249285137),(350,69827176570927),(357,508963935249268753),(359,257522661627118323835727134738),(360,1010193228048634083570570797104),(361,572019282063188035),(362,314470926044023834573554679852),(363,8707854111820072910996),(365,218256615145492),(375,139103388934196),(378,179225630400518),(383,609140252658840645494329606196),(384,1008897582438883367),(385,1802453),(388,123151745196053),(390,15167692852),(393,38388006967746843095203917),(395,108310284689493),(396,1548340),(399,132506319167540),(401,15053020595190753755202),(404,131951395651636),(405,1139534963693428788),(408,262474118076930293647676858374),(409,75263491192041843467362407),(410,1787996129121157170),(411,33853944744784538091667500),(414,4612235519711716900941),(423,9372026984758473236625),(426,140203907317905),(427,16980222097),(431,69827377635407),(434,314474552821491685659863695422),(438,123709689479364),(441,131406136729750),(446,1071978770998018193),(454,134155922079877),(455,20605184100368234123130393486312914948),(459,414377898519199749),(466,2072789),(472,1751949738708197394),(474,15101296858),(487,135254628827283),(488,25692108875741371314520068),(491,4161183766),(493,38387305779774817938227237),(496,122060287819926),(498,68725651234869),(508,468430992672440327),(509,29140413915141),(513,563017030140862524),(516,4575269945378930466838),(520,123709958062285),(521,21103725760616361769645689262204665860),(530,8523726907),(531,127008694206600),(537,139104328851662),(539,68726724976693),(546,131956495908916),(553,38085074455495893286748226),(584,139654084747470),(587,1134986279256858657),(591,15839297700),(594,1843413),(596,1744948),(602,1004372544080191591),(605,135802438254779),(608,2039920),(616,544994385696464934),(620,468412297619251205),(621,69827377619015),(622,4464621016579626623017),(627,8275532637153536919841301003255852),(632,68726724984883),(636,69822545518633),(646,110621398472192531379150926),(648,16175128783),(650,32039928803546090068017158),(651,131955690741894),(656,16107946197),(658,4169450606599229218833),(662,122058542899342),(666,2040049),(672,38387305950939093246844969),(695,15101190294),(703,1144041313240334420),(722,137454054760658),(724,572014334193319983),(754,5704745013),(761,16980435149),(785,1751936540138848260),(786,1769950938648330244),(787,1787965337157812228),(789,1751958533056086060),(790,1823994134176776196),(791,1842008532686258180),(792,9003029011654390005852),(794,3318031),(795,1013429777422925957),(798,3318049),(801,3252517),(805,3252519),(806,1769972931565568044),(808,1783483730447679532),(809,14499618272979467206722),(810,1819512527466643500),(811,1842030525603495980),(819,1842190506357235744),(823,3318085),(827,3318087),(829,14794766178158820032578),(831,14610298737421724516418),(832,1787978535727161362),(833,1801489334609272850),(837,131948576833616),(841,2576175536713549185944262510354485),(844,80273342496875),(851,1139548159443697837),(862,572025879736934462),(876,2150098844208105591415721020260358),(882,4094124070),(886,4026966036),(891,563017029335531597),(922,544996034964144169),(925,10323037394719604420295150453715546521963369480196),(926,53329065590801),(932,218257487486980),(934,69825498669118),(945,468396903785209861),(951,7181320245),(957,8523595835),(971,46732801212438),(975,113260906021007),(977,76775866424604137023455430),(987,1892518),(988,127008090243222),(990,16980287693),(992,14899937415),(996,3557064724),(999,139104395952316),(1006,123314603042287727034376258),(1008,135254427451527),(1012,1745044),(1015,69827377725500),(1016,4026966052),(1019,56628405936150),(1023,9298258023415256023236),(1026,2072795),(1030,4161183782),(1031,68723436593172),(1032,69827377856604),(1036,140754200477912),(1044,124807321977019),(1046,130300517498972),(1054,16912310364),(1056,5704687652),(1058,53332421533776),(1059,563009333223923732),(1061,16980517084),(1066,46732801359908),(1068,15503991003),(1069,69827377856572),(1071,563003286044188704),(1072,572019281391935567),(1074,2751725575),(1077,3557081110),(1079,572019281995571222),(1080,120960574783635),(1082,563000534983155732),(1084,120960776315013),(1085,2515298598550982996049172416266306),(1090,563017031214342189),(1092,62128917282833),(1093,16712122593),(1095,15101296848),(1101,436900846203306001),(1104,990895283725566097),(1107,9298240003512342618217),(1110,495453140528185385),(1112,69827377872990),(1118,1801492083388342290),(1119,73752813663472761250160660),(1120,134156593717453),(1123,936861434247258248),(1126,69827377405997),(1129,9372026932528314458153),(1130,16174424199),(1134,792725353370058887),(1135,68725852823612),(1137,134156593676493),(1138,69827377872958),(1147,34088216174613),(1148,2150190453584585924434242635448324),(1150,507923),(1152,53332421550148),(1153,572010485097603104),(1157,468430992672604201),(1159,136354408792184),(1162,113811265822856),(1163,114361021636741),(1167,562979093835259945),(1174,16912310332),(1175,3910984495093021786156),(1177,8389484636),(1182,136349576364152),(1187,9445876983410548113534),(1190,15503966421),(1194,46731995906053),(1196,8523702366),(1199,69825901010991),(1201,572024229395554336),(1204,15503892630),(1206,572024229395554366),(1220,131400163344478),(1226,122408425186410819356295234),(1227,119688342092277903713206338),(1230,544992182982221832),(1236,135254427451599),(1239,46732801130504),(1245,32040076422541273222185026),(1246,4649056921673768730646),(1256,563003285440143392),(1258,139104396042404),(1263,563003285440184340),(1268,52232909922324),(1269,2150190453584585937947240675246101),(1271,1974497),(1277,17593662578695),(1278,8187830325),(1285,15503892644),(1286,1949927),(1295,57181517406249),(1298,418881500093194260),(1299,56629010014249),(1300,16980287636),(1306,2040033),(1308,2072825),(1313,62128917299217),(1318,1842018981268070406),(1320,53329065574417),(1323,88253540411941717050294276),(1329,1116971880478941217),(1334,19948751938817560292696068),(1336,16174915748),(1342,2535563671855448907461402672087084),(1353,1153054011261837488),(1356,4685950410921437724716),(1361,136351857418281),(1362,1010196854899879905402200621122),(1363,4169459613796068098093),(1377,572019281996005417),(1386,16912310369),(1387,982956430162043181591093911573),(1391,2072801),(1392,572019281593229374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb9c15283cf0015 0x48426f849f05da 0x5142bc89a90fc2 0x166442083fb0172) (w 0x2e62c1822d07ea 0x210405c818707b5 0x67c2db807f0236 0x1d4401b876d047a)) (q (w 0x91208dc0370eee 0x5a403f822d07b6 0xfec3a441219266 0x8b428180690fee) (w 0x2e2091c19f00fe 0x5a43fb80e5015e 0x48c0908785098e 0x46c09087850eba))) (q (q (w 0x23e2057c02b022a 0x289c48f895f053a 0x1fa43a9875d0ea2 0x2fc06080cb018e) (w 0xb401b8029015e 0x44c03f810d045a 0x1fa419985168053 0x26543ee8312815f)) (q (w 0x2bc3b540b9889a 0x2be01b84a50ebe 0xdc3af861b1031 0x456445874e806f) (w 0x28d403f876100ad 0x46c51a876a8237 0x16640578037022a 0x44c014802b07ea)))) (q (q (q (w 0xb4151810d005a 0x27ea014c02d0a6a 0x834047402d825e 0x187c01bc08b009a) (w 0x22e15888a0809b 0x222026c4750099 0x224046408b8116 0x3ec25d80b6811f)) (q (w 0x352057c44b0556 0xe5400540b7810a 0x1cc036803a81f7 0x436296807880e7) (w 0x44e01c821502fd 0x19240d081730dc9 0x38c32f862504fe 0x6fc03f84090166))) (q (q (w 0x194419880d6822b 0x1d2431c40d780fe 0x9c422683d701fa 0x1fc2df877b053a) (w 0x90c06087f10046 0x7040dc40fd845a 0x90c01180c111f2 0x1fc014822d0fe2)) (q (w 0x46e0dd8aa68047 0xec205cc0b9024d 0x19040fc855f108a 0x113c2f741218296) (w 0x3f40af41238a0a 0x49e0c48028824b 0x162095cadf0f01 0x2b7c3ad4059901e))))) (q (q (q (q (w 0x53e05586d88277 0x1dda0a8c4f10485 0x30c3c941558186 0x30423e812082cb) (w 0x1bb43f887ef018e 0x486466822d0b6e 0x1a0445e83210a19 0x5d6061876a82d7)) (q (w 0x27aa07ec27901f9 0x30c3c24179845a 0x626061874a82ff 0x53613d814d02a1) (w 0xa40b484d10a81 0x2630a80088317 0x1b12058c4410161 0x2240864199941a))) (q (q (w 0x14bc2988098833f 0x68e1e486828343 0x1daa09dc13b0e9d 0x1560b280c300aa) (w 0x19e07c82a100cd 0x1d7a0d3c2810ee9 0x1ef411d41ab93de 0x30c3c641af929a)) (q (w 0x107423c82d48363 0xa8448083c70792 0x6ce06580bd004a 0x1d7c03f83a50ea2) (w 0x69e3ba81a715be 0x67a0dac19d10d5 0x54c0bb837b08de 0x12643db8a0d0396)))) (q (q (q (w 0x67e014852b0186 0xddc0d9894d0eb5 0x14ac0cf8a0d0396 0x67e01480c300fe) (w 0x82c4028a930015 0xaa0dcc2230c2a 0x12400540098012 0x1264a6846f08d2)) (q (w 0x28342aa84791311 0x9415083c70792 0x210420480e5022a 0x1243ad80cb0bca) (w 0x69c0cf8009045a 0xfa40e88194833f 0x3842aa83ab057a 0x2f401280db078e))) (q (q (w 0x6bc09d80cb0bca 0x1fc17e859f045a 0x3843dc40098012 0xf1c02d83ab135e) (w 0x50406582e1084e 0x129442c813b06da 0xbf4004876907e2 0x29b2004c1a7033e)) (q (w 0x26bc43580db025e 0xfa405080e10f2e 0x64c4a683ab0ea6 0x8b417e844b0ec2) (w 0x1db44ac812b0b3e 0x1fc00484d509a6 0xeac23780f28013 0x941e380130be6)))))) (q (q (q (q (q (w 0x201407080e5022a 0x32c2f28841137a 0x5fc11680490eba 0x5542cf80c302ca) (w 0x1bb2004c0290012 0x1d42009c7c9037e 0x2f605f80cb1452 0x4563ba80f38026)) (q (w 0x5dc1bd83770219 0x12643db8a0d0f46 0x6e404482fd0b3e 0x45401480c3036e) (w 0x1243ad410d8012 0x45408680130196 0x11e40d140098012 0x2b843bd813505a2))) (q (q (w 0x18b431780070e9a 0x95c0158195029e 0x3d409f875f01c6 0x60c13b8adf01f2) (w 0x8f41218187030a 0x1f240a484f907b6 0x8b43b68155017a 0x6d2003c07f0052)) (q (w 0x1c205ec96901c2 0x5f43b7800d0756 0x5840f9837707b6 0x28344ea838d0f46) (w 0x30c24c85890f6e 0xa417e859f00fe 0x3d63e4800d828a 0x3427e80ab0fe1)))) (q (q (q (w 0x32c3a984f9141a 0x2400380bd01ea 0x30c1df857e801b 0x5bc3db40bd8052) (w 0x179442084090e92 0x5fc03f80bd0eba 0x8b401480c307f6 0x1e0048007001a)) (q (w 0x58405688290985 0x46c0c686c109fa 0x40c01584cb0596 0x6ec17e8a290112) (w 0x2fc06587f104ee 0xa42d08aa30026 0x3cc2cf8147036e 0x3ea003c0070012))) (q (q (w 0x11bc096400d873a 0x2b6506849106f6 0x1d6c420819d07b5 0x5943c087470092) (w 0x2400387750052 0x8141c5809c800f 0x2603b8065025e 0x1094011811b0155)) (q (w 0x8e11685a909fe 0x32c1c5847b00cd 0x1d4c34580a107f2 0x8c26a84d312b2) (w 0xa403f852b098a 0xe941408067845a 0x24540054077800e 0x1b3c110807506ae))))) (q (q (q (q (w 0x20141e882a1025e 0x4c4de80e501c6 0x5fc3ae80cb0bca 0x1fc061822d00ee) (w 0x1b3a03bc029074a 0x2a4237837306fa 0x2fc21780b114a2 0xfb43de87e90606)) (q (w 0x1fdc50f80e10316 0x1c09380290992 0x9ac077409d80ee 0x2cc06585e50cbe) (w 0x1fdc0c583fb0eba 0x7c264822d144e 0x1dc04e802900fe 0x6a401d4077800e))) (q (q (w 0xd43e083e101ce 0xd63de83ed0476 0x13fc015861503e9 0x78413b81450156) (w 0x8b42f288410026 0xd601a813b0196 0x32c0a18a5710a9 0x79c05a8180813b)) (q (w 0x190432286230cde 0x1d8204ec0cb013a 0xa402a80350256 0x156252872c806b) (w 0x30c3b584a50eb9 0x1c03b80348143 0xac4538022806b 0x1e042538029002e)))) (q (q (q (w 0x8e01a875b000e 0x1a03bc9170075 0x19e01183bf00ce 0xe402d80750279) (w 0x3c40a2880d02c2 0x32c116884103c2 0x88c3c08023000e 0x16e01a80670f16)) (q (w 0x16c3a3878100ad 0x15e01a80070046 0x2ac4f784ff0055 0x8b42f2801303c2) (w 0x8c3b480cb0f02 0x1e01a800700ae 0x8e11388d500ed 0x4bc102838b0135))) (q (q (w 0x1ac043405780ca 0x29402dc9170076 0x1c0b24067801a 0x2042003c0350052) (w 0x106442288b10a5e 0xc2af8681117a 0x694321814b026e 0x8b4126880f00d2)) (q (w 0x16dc02e86ed0f92 0x1ae024876c806b 0x1643a4803f10d5 0x1bb4034880f01ae) (w 0xc0b5833480ef 0x69401a86a900ee 0x93440780690c9a 0x16dc02e86ed045a))))))) (q (q (q (q (q (q (w 0x1fc1df806b006b 0x6cc01a406b800e 0x76c3a94087849a 0x21c05d409b899e) (w 0x26c126807f006a 0x204201ac00700d6 0x94c3a681dd01ba 0x9dc090406b91ca)) (q (w 0x1684295861f0592 0xa42f384750b9a 0xd405f87e8810f 0x12540b5855e8153) (w 0x88425f80f7010e 0x21ac3608161007e 0x39401686a90536 0x19442cf82fd0086))) (q (q (w 0x1d4406b864d034a 0x3f402e80a90136 0x1c2db822d119a 0xd406080c70196) (w 0x5641cb809c805b 0x173406180490eba 0x26f40728029000e 0x55403f86ed0026)) (q (w 0xa4016822d02fe 0x30c024875c8027 0x55400980cb0052 0x231a009c029005a) (w 0xb61108075001a 0xe201ac01f0eb9 0x131405c403980e6 0xe9c011403f8052)))) (q (q (q (w 0x23541d381128047 0x5c360822300ea 0x514097802b0176 0x19543e482db007e) (w 0x129c0bc86510cae 0x233411681e100fe 0x1f0434c403f81fa 0x9dc225887910e2)) (q (w 0x256404d83ed082a 0x173401f8933125a 0x2c01686ce807f 0x112c23784691486) (w 0xa429580c30a42 0xb3a00ac03f002a 0xf242ac84e1098a 0x277c0ed81e9018a))) (q (q (w 0x7c3ae81590196 0x1734116803f002a 0x4e00980070052 0x1da00ac4211549) (w 0xb60a685b700ba 0xfe00382a100fe 0xbf422f86370191 0x1dac021c85907e2)) (q (w 0x55405083bf003e 0xa4009803f00eb 0x20c0d08810807f 0x22f419084011162) (w 0x157c098880d0d02 0x18d431e864b02e6 0x400e80210272 0x195432881a50006))))) (q (q (q (q (w 0x1f2402e802d0cae 0x203c0a685b7045a 0x3fc3cf803880ef 0x7f401cc129025a) (w 0x14f422580950536 0xd7c4308131101a 0x38408f85d106b2 0x1a4c31e864b02e6)) (q (w 0x406d83c9078e 0x1dc0a286550ca2 0x1f2402e802d004a 0x16dc03f822d0dda) (w 0xa403a880f029a 0x9601f8013000e 0x2641b383691161 0x5ac0f4869306be))) (q (q (w 0x19642af81310412 0x8435681390c7a 0x18ac0d28003003a 0xb432b86550ca2) (w 0x8b437687c900ba 0x203c0a685b700fe 0xfc012802900ea 0x1482001c013000e)) (q (w 0x1d3a00ec75108be 0x72010c75f0092 0x7629580210086 0xac0d580430041) (w 0xc0658013003a 0x12cc26d82f48007 0x406d867704ae 0x8b40f0810f0216)))) (q (q (q (w 0xa426284ff0d7a 0xf8408880de8003 0x8b42f289bd01c2 0x7c3b583f108be) (w 0x53400080a1077e 0x27bc0ec40018052 0x21ac039800e803b 0x88c01c80e101ce)) (q (w 0x4c414d844b012a 0x18f416d83651162 0x106c21183590a12 0x29f432a8651028a) (w 0x8b40f087c903d2 0x1fc00e880f029a 0x1daa007c0010056 0xac00780c313de))) (q (q (w 0x104a000c0290002 0xc22007c22d12be 0x2214007401d894a 0x31c2db84ff05a6) (w 0x1c00980010182 0x3e0148003098a 0x3c01589ef0611 0xc00080cb0142)) (q (w 0x600980070052 0x216434584c50ed9 0x105444783b506fe 0x1d4c01580cb108e) (w 0x133c01484a513de 0x1c00087610007 0x2fc14440018026 0x1edc3a8400f806a)))))) (q (q (q (q (q (w 0x9141ed816102d2 0xd92009c22d0ea6 0xd143bd829d11be 0x16dc42d815f0bae) (w 0x9656b80688043 0x174009802104f2 0x16dc02a8753119a 0x6141ed401388ea)) (q (w 0x2104001802180b2 0x1fc0a680cd00ba 0x12942db80130196 0x2102001c0070002) (w 0x53406684f90042 0x137c16b40138196 0x8bc21b8415028a 0x3f4012402d87ca))) (q (q (w 0x843e44025824a 0x233427c85b713fa 0x72010c22d07f6 0x16dc4fe8021004a) (w 0x1d8200ec8cd09f2 0x762e6801d15aa 0x1fc3b080130e9d 0x194456b80208027)) (q (w 0x233400980fd0136 0x400e807f09f2 0x3a001c0070006 0x3e01480030196) (w 0x3842b781110015 0x104411686ed137a 0x3c0a683f108be 0xa4001817f000e)))) (q (q (q (w 0xa400b81b0801f 0x7c084875c8027 0x552009c0290026 0x156c1188a0b0e76) (w 0x5140a484e10832 0x203c0a888750486 0x6240bf8247029a 0x221200bc0290996)) (q (w 0x64200ec91f0aae 0x59c0ff886b01da 0x31c060802d02be 0x6240bf8017017e) (w 0xba401484cb003a 0x137408c8734802f 0x19440aa867903c6 0x38c3a48a0b0c5e))) (q (q (w 0x8f44de83fb028a 0x6240bf822d0f92 0x59c40640218052 0x31c060823f037a) (w 0x5fc00b82790042 0x4c265801d0312 0x5640f640138052 0x5d4009801f0eba)) (q (w 0x1c2e68029001e 0x16a000c0030002 0x42544003801a 0x1e4000809e800f) (w 0x3e1068078801b 0xda009c25b0939 0xcfc19b401784a2 0x8649e808e803b))))) (q (q (q (q (w 0x963f7802710b5 0x21ea013c01f0099 0x13fc561844f08ee 0x1d8c02786248053) (w 0x156417a83c50ce6 0x22b4257844f008a 0x13fc0b48ac310de 0x15ec03e402d8996)) (q (w 0x4a01ac001063e 0x66c12581c70392 0x2a009c00102ae 0x28344608513001a) (w 0x418c80d88017 0x88c0cb819b0096 0x36000815704a2 0x2fc00c80350081))) (q (q (w 0x1b0439e8a510e92 0xc640038a710046 0x132448540198002 0x23044718751092a) (w 0x294405f811d0102 0x64360815b02ba 0x19fc33982f50046 0x92c4b188650ca6)) (q (w 0xc642db800d0ea6 0x1c00f875d04c2 0x8c360400d8002 0x1064130800d025e) (w 0x1054003875b0842 0x3620a884b0002 0x1204242844d0039 0x984011401992c6)))) (q (q (q (w 0x6409786c1003b 0x16dc3f788110386 0x1c00f875d0a56 0xcc3ad800d0002) (w 0xc7c044400d800e 0x88c18c82c304b6 0xd6000815704a2 0x1d241c789971135)) (q (w 0xde432873d14a2 0xdc01cc0230d99 0x1e0420e841712aa 0x8c24b403f883e) (w 0x107c130803f0083 0x3420a884b0002 0xe201fc03500fe 0x5c452683230712))) (q (q (w 0x12042428865089e 0x20f413080411206 0x1fc01a803f001a 0x157447b40398002) (w 0xcdc1a186f70792 0x2a6400c874d12da 0x16dc20180531022 0x34295883d0072)) (q (w 0x414000803f00fe 0x212c0ac40198002 0x22fa01cc007082a 0x944124825b017e) (w 0xfe000824b02ae 0xc8c273840500a5 0x27441ae8171149a 0x10642f848510ca)))))))) (q (q (q (q (q (q (w 0x4bc36780010039 0x14ac3c9803f0082 0x7c3c280390632 0x640828001000e) (w 0x36000807f001a 0x660008251004d 0x22403c820d0585 0x92c0ab8213046e)) (q (w 0x96c0a9800104a2 0x55c1288019014e 0x33a00cc001000e 0x814528873d0036) (w 0x34c317401b8002 0xa6c04588fd017e 0x3a404280d50592 0x1b0413680a30076))) (q (q (w 0xc6426588650036 0x96200ec00104c2 0x11f4129877b00c2 0x106400a801d08f2) (w 0x48c3a984150842 0x7c3ae84cb0b6e 0x1ac3418232802b 0x19ec00288fd11ca)) (q (w 0xa44270844d132a 0x48c00a881100a6 0x11d43ad861f0b6e 0x132c3a9801f0eba) (w 0x400387570032 0x3a406a8002800b 0x28c01d8085100a 0x219400d86c1002b)))) (q (q (q (w 0x29c06887570996 0x34400a401b8002 0x4bc3608001014e 0x1c00280190036) (w 0x5603f800d082a 0xa00cc001008d 0x294000880504c2 0x2224360801b8032)) (q (w 0x1fc3ab8005002a 0x5a002c00d000e 0x3423a861f0002 0xda00ac007003e) (w 0x1b3424b801792aa 0x107c3c0841d082e 0x1ec46e84c2803b 0x3541648089069e))) (q (q (w 0xec04280e9060a 0x12642cf801d0146 0x132c13080290266 0x107c20b841d022e) (w 0xc64003801f082a 0x28343ba401d8002 0xb24044834f005a 0x1b340038319003e)) (q (w 0x400e878b1112 0xddc12a817c804f 0x1dd450687b70922 0x1e2c00f807f005a) (w 0x12ec0188575000e 0x9c10880a5056a 0x1e2c44486cd0122 0x11d430f801d0632))))) (q (q (q (q (w 0x7c0068005002a 0x9e000807f000e 0x19fc28a84d90c4d 0xac26584e10a62) (w 0x1d34472896d02da 0x20440298a9911fa 0x20f401385b70fde 0x1423a861f003a)) (q (w 0x1fc003801f001a 0x75200ec001002a 0x56c03d82670126 0x92c16489470536) (w 0xc64003801f0d9e 0x58c49740278002 0x16d403185d700a6 0x9a4080803104ea))) (q (q (w 0x9c0fe80a5056a 0x17c36783190122 0x1e4c0ac88890996 0x5400e87850f1a) (w 0x11d403f824b0c3e 0x1c00f8005001a 0x55c08340158002 0x1e410683290002)) (q (w 0x15dc11b86a7003b 0xa4c12882490426 0x40ab824b082a 0xb84195801c804f) (w 0x96c05f82370792 0x29c12882490426 0x40ab824b004e 0x105c0978016803b)))) (q (q (q (w 0xbbc0174017883a 0x126424885f30a3e 0x19c00086c50332 0x440280d10032) (w 0xa400f8017004f 0x105c2e6841d0996 0x9a00bc415000e 0xa400b84cf0a4a)) (q (w 0x105c2e6802b0996 0x7c20a8293083a 0xbbc03c4017800e 0x1b140cc84990a3e) (w 0x9c219800100ce 0x2224053802d0032 0x3400e80170056 0x1c002801f00fe))) (q (q (w 0x400a880504c2 0x14fc1b48452802f 0x234c1c580571486 0x19c3c687850d9e) (w 0x642658417083a 0x7c3c6880504c2 0x1b3a013c001000e 0x2014013888900ce)) (q (w 0x5c3c6801904c2 0x1fc0028015003a 0x40068007003e 0x66c009800e800b) (w 0x25c109806d046e 0x9440ab824b0632 0x20b40bd400d8002 0xd43c4400f8002)))))) (q (q (q (q (q (w 0x107c3e7878e8027 0x560038759082a 0x6b44cb86670645 0x113c13080230d96) (w 0x1e243be84811206 0x8c53140178002 0x4c1308789002e 0x1e3c3c48319002a)) (q (w 0x4e00080070eb2 0x1b2a00bc0af0901 0x1e4400b812f06aa 0x1e2418c80150026) (w 0xcc03f80050002 0x1c2009c0050f12 0x15b42bd857904fa 0x5600082610496))) (q (q (w 0x4c006c52b0019 0x6c52886ca802f 0x2408e40198a56 0x6c3658889082a) (w 0x1e3c0538019017e 0x1400b80130a56 0x2dc16440098002 0x574044803b127a)) (q (w 0x4130831902b6 0xc423480668033 0x98418c8573002a 0x6431880158002) (w 0x107c1258a510d96 0x187c2db80070eb2 0x179c009852b0b9a 0x1400b800908ea)))) (q (q (q (w 0x243c03840198002 0x92c250830d05ce 0x15ec2be801d8002 0x14ac125821f0ae2) (w 0x9e00082610632 0x2b404684b50ee5 0x56c0ae8089127a 0x179c29585b7004e)) (q (w 0x2400c80bf0002 0x77a00cc0050026 0xee400e40278002 0x5417f82c10006) (w 0x1674238826100a2 0x294436580010496 0x1e4400b80130a56 0x9a001c0050032))) (q (q (w 0x2fc10f857b083e 0x1d64004824b0006 0xe0008005000e 0x56c0ae84710041) (w 0x1400c87910006 0xe00083190002 0x982002c001052d 0x1400140098002)) (q (w 0x4e000821e8007 0x57200ac0010495 0x418c40178002 0x760008a988033) (w 0xca2010c0010389 0x422240278002 0x600080ea8053 0x92016ca250789))))) (q (q (q (q (w 0x106c1b2829d003a 0x8040a2800f0846 0x1944ce818f00de 0x6400480230d86) (w 0x5a4264876100fe 0xcc3b485b7006a 0x1c3a7801f0ed6 0x2a004c0030eca)) (q (w 0x14440108499002a 0x1d94004875f0b3e 0x13043b340098006 0x264f780030012) (w 0xaa005c3171375 0x3600680098012 0x14ac159801b0d85 0x6e0b08300801f))) (q (q (w 0xd842ac802d1375 0x2b0c39a84af13d2 0x3a00ec4cb09fe 0x3400d80090996) (w 0x1d9a007c0030ed2 0xc3b4800f1472 0x21bc000801c801f 0xcf4005400182d2)) (q (w 0xc941ac87ff1162 0x54506849109fa 0x16dc2e685e70a56 0x3c000875f0932) (w 0x1d3c3b0800d0996 0xc03f8009000e 0xc00287668003 0x169406f40018002)))) (q (q (w 0x4c2bb857d007a 0x640148027002e 0xfc40f7845f002a 0x24000852b000b) (w 0x1dac00887668003 0x242958001000a 0x1daa002c0070006 0x1400080030546)) (q (w 0x451a80048003 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596469 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1194,(R u37 Z2281 37),Z3262⟩,⟨(R Z296 u69 69),(R u96 Z1527 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1801 100),Z2812,Z4020⟩,⟨Z989,Z2019,(R u121 Z2973 121),Z4158⟩⟩,⟨⟨(R u1 Z41 1),(R u96 Z1225 96),Z2343,Z3317⟩,⟨Z386,(R (R Z1577 u15 15) u32 32),(R (R u114 Z2591 114) u116 116),Z3774⟩,⟨(R u79 Z767 79),(R u37 Z1879 37),Z2853,Z4044⟩,⟨(R u21 Z1050 21),Z2053,Z3052,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2372,Z3488⟩,⟨(R u12 Z462 12),(R u96 Z1650 96),(R Z2645 u116 116),Z3907⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),(R (R Z2885 u64 64) u184 184),Z4096⟩,⟨(R u21 Z1083 21),Z2135,(R u121 Z3132 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u96 Z1431 96),Z2416,Z3601⟩,⟨Z512,Z1712,Z2767,Z3996⟩,⟨Z936,(R u37 Z1969 37),(R u121 Z2930 121),Z4135⟩,⟨(R u21 Z1141 21),(R u107 Z2218 107),Z3208,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1204 u32 32),(R u101 Z2304 101),(R u96 Z3297 96)⟩,⟨(R u79 Z334 79),(R u96 Z1537 96),Z2482,Z3690⟩,⟨(R u78 Z702 78),(R u100 Z1846 100),Z2823,Z4027⟩,⟨Z995,Z2026,(R u121 (R u114 Z2977 114) 121),Z4162⟩⟩,⟨⟨(R u65 Z63 65),Z1231,Z2356,Z3322⟩,⟨(R Z403 u80 80),(R u96 Z1588 96),Z2601,Z3820⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1891 101),Z2858,Z4048⟩,⟨(R u85 Z1061 85),Z2061,(R Z3099 u116 116),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1335,Z2376,Z3500⟩,⟨(R u12 Z474 12),(R u96 (R Z1656 u80 80) 96),Z2656,Z3914⟩,⟨Z897,(R u101 Z1933 101),(R Z2907 u116 116),Z4100⟩,⟨(R u85 Z1106 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121),(R u85 Z1106 85)⟩⟩,⟨⟨Z173,Z1447,(R u107 (R u79 Z2421 79) 107),Z3613⟩,⟨(R u107 (R u79 Z556 79) 107),(R u114 (R u100 Z1752 100) 114),(R Z2778 u50 50),Z4006⟩,⟨(R u27 Z945 27),(R u37 Z1974 37),(R u121 Z2934 121),Z4139⟩,⟨(R Z1154 u151 151),(R u107 Z2222 107),Z3225,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1216 96),(R u101 Z2317 101),(R u96 Z3303 96)⟩,⟨(R u79 Z346 79),(R u96 Z1541 96),(R Z2486 u80 80),Z3703⟩,⟨(R u78 Z707 78),(R (R u100 Z1865 100) u116 116),Z2838,Z4031⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2042 100),(R u121 (R u114 Z2981 114) 121),Z4166⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),(R u78 Z2362 78),Z3328⟩,⟨(R u1 Z408 1),(R u96 Z1633 96),(R (R Z2618 u59 59) u179 179),Z3866⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1896 101),Z2863,Z4085⟩,⟨(R u85 Z1066 85),(R Z2086 u43 43),(R Z3103 u116 116),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1339,(R (R Z2404 u15 15) u43 43),Z3521⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3981⟩,⟨Z921,(R u101 Z1939 101),(R Z2911 u116 116),Z4117⟩,⟨(R u85 Z1111 85),Z2166,Z3178,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1470 u157 157),(R u107 (R u79 Z2427 79) 107),Z3642⟩,⟨(R u12 Z576 12),(R u114 Z1758 114),Z2793,Z4010⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),(R u121 Z2938 121),Z4150⟩,⟨(R u85 Z1167 85),(R u107 (R u100 Z2254 100) 107),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,Z1220,Z2332,(R u96 Z3308 96)⟩,⟨(R Z376 u136 136),(R u78 Z1546 78),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨(R (R u78 Z720 78) u80 80),(R (R u100 Z1869 100) u116 116),Z2842,Z4037⟩,⟨(R Z1038 u116 116),(R u100 Z2048 100),(R u121 (R u107 Z3028 107) 121),(R Z1038 u116 116)⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R u78 Z2368 78),Z3445⟩,⟨(R u65 Z437 65),(R u96 Z1641 96),(R Z2641 u116 116),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R (R Z2880 u64 64) u184 184),Z4092⟩,⟨(R u21 Z1077 21),(R u121 (R u107 Z2102 107) 121),(R u57 Z3111 57),(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3545⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨(R u114 Z925 114),Z1958,(R u57 Z2926 57),Z4121⟩,⟨(R u21 Z1130 21),(R u107 Z2205 107),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1507,Z2439,Z3651⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z1797 100),Z2799,Z4014⟩,⟨Z972,(R u101 Z1999 101),(R u121 Z2942 121),Z4154⟩,⟨(R u85 Z1171 85),(R u100 Z2263 100),Z3258,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1195,(R u37 Z2287 37),Z3263⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 (R u78 Z1529 78) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u79 (R u78 Z648 78) 79),(R u107 Z1809 107),Z2813,Z4021⟩,⟨Z990,Z2020,(R u121 (R u114 Z2974 114) 121),Z4159⟩⟩,⟨⟨(R u1 Z43 1),(R u96 Z1226 96),Z2346,Z3318⟩,⟨Z389,(R u96 (R u79 Z1582 79) 96),(R u114 Z2592 114),Z3810⟩,⟨(R u79 Z770 79),(R u37 (R Z1888 u5 5) 37),Z2854,Z4045⟩,⟨(R u21 Z1053 21),(R u100 Z2054 100),Z3085,(R u21 Z1053 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2373 78),Z3491⟩,⟨(R u12 Z463 12),(R u96 (R Z1653 u80 80) 96),Z2646,Z3909⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z2893,Z4097⟩,⟨(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u96 Z1433 96),(R u79 Z2417 79),Z3602⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R Z1735 u36 36) u50 50),Z2768,Z4000⟩,⟨(R u27 Z941 27),(R u37 Z1970 37),(R u121 Z2931 121),Z4136⟩,⟨(R u21 Z1142 21),(R u107 Z2219 107),Z3209,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1206 u32 32),(R u101 Z2307 101),Z3298⟩,⟨(R u79 Z335 79),(R u96 (R u78 Z1538 78) 96),(R Z2483 u80 80),Z3696⟩,⟨(R u78 Z704 78),(R u100 Z1849 100),Z2824,Z4028⟩,⟨(R (R Z1010 u28 28) u148 148),Z2031,(R u121 Z2978 121),Z4163⟩⟩,⟨⟨(R u65 Z64 65),Z1235,Z2358,Z3323⟩,⟨(R Z404 u80 80),(R u96 (R u79 Z1589 79) 96),Z2607,Z3823⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1892 101),Z2859,Z4049⟩,⟨(R u85 Z1062 85),Z2064,(R Z3100 u116 116),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1336,Z2382,Z3501⟩,⟨(R u12 Z475 12),(R u96 (R Z1657 u80 80) 96),Z2665,Z3915⟩,⟨(R Z906 u50 50),(R u101 Z1934 101),(R Z2908 u116 116),Z4101⟩,⟨(R u85 Z1107 85),Z2161,(R u121 Z3150 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1449 21),(R u79 Z2424 79),Z3632⟩,⟨(R u12 Z566 12),(R u100 Z1753 100),(R u114 Z2790 114),Z4007⟩,⟨Z946,(R u101 Z1985 101),(R u121 Z2935 121),Z4140⟩,⟨(R u85 Z1156 85),(R u107 Z2250 107),Z3226,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1217 96),Z2325,Z3304⟩,⟨(R Z349 u69 69),(R u96 (R u78 Z1542 78) 96),(R Z2487 u80 80),Z3742⟩,⟨(R u78 Z715 78),(R u100 Z1866 100),Z2839,Z4032⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2043 100),(R u121 Z2982 121),Z4167⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1248 27) 57),(R u78 Z2365 78),Z3351⟩,⟨(R u1 Z411 1),(R u96 Z1634 96),(R (R Z2619 u59 59) u179 179),Z3868⟩,⟨Z830,(R u101 Z1898 101),Z2869,Z4086⟩,⟨(R u85 Z1068 85),(R u121 (R u107 Z2093 107) 121),(R Z3104 u116 116),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1340,(R (R Z2408 u15 15) u43 43),Z3522⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3982⟩,⟨(R u114 Z922 114),(R u101 Z1940 101),(R u57 Z2923 57),Z4118⟩,⟨(R u85 Z1112 85),Z2167,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1475 85),(R u79 Z2428 79),Z3644⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1765,Z2794,Z4011⟩,⟨Z959,(R u101 Z1996 101),(R u121 Z2939 121),Z4151⟩,⟨(R u85 Z1168 85),(R u107 Z2255 107),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1221,Z2335,(R u96 Z3309 96)⟩,⟨(R Z378 u136 136),Z1553,(R (R u114 Z2588 114) u116 116),Z3765⟩,⟨(R (R u78 Z721 78) u80 80),(R (R u100 Z1870 100) u116 116),Z2849,Z4039⟩,⟨(R Z1041 u116 116),(R u100 Z2049 100),(R u121 Z3036 121),(R Z1041 u116 116)⟩⟩,⟨⟨Z88,(R u121 Z1280 121),Z2369,Z3447⟩,⟨(R u65 Z443 65),(R u96 Z1643 96),(R Z2642 u116 116),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R (R Z2881 u64 64) u184 184),Z4093⟩,⟨(R u21 Z1078 21),(R u121 (R u107 Z2106 107) 121),(R u57 Z3112 57),(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u107 Z2413 107),Z3546⟩,⟨(R u78 Z504 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨(R u114 Z927 114),(R u37 Z1959 37),(R u57 Z2927 57),Z4122⟩,⟨(R u21 Z1131 21),(R u107 Z2206 107),Z3205,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1518,Z2444,Z3661⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1798 100),Z2803,Z4015⟩,⟨Z981,(R u101 Z2000 101),(R u121 Z2943 121),Z4155⟩,⟨Z1180,(R u100 Z2266 100),Z3259,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1201,(R u37 Z2290 37),Z3292⟩,⟨(R u79 Z331 79),(R u96 Z1530 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u78 Z651 78),(R u107 Z1811 107),Z2814,Z4023⟩,⟨Z992,Z2021,(R u121 Z2975 121),Z4160⟩⟩,⟨⟨(R u1 Z44 1),Z1227,(R Z2351 u14 14),Z3319⟩,⟨(R Z400 u80 80),(R u96 Z1583 96),(R (R u114 Z2593 114) u116 116),Z3816⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1889 101),Z2855,Z4046⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2055 100),Z3091,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2374 78),Z3495⟩,⟨Z469,(R u96 Z1654 96),Z2652,Z3911⟩,⟨Z883,(R u37 Z1913 37),Z2899,Z4098⟩,⟨(R u85 Z1103 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1438 96),(R u79 Z2418 79),Z3610⟩,⟨(R u27 (R u12 Z520 12) 27),(R u100 Z1749 100),Z2769,Z4003⟩,⟨Z943,(R u37 Z1972 37),(R u121 Z2932 121),Z4137⟩,⟨(R u21 Z1143 21),(R u107 Z2220 107),Z3210,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1213 96),(R u101 Z2310 101),(R u96 Z3299 96)⟩,⟨(R u79 Z343 79),(R u96 Z1539 96),(R Z2484 u80 80),Z3697⟩,⟨(R u78 Z705 78),(R u100 Z1855 100),Z2829,Z4029⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2033 u36 36),(R u121 Z2979 121),Z4164⟩⟩,⟨⟨(R u65 Z65 65),(R u57 (R u27 Z1239 27) 57),(R u78 Z2359 78),Z3325⟩,⟨(R Z405 u80 80),(R u79 Z1595 79),(R (R Z2615 u59 59) u179 179),Z3825⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1894 101),Z2860,Z4081⟩,⟨(R u85 Z1064 85),(R u57 Z2070 57),Z3101,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1337,Z2385,Z3517⟩,⟨Z479,(R u96 (R Z1658 u80 80) 96),Z2700,Z3916⟩,⟨(R Z908 u50 50),(R u101 Z1935 101),Z2909,Z4102⟩,⟨(R u85 Z1108 85),Z2164,Z3158,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1452 21),(R u107 Z2425 107),Z3635⟩,⟨(R u12 Z567 12),(R u114 (R u100 Z1754 100) 114),(R u114 Z2791 114),Z4008⟩,⟨(R u27 Z953 27),(R u101 Z1986 101),(R u121 Z2936 121),Z4148⟩,⟨(R u85 Z1159 85),(R u107 (R u100 Z2251 100) 107),Z3231,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,Z2329,(R u96 Z3305 96)⟩,⟨Z353,(R u78 Z1543 78),Z2488,Z3746⟩,⟨(R (R u78 Z718 78) u80 80),(R (R u100 Z1867 100) u116 116),Z2840,Z4033⟩,⟨Z1026,(R u100 Z2044 100),(R u121 Z3026 121),Z1026⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1251 27) 57),Z2366,Z3388⟩,⟨(R u1 Z421 1),(R u96 Z1637 96),Z2632,Z3898⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z2871,Z4089⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z3105,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1353 27),(R u107 Z2409 107),Z3524⟩,⟨Z495,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3983⟩,⟨Z923,(R u101 Z1941 101),(R u57 Z2924 57),Z4119⟩,⟨Z1128,Z2168,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1128⟩⟩,⟨⟨(R u100 Z186 100),Z1496,Z2435,Z3645⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1787 u36 36) u43 43),(R u114 Z2796 114),Z4012⟩,⟨Z968,(R u101 Z1997 101),(R u121 Z2940 121),Z4152⟩,⟨(R u85 Z1169 85),(R u107 (R u100 Z2257 100) 107),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1222 96),Z2340,(R u96 Z3310 96)⟩,⟨(R Z379 u136 136),(R u27 Z1566 27),(R (R u114 Z2589 114) u116 116),Z3769⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1873 37),Z2850,Z4041⟩,⟨(R u21 Z1045 21),(R u100 Z2050 100),(R u121 (R u107 Z3037 107) 121),(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R u78 Z2370 78),Z3473⟩,⟨Z455,(R u96 Z1645 96),(R Z2643 u116 116),Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R (R Z2883 u64 64) u184 184),Z4094⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),(R u57 Z3117 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u107 Z2414 107),Z3551⟩,⟨Z505,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3992⟩,⟨(R u114 Z929 114),(R u37 Z1960 37),(R u57 Z2928 57),Z4123⟩,⟨(R u21 Z1133 21),(R u107 Z2207 107),Z3206,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1521 u14 14) u32 32),Z2450,Z3663⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u107 (R u100 Z1799 100) 107),Z2806,Z4016⟩,⟨(R Z983 u91 91),Z2009,(R u121 Z2944 121),Z4156⟩,⟨Z1182,Z2276,Z3260,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1203 u32 32),(R Z2299 u173 173),(R u96 Z3294 96)⟩,⟨Z333,(R u78 Z1536 78),Z2475,Z3689⟩,⟨(R u79 Z656 79),(R u100 Z1845 100),Z2815,Z4025⟩,⟨Z993,Z2025,(R u121 Z2976 121),Z4161⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1228 96),(R Z2354 u14 14),Z3321⟩,⟨(R Z401 u80 80),(R u96 (R u79 Z1587 79) 96),Z2594,Z3817⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1890 101),Z2856,Z4047⟩,⟨(R u85 Z1060 85),(R u100 Z2056 100),Z3097,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3498⟩,⟨(R u12 Z473 12),(R u96 (R Z1655 u80 80) 96),Z2654,Z3913⟩,⟨Z894,(R u101 Z1932 101),(R Z2906 u116 116),Z4099⟩,⟨(R u85 Z1104 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1444 u76 76) u91 91),(R u107 Z2420 107),Z3612⟩,⟨(R u107 (R u79 Z551 79) 107),(R u114 (R u100 Z1750 100) 114),(R Z2776 u50 50),Z4004⟩,⟨(R u27 Z944 27),(R u37 Z1973 37),(R u121 Z2933 121),Z4138⟩,⟨(R u21 Z1144 21),(R u107 Z2221 107),Z3211,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,(R u101 Z2311 101),(R u96 Z3300 96)⟩,⟨(R u79 Z344 79),(R u96 (R u78 Z1540 78) 96),(R Z2485 u80 80),Z3701⟩,⟨(R u78 Z706 78),(R u100 Z1859 100),Z2837,Z4030⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2034 u36 36),(R u121 (R u114 Z2980 114) 121),Z4165⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1242 57),Z2361,Z3327⟩,⟨Z406,(R u79 Z1599 79),(R (R Z2616 u59 59) u179 179),Z3854⟩,⟨(R u12 Z795 12),(R u101 Z1895 101),Z2862,Z4082⟩,⟨(R u85 Z1065 85),(R u57 Z2074 57),(R Z3102 u116 116),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1338,Z2390,Z3519⟩,⟨(R Z484 u14 14),Z1659,(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨Z920,(R u101 Z1937 101),(R Z2910 u116 116),Z4115⟩,⟨(R u85 Z1109 85),Z2165,Z3167,(R u85 Z1109 85)⟩⟩,⟨⟨Z179,(R u21 Z1456 21),(R u107 (R u79 Z2426 79) 107),Z3639⟩,⟨(R u12 Z570 12),(R u114 Z1755 114),(R u114 Z2792 114),Z4009⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u121 Z2937 121),Z4149⟩,⟨(R u85 Z1166 85),(R u107 Z2252 107),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1219 96),Z2330,(R u96 Z3306 96)⟩,⟨Z370,(R u78 Z1545 78),(R Z2511 u50 50),Z3752⟩,⟨(R (R u78 Z719 78) u80 80),(R (R u100 Z1868 100) u116 116),Z2841,Z4036⟩,⟨(R Z1037 u116 116),Z2045,(R u121 Z3027 121),(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2367,Z3417⟩,⟨(R u65 Z434 65),(R u96 Z1639 96),Z2639,Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2875,Z4090⟩,⟨Z1076,(R u121 Z2100 121),(R u57 Z3106 57),Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1358 27),Z2411,Z3525⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3984⟩,⟨(R u114 Z924 114),Z1957,(R u57 Z2925 57),Z4120⟩,⟨Z1129,Z2169,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1129⟩⟩,⟨⟨Z247,Z1500,Z2437,Z3649⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u107 (R u100 Z1796 100) 107),(R u114 Z2797 114),Z4013⟩,⟨Z969,(R u101 Z1998 101),(R u121 Z2941 121),Z4153⟩,⟨(R u85 Z1170 85),(R u100 Z2260 100),Z3246,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1223 96),Z2341,Z3311⟩,⟨Z383,(R u27 Z1571 27),(R (R u114 Z2590 114) u116 116),Z3773⟩,⟨(R u79 Z764 79),(R u37 Z1875 37),Z2851,Z4043⟩,⟨(R u21 Z1049 21),Z2051,(R u121 (R u107 Z3039 107) 121),(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1305,(R u78 Z2371 78),Z3475⟩,⟨Z459,(R u96 Z1647 96),(R Z2644 u116 116),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R (R Z2884 u64 64) u184 184),Z4095⟩,⟨(R u21 Z1081 21),Z2117,(R u57 Z3118 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u107 (R u79 Z2415 79) 107),Z3598⟩,⟨(R Z509 u76 76),(R u101 (R u65 Z1704 65) 101),Z2753,Z3995⟩,⟨Z930,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4134⟩,⟨(R u21 Z1140 21),(R u107 Z2217 107),Z3207,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1524 u14 14) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u79 (R u78 Z645 78) 79),(R u107 (R u100 Z1800 100) 107),Z2811,Z4017⟩,⟨(R Z988 u91 91),Z2011,(R u121 Z2945 121),Z4157⟩,⟨Z1189,(R u37 Z2278 37),Z3261,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
