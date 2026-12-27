import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2716816 : Store4 := (node (node (node (node (node (lf 2113540) (lf 35738221944865) (lf 1859763) (lf 2113540)) (node (lf 18925436955) (lf 8707854109071898083468) (lf 141304224751841) (lf 18925436955)) (node (lf 12483674284) (lf 68725718556749) (lf 3277117) (lf 12483674284)) (node (lf 828761849185206420) (lf 13208364209916567142438) (lf 3539313) (lf 828761849185206420))) (node (node (lf 11208302727) (lf 55531042021381) (lf 140754200477880) (lf 11208302727)) (node (lf 4362346513) (lf 1712209) (lf 3350935) (lf 4362346513)) (node (lf 8707709976289488437388) (lf 16980353229) (lf 3227975) (lf 8707709976289488437388)) (node (lf 16845856923) (lf 7315693613) (lf 3416479) (lf 16845856923))) (node (node (lf 11611021453) (lf 127007486173319) (lf 2072701) (lf 11611021453)) (node (lf 1315079681447600132) (lf 14698569875) (lf 3178785) (lf 1315079681447600132)) (node (lf 16040452263) (lf 53332689952801) (lf 3539285) (lf 16040452263)) (node (lf 12685107381) (lf 69826438291535) (lf 125356405981236) (lf 12685107381))) (node (node (lf 12013707411) (lf 14631420108) (lf 1720444884831944766) (lf 12013707411)) (node (lf 127005338427527) (lf 136354476007636) (lf 3440943) (lf 127005338427527)) (node (lf 1466419) (lf 1876069) (lf 3391845) (lf 1466419)) (node (lf 4362592303) (lf 1657384043480219696) (lf 2064508) (lf 4362592303)))) (node (node (node (lf 1089541) (lf 1441187619047604256) (lf 16712130791) (lf 1089541)) (node (lf 10805797013) (lf 7449747535) (lf 1157564759124410592) (lf 10805797013)) (node (lf 7315267629) (lf 15101305051) (lf 3350935) (lf 7315267629)) (node (lf 170428463464486) (lf 1108016365720846502) (lf 3375481) (lf 170428463464486))) (node (node (lf 13356032135) (lf 15369609413) (lf 8523849851) (lf 13356032135)) (node (lf 1297089473536073744) (lf 6510223377) (lf 3547567) (lf 1297089473536073744)) (node (lf 7449485359) (lf 1576312652513886286) (lf 3244363) (lf 7449485359)) (node (lf 68723839311931) (lf 13429788191944442740780) (lf 3539325) (lf 68723839311931))) (node (node (lf 9731956871) (lf 14564253833) (lf 1711436586065559612) (lf 9731956871)) (node (lf 12148056197) (lf 1531274456545771588) (lf 3309861) (lf 12148056197)) (node (lf 1450033) (lf 141302345490649) (lf 3293535) (lf 1450033)) (node (lf 12953559221) (lf 131407143362735) (lf 125357211287616) (lf 12953559221))) (node (node (lf 3556941829) (lf 7315529805) (lf 9445881521099734106334) (lf 3556941829)) (node (lf 12416491657) (lf 14967087323) (lf 3424565) (lf 12416491657)) (node (lf 12550840499) (lf 13134568226422340206628) (lf 3359079) (lf 12550840499)) (node (lf 8523341871) (lf 811091) (lf 139654889193596) (lf 8523341871)))) (node (node (node (lf 2483200005) (lf 7121298999747529801888) (lf 25233924200) (lf 2483200005)) (node (lf 990895282853200012) (lf 14027448519) (lf 3162371) (lf 990895282853200012)) (node (lf 11879686309) (lf 123709890928845) (lf 3506497) (lf 11879686309)) (node (lf 16711688377) (lf 9076870067985174806694) (lf 3473785) (lf 16711688377))) (node (node (lf 9731907719) (lf 125908377247941) (lf 8523833403) (lf 9731907719)) (node (lf 12953329809) (lf 15101206733) (lf 3293455) (lf 12953329809)) (node (lf 4228243471) (lf 140202833862863) (lf 3227987) (lf 4228243471)) (node (lf 68723839311917) (lf 130307430383788) (lf 3441023) (lf 68723839311917))) (node (node (lf 927837190414786694) (lf 118760544960648) (lf 1153060609606910172) (lf 927837190414786694)) (node (lf 125906229436549) (lf 990910679573217476) (lf 3309863) (lf 125906229436549)) (node (lf 35737416605713) (lf 9445746397716005191840) (lf 3408225) (lf 35737416605713)) (node (lf 16980123837) (lf 7449976913) (lf 1736788) (lf 16980123837))) (node (node (lf 12147925139) (lf 14027432133) (lf 9445881518900173848766) (lf 12147925139)) (node (lf 101166211170440) (lf 9224371956933029675162) (lf 3359031) (lf 101166211170440)) (node (lf 1482805) (lf 129757741859012) (lf 3539303) (lf 1482805)) (node (lf 12953575599) (lf 2056439) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 13221601413) (lf 9445602263833815416992) (lf 141303956299993) (lf 13221601413)) (node (lf 999903581619568782) (lf 16040845519) (lf 3252619) (lf 999903581619568782)) (node (lf 11611185293) (lf 16980386013) (lf 3227973) (lf 11611185293)) (node (lf 8254890043) (lf 8121032805) (lf 3219847) (lf 8254890043))) (node (node (lf 1122437) (lf 21878128711) (lf 16980598971) (lf 1122437)) (node (lf 15101075617) (lf 6107603027) (lf 3424537) (lf 15101075617)) (node (lf 12819243183) (lf 17114587343) (lf 3391829) (lf 12819243183)) (node (lf 11658900734477227950124) (lf 7449927759) (lf 1179664) (lf 11658900734477227950124))) (node (node (lf 6493974569610265067656) (lf 181425459019852) (lf 1153060608667254972) (lf 6493974569610265067656)) (node (lf 161635054764071) (lf 990910679573102740) (lf 3244331) (lf 161635054764071)) (node (lf 11879702673) (lf 1859683) (lf 3514795) (lf 11879702673)) (node (lf 16980091053) (lf 1657385143260479568) (lf 1835104) (lf 16980091053))) (node (node (lf 14295408773) (lf 13758931085) (lf 141304359002305) (lf 14295408773)) (node (lf 483375) (lf 68725718605909) (lf 3506487) (lf 483375)) (node (lf 1387141674136010772) (lf 129757741613220) (lf 3408241) (lf 1387141674136010772)) (node (lf 17114325167) (lf 2056419) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1106053) (lf 1441187619047702576) (lf 1728691) (lf 1106053)) (node (lf 1269907) (lf 1695823) (lf 141304224751809) (lf 1269907)) (node (lf 1417261) (lf 12839492374438441861196) (lf 3309885) (lf 1417261)) (node (lf 846776247694688404) (lf 127008828350631) (lf 3359091) (lf 846776247694688404))) (node (node (lf 13355786375) (lf 1459212463857246212) (lf 136905708208312) (lf 13355786375)) (node (lf 6509830161) (lf 6510223439) (lf 3416479) (lf 6509830161)) (node (lf 1433647) (lf 1826911) (lf 3293511) (lf 1433647)) (node (lf 9224227824150620029082) (lf 8389501005) (lf 3441021) (lf 9224227824150620029082))) (node (node (lf 13758505101) (lf 126457663250566) (lf 68726792364093) (lf 13758505101)) (node (lf 1315106069726666756) (lf 119860996235410) (lf 3293473) (lf 1315106069726666756)) (node (lf 16040583343) (lf 1585320401457348640) (lf 3244381) (lf 16040583343)) (node (lf 139100906021045) (lf 69826438291503) (lf 116561118134336) (lf 139100906021045))) (node (node (lf 12013756563) (lf 1679437) (lf 1720444884026638398) (lf 12013756563)) (node (lf 126455515504774) (lf 6376104027) (lf 3457327) (lf 126455515504774)) (node (lf 434227) (lf 59930162520101) (lf 3424613) (lf 434227)) (node (lf 8523358271) (lf 1007715) (lf 2080894) (lf 8523358271)))) (node (node (node (lf 2483101701) (lf 1441187618913386528) (lf 17114783975) (lf 2483101701)) (node (lf 12684894357) (lf 6375989319) (lf 1157564759124213952) (lf 12684894357)) (node (lf 4094009381) (lf 139103053766869) (lf 3375425) (lf 4094009381)) (node (lf 12953526453) (lf 1071983720075411622) (lf 3408249) (lf 12953526453))) (node (node (lf 891803995215036551) (lf 15369674949) (lf 8389615707) (lf 891803995215036551)) (node (lf 1319057) (lf 12396644407632502292496) (lf 3383707) (lf 1319057)) (node (lf 4228243495) (lf 1576329145188302926) (lf 3293515) (lf 4228243495)) (node (lf 68723570860085) (lf 139104127590605) (lf 3359103) (lf 68723570860085))) (node (node (lf 11745239183) (lf 14564237449) (lf 1711436585126035516) (lf 11745239183)) (node (lf 15369412773) (lf 1531274456545771540) (lf 3211559) (lf 15369412773)) (node (lf 35737416622097) (lf 141302345490641) (lf 3318163) (lf 35737416622097)) (node (lf 139101174472885) (lf 140203773255855) (lf 126456722931776) (lf 139101174472885))) (node (node (lf 5704425477) (lf 6241755205) (lf 9445881521099734106302) (lf 5704425477)) (node (lf 828759099600830600) (lf 16846135515) (lf 3473717) (lf 828759099600830600)) (node (lf 12148170899) (lf 13134550210374361710628) (lf 3408231) (lf 12148170899)) (node (lf 11732696719620923932718) (lf 811059) (lf 11732696719620923932718) (lf 11732696719620923932718)))) (node (node (node (lf 4630683653) (lf 9445602264933595545760) (lf 3080313) (lf 4630683653)) (node (lf 990895282853150860) (lf 14966989007) (lf 3187075) (lf 990895282853150860)) (node (lf 12685025453) (lf 139103322218709) (lf 3522881) (lf 12685025453)) (node (lf 136352328261812) (lf 7047274597) (lf 3506553) (lf 136352328261812))) (node (node (lf 9731907719) (lf 125908377182341) (lf 13946306041455445753914) (lf 9731907719)) (node (lf 15100813457) (lf 14027432081) (lf 3522833) (lf 15100813457)) (node (lf 7449600047) (lf 15101321423) (lf 3277139) (lf 7449600047)) (node (lf 68723570810925) (lf 138554371571884) (lf 3473791) (lf 68723570810925))) (node (node (lf 1187857) (lf 118761216065672) (lf 1153060609606910140) (lf 1187857)) (node (lf 1026919682631049348) (lf 990910679573217428) (lf 3326247) (lf 1026919682631049348)) (node (lf 4362477613) (lf 9445746397716005126304) (lf 3440993) (lf 4362477613)) (node (lf 12685058221) (lf 7449976881) (lf 126458065109076) (lf 12685058221))) (node (node (lf 14295408787) (lf 14832771277) (lf 9408965512754617893054) (lf 14295408787)) (node (lf 101166882275464) (lf 1810525) (lf 3408183) (lf 101166882275464)) (node (lf 1387141674136125476) (lf 129757741858980) (lf 3309933) (lf 1387141674136125476)) (node (lf 140200686117039) (lf 2023651) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 11074183301) (lf 1613893) (lf 141303956299961) (lf 11074183301)) (node (lf 122058542678158) (lf 14966972559) (lf 3260675) (lf 122058542678158)) (node (lf 15906218149) (lf 139103053717709) (lf 3293509) (lf 15906218149)) (node (lf 94905178124558541550665754) (lf 1941613) (lf 3342715) (lf 94905178124558541550665754))) (node (node (lf 1187977) (lf 15503843527) (lf 17114816731) (lf 1187977)) (node (lf 1351717) (lf 185823505580115) (lf 3490073) (lf 1351717)) (node (lf 16040468655) (lf 1843297) (lf 3424597) (lf 16040468655)) (node (lf 106115557187765) (lf 7449927727) (lf 139647641436176) (lf 106115557187765))) (node (node (lf 7674566190327676371080) (lf 1695949) (lf 2089087) (lf 7674566190327676371080)) (node (lf 11745419399) (lf 15101272277) (lf 3260715) (lf 11745419399)) (node (lf 12953460909) (lf 6913040483) (lf 3539297) (lf 12953460909)) (node (lf 1564735) (lf 1657385143260479536) (lf 1867876) (lf 1564735))) (node (node (lf 14295670933) (lf 15906611405) (lf 141304358969569) (lf 14295670933)) (node (lf 163831125229612) (lf 53332555767885) (lf 3522871) (lf 163831125229612)) (node (lf 101716973740181) (lf 1892455) (lf 3441009) (lf 101716973740181)) (node (lf 1144019871287689390) (lf 2056403) (lf 1144019871287689390) (lf 1144019871287689390))))) (node (node (node (node (lf 1204357) (lf 1441187619047702560) (lf 1126035161941164210) (lf 1204357)) (node (lf 1532059) (lf 5436465223) (lf 141304224555201) (lf 1532059)) (node (lf 3288703013) (lf 123709890978005) (lf 3326269) (lf 3288703013)) (node (lf 846777897163456660) (lf 131407143297191) (lf 3391859) (lf 846777897163456660))) (node (node (lf 11208351879) (lf 1459221259950268420) (lf 140754200232120) (lf 11208351879)) (node (lf 6510092321) (lf 53331750412305) (lf 3449251) (lf 6510092321)) (node (lf 3288719399) (lf 69825498701915) (lf 3162443) (lf 3288719399)) (node (lf 1548349) (lf 8389500973) (lf 3473789) (lf 1548349))) (node (node (lf 918828891648401540) (lf 14564253893) (lf 1711436586065690716) (lf 918828891648401540)) (node (lf 12148121765) (lf 1744981) (lf 3178789) (lf 12148121765)) (node (lf 16040452239) (lf 1585320401457250336) (lf 3162463) (lf 16040452239)) (node (lf 16980091067) (lf 140203773452495) (lf 1572928) (lf 16980091067))) (node (node (lf 14161240211) (lf 5436448837) (lf 141304358985967) (lf 14161240211)) (node (lf 12416508069) (lf 6241869907) (lf 3375413) (lf 12416508069)) (node (lf 3959857203) (lf 59930162274341) (lf 3457381) (lf 3959857203)) (node (lf 69823350956079) (lf 1007699) (lf 126459138850916) (lf 69823350956079)))) (node (node (node (lf 4630585349) (lf 141300197744825) (lf 2039929) (lf 4630585349)) (node (lf 846764701211852940) (lf 7449731143) (lf 1157564758855778496) (lf 846764701211852940)) (node (lf 7315234853) (lf 14832853205) (lf 3408193) (lf 7315234853)) (node (lf 136902151184565) (lf 1108012517094375590) (lf 3424633) (lf 136902151184565))) (node (node (lf 1140924421) (lf 14295801989) (lf 8389615675) (lf 1140924421)) (node (lf 1581217) (lf 15101206735) (lf 3178761) (lf 1581217)) (node (lf 3154436111) (lf 140202833862875) (lf 3342667) (lf 3154436111)) (node (lf 35738221977645) (lf 139104127590573) (lf 3383707) (lf 35738221977645))) (node (node (lf 13892722831) (lf 118761216065732) (lf 141304224653533) (lf 13892722831)) (node (lf 15369281669) (lf 1531270608053633044) (lf 3227943) (lf 15369281669)) (node (lf 4362477615) (lf 9445746397716005191888) (lf 3342687) (lf 4362477615)) (node (lf 12953559213) (lf 131407076245678) (lf 138551351017536) (lf 12953559213))) (node (node (lf 5704687637) (lf 7315497029) (lf 9445881521099733975230) (lf 5704687637)) (node (lf 101166882275492) (lf 14967070875) (lf 3506485) (lf 101166882275492)) (node (lf 12550824083) (lf 13134568226422339960868) (lf 3424615) (lf 12550824083)) (node (lf 12953575611) (lf 679987) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 4630814725) (lf 9445602264933595480224) (lf 25233924200) (lf 4630814725)) (node (lf 104464343318670) (lf 16040730831) (lf 3195139) (lf 104464343318670)) (node (lf 15906250925) (lf 15101305045) (lf 3547567) (lf 15906250925)) (node (lf 4228358203) (lf 66527500755045) (lf 3539321) (lf 4228358203))) (node (node (lf 1122439) (lf 1026937276964839556) (lf 17114833147) (lf 1122439)) (node (lf 15101075617) (lf 15101206673) (lf 3375385) (lf 15101075617)) (node (lf 91277957943850287122137102) (lf 17114603743) (lf 3293523) (lf 91277957943850287122137102)) (node (lf 11658630518499585720364) (lf 1957999) (lf 3506559) (lf 11658630518499585720364))) (node (node (lf 82209907429028706310520840) (lf 118761216049288) (lf 1153060609606779068) (lf 82209907429028706310520840)) (node (lf 1368103) (lf 972894631594852500) (lf 3162411) (lf 1368103)) (node (lf 4362477585) (lf 9445746397715736690848) (lf 3473761) (lf 4362477585)) (node (lf 139100905971885) (lf 7449747505) (lf 136353669906516) (lf 139100905971885))) (node (node (lf 117110136283283) (lf 15906513101) (lf 141304359002361) (lf 117110136283283)) (node (lf 101166882259080) (lf 53332555817045) (lf 3424567) (lf 101166882259080)) (node (lf 1387141674136125460) (lf 125909249589412) (lf 3285391) (lf 1387141674136125460)) (node (lf 17114341567) (lf 2023635) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 13221666949) (lf 55531042086981) (lf 141303956054201) (lf 13221666949)) (node (lf 122058542629006) (lf 16040714383) (lf 3293443) (lf 122058542629006)) (node (lf 15906349229) (lf 14832804045) (lf 3342661) (lf 15906349229)) (node (lf 12819341499) (lf 8389501029) (lf 3375485) (lf 12819341499))) (node (node (lf 1155085) (lf 13893165191) (lf 17114816699) (lf 1155085)) (node (lf 55528894341157) (lf 14698586323) (lf 3522841) (lf 55528894341157)) (node (lf 12819226791) (lf 53332690051153) (lf 3473749) (lf 12819226791)) (node (lf 12953559227) (lf 8523735119) (lf 105565196386356) (lf 12953559227))) (node (node (lf 7674638256168252850312) (lf 1794253) (lf 1720444884832075870) (lf 7674638256168252850312)) (node (lf 15503581351) (lf 16711885013) (lf 3309867) (lf 15503581351)) (node (lf 11879686289) (lf 194620404039779) (lf 3195235) (lf 11879686289)) (node (lf 4362592315) (lf 1657385143260282928) (lf 1884262) (lf 4362592315))) (node (node (lf 117110136283269) (lf 14832738445) (lf 141304358969537) (lf 117110136283269)) (node (lf 1433773) (lf 68725987057749) (lf 3522875) (lf 1433773)) (node (lf 846777897163571364) (lf 13208364209916567371846) (lf 3457393) (lf 846777897163571364)) (node (lf 1581121) (lf 2056371) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 9798992004) (lf 11806208975238779502624) (lf 17114800375) (lf 9798992004)) (node (lf 1794203) (lf 6376005711) (lf 141303956119745) (lf 1794203)) (node (lf 4094042157) (lf 139103322218715) (lf 3277119) (lf 4094042157)) (node (lf 516135) (lf 1108016365720846534) (lf 3252619) (lf 516135))) (node (node (lf 13355835527) (lf 14295867589) (lf 2056315) (lf 13355835527)) (node (lf 53330676293649) (lf 6510223437) (lf 3514795) (lf 53330676293649)) (node (lf 4228259887) (lf 69825498701903) (lf 3195211) (lf 4228259887)) (node (lf 35738222026805) (lf 68726792429645) (lf 3506557) (lf 35738222026805))) (node (node (lf 148439304617999) (lf 13356277897) (lf 1711436586065690684) (lf 148439304617999)) (node (lf 15369347237) (lf 51132995510293) (lf 3227941) (lf 15369347237)) (node (lf 8781505959783715618958) (lf 1585320401323032608) (lf 3211615) (lf 8781505959783715618958)) (node (lf 106115557138605) (lf 140203773452463) (lf 123158187999296) (lf 106115557138605))) (node (node (lf 1220629) (lf 6241787981) (lf 141304358887647) (lf 1220629)) (node (lf 12416508041) (lf 6376087635) (lf 3391797) (lf 12416508041)) (node (lf 483379) (lf 13134568226422340206660) (lf 3539301) (lf 483379)) (node (lf 8523341883) (lf 1007667) (lf 139653412798566) (lf 8523341883)))) (node (node (node (lf 2483134469) (lf 141300197695649) (lf 25233924200) (lf 2483134469)) (node (lf 990895282853200020) (lf 7449862223) (lf 1157563659344150720) (lf 990895282853200020)) (node (lf 7315365933) (lf 16980353243) (lf 3440961) (lf 7315365933)) (node (lf 16711622837) (lf 1108016365720617126) (lf 3449251) (lf 16711622837))) (node (node (lf 145136608681988) (lf 15369543813) (lf 8523833435) (lf 145136608681988)) (node (lf 1843361) (lf 14027448465) (lf 3227913) (lf 1843361)) (node (lf 7449468967) (lf 15101321435) (lf 3244369) (lf 7449468967)) (node (lf 68723839311925) (lf 139104127393965) (lf 3408255) (lf 68723839311925))) (node (node (lf 13892706439) (lf 114362498449544) (lf 141304224653501) (lf 13892706439)) (node (lf 125906229502117) (lf 1531274456545656852) (lf 3260711) (lf 125906229502117)) (node (lf 3288719377) (lf 8302034753247350751392) (lf 3375457) (lf 3288719377)) (node (lf 139101174472877) (lf 139654017433774) (lf 139650862661696) (lf 139101174472877))) (node (node (lf 46732801122309) (lf 7315628109) (lf 9445881521099197104318) (lf 46732801122309)) (node (lf 96768164659336) (lf 14698569883) (lf 3522869) (lf 96768164659336)) (node (lf 102266662445202) (lf 130307497435301) (lf 3457383) (lf 102266662445202)) (node (lf 140200686117051) (lf 1666398938913718322) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 10000343173) (lf 9445602264933327044768) (lf 25233924200) (lf 10000343173)) (node (lf 122058542678170) (lf 16040714439) (lf 3227907) (lf 122058542678170)) (node (lf 12684992677) (lf 139103322218701) (lf 3178821) (lf 12684992677)) (node (lf 4094124083) (lf 8121032807) (lf 3187075) (lf 4094124083))) (node (node (lf 9731907717) (lf 1630279) (lf 16980599003) (lf 9731907717)) (node (lf 15100813457) (lf 1008921229322190992) (lf 3408153) (lf 15100813457)) (node (lf 11879702695) (lf 17114587355) (lf 3375445) (lf 11879702695)) (node (lf 11658900736126696767532) (lf 8523735143) (lf 3539327) (lf 11658900736126696767532))) (node (node (lf 82209907429036952849072140) (lf 745551) (lf 1139548160517701820) (lf 82209907429036952849072140)) (node (lf 6912598055) (lf 990909030104334484) (lf 3195179) (lf 6912598055)) (node (lf 12953460911) (lf 9445746396616225063072) (lf 3490145) (lf 12953460911)) (node (lf 16980091061) (lf 7047094321) (lf 139652204838996) (lf 16980091061))) (node (node (lf 12147925125) (lf 15906480325) (lf 141304359002337) (lf 12147925125)) (node (lf 385069) (lf 68725987057755) (lf 3473719) (lf 385069)) (node (lf 1387137825643986964) (lf 1062975421309026468) (lf 3375473) (lf 1387137825643986964)) (node (lf 17114325179) (lf 2023603) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 7231862348606289805445) (lf 46734412128261) (lf 140754200477912) (lf 7231862348606289805445)) (node (lf 1318945) (lf 8781650092566125265038) (lf 3326211) (lf 1318945)) (node (lf 15906218125) (lf 16980353237) (lf 3211591) (lf 15906218125)) (node (lf 12550824091) (lf 7315693645) (lf 3391869) (lf 12550824091))) (node (node (lf 9731940485) (lf 15503777927) (lf 16846119099) (lf 9731940485)) (node (lf 55528894275589) (lf 14295916691) (lf 3244315) (lf 55528894275589)) (node (lf 11745419407) (lf 53332690051105) (lf 3490133) (lf 11745419407)) (node (lf 139101174472891) (lf 8523735087) (lf 1474612) (lf 139101174472891))) (node (node (lf 7674638256168252833928) (lf 1794255) (lf 1720444884832075838) (lf 7674638256168252833928)) (node (lf 15503515783) (lf 16711950553) (lf 3326251) (lf 15503515783)) (node (lf 12953460881) (lf 15504023779) (lf 3342691) (lf 12953460881)) (node (lf 69823350956091) (lf 1657385142991847472) (lf 2031736) (lf 69823350956091))) (node (node (lf 153933775536136) (lf 15906480269) (lf 141304358772929) (lf 153933775536136)) (node (lf 1532079) (lf 68725987057741) (lf 3178813) (lf 1532079)) (node (lf 846777897163571348) (lf 13208364209916567371814) (lf 3482023) (lf 846777897163571348)) (node (lf 35738356260913) (lf 1859795) (lf 35738356260913) (lf 35738356260913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6122f5c31f08ad 0x11822f6c0770192 0x46404645ef8852 0xf941644117822e) (w 0x7cc0804119888a 0xf9423041ef83de 0x15862d0856083e7 0x9e402245f18af2)) (q (w 0x17ce036817484f3 0x16b427845f582c6 0x167a25ac4b50bef 0x17ee2a885f98b42) (w 0x124424984c50185 0xedc22f45fd8002 0x7403980068bff 0xb4a300c2d105a6))) (q (q (w 0x16b42d5460387f6 0xb52303c59d0c0b 0x17e42bc4609845a 0x18361ec84450c17) (w 0x402267c575099d 0xdf20f8c1ed03e2 0x16b42c4460f86b6 0x184e20986118b56)) (q (w 0x185621a847908a9 0x160e255858307dd 0x109230bc5a10a19 0x166429346198322) (w 0x187621a84548c37 0x187e2d585ad0a9d 0x11d420f4621868a 0x18962c784e88c47)))) (q (q (q (w 0x1544313c5a10a71 0x12942c684128c53 0x155a316c5530c57 0x18be28885578ab2) (w 0x1172318c61709cd 0x163c29d46338852 0x18de2d085508c6b 0x104a31cc22705a1)) (q (w 0x18f6251863b8b16 0x31407a463f8a72 0x10d4229464182b6 0x10a40f184608c87) (w 0x187623b861c8c8b 0x824323c62b0a1d 0x12ac28582088c93 0x17dc285464b8b56))) (q (q (w 0x193e0ad81008c9b 0x5dc31ec63d09cd 0x4b40c4465182c6 0x89c16c412d8262) (w 0x19560b181768ca7 0x15da32bc4070bc5 0x196e2b486598b5a 0x14aa32ec64d0411)) (q (w 0x3ec12c84dd0a96 0x19860b5817e8cbf 0x3140c2466380ea 0x3ec25084de8ccb) (w 0x139c2d0858a89bf 0x19a60eb84548ccf 0x118a335c4390201 0xc7c169466d876e))))) (q (q (q (q (w 0xc3418e82608cdf 0x94413882528ce3 0x19d62d084e68ce7 0x14f62b2857f0a79) (w 0x89c18e807305b1 0x192e32584628cef 0x108233cc5590a7d 0x163c2c6467b831e)) (q (w 0x104433fc50f0cfb 0x15a2341c2090d03 0x10bc23045698b5a 0x1a1618782608b5b) (w 0x3ea343c3ed0599 0x19642d544dd89ba 0x3ca32cc45f0b57 0xc64334468981be))) (q (q (w 0x193632682048d17 0x1802312c6250b45 0x163c2d146018ce2 0xbae17584048d1b) (w 0xc74113807905b1 0xaf415f8261000e 0x78c0c446018c02 0x78c32681888d1f)) (q (w 0x185e30b859e8c9b 0x9dc1d94691840a 0x1a5611583748d27 0x11a221fc43f0809) (w 0x163c27a4697886a 0x161c24b44f58b62 0xdd408d83b28d33 0x754080469b86e2)))) (q (q (q (w 0x1a6429441c38386 0x5ca34cc2590002 0xf8c1b4469d82c6 0x1a861d583708d3f) (w 0x622351c1e30411 0x58c0c446a587d6 0x7140ec81008d4f 0x7661908684838b)) (q (w 0x1a4a24fc4a1093d 0xdcc07a8375022a 0x1982250c18f0196 0x17b4003866180e2) (w 0x1aa621484448d27 0x402355c1e30d4d 0x10dc21c8261075e 0x7640e2845908aa))) (q (q (w 0x1abe21484488d5b 0x5da273c63709cd 0x17ec1a346378176 0x1ac60c785be8bf7) (w 0x1ad620486b38842 0x12ac27881db0d4d 0x92407a46b78a6e 0x7bc0c8815b084a)) (q (w 0x5dc0d780bb0b8a 0x13c425584e50bea 0x1adc16583ed0312 0x1ad403681db05fa) (w 0x6442e246b581aa 0x58c0ba81af0d6f 0xb2c29f84a709da 0x139c0ba46b980da)))))) (q (q (q (q (q (w 0xbf405281af0686 0x1ae41f686b700da 0x6342df44e785fa 0xdc41ce85da8d6f) (w 0x167c22286b98736 0x2941a185510946 0x91427386b70b8a 0x11ac213841f0842)) (q (w 0xe1420483230d6a 0x1122273c2fd0706 0x18c410246918d22 0x2940d786b582ea) (w 0x17042e4806d02c6 0x12ac27886a68b83 0x1aee2df86b78b3a 0xe6c1ce83730b81))) (q (q (w 0x39417e86bb088a 0x76c210818f0322 0x139c2348471084e 0xe0c1c280d50812) (w 0x139e16e841e88d3 0x11a623484090ba2 0x193221ec43d0201 0x17140b180a5035e)) (q (w 0x3540c781910b7e 0xe9422345c18bc6 0x12f625484bc8d77 0x7c2234c4690b81) (w 0x2b410c8217039a 0x1af615483448b83 0x11a620484690841 0x111416786350b45)))) (q (q (q (w 0xdcc1ba839b0436 0x11241f282ca8c6b 0x129425385a30a7e 0x17d4253c4e909da) (w 0x3ea35fc1af0a7f 0x125c24c86c189b2 0x1adc0f486c38002 0x5dc0d981ab002a)) (q (w 0xb3c16583ed02ea 0x168c25284e90a76 0x125c00044e980da 0xb2a35bc499092f) (w 0x168c1f684a50a76 0x6bc253844902ea 0x9b422246c580da 0x1b2603382ce8d8f))) (q (q (w 0x1a27dc4a909f5 0x5fc2f686cb82d6 0x1b3e06e81008d9b 0x13ba368c06d0ca9) (w 0x13a422244a98952 0xf9c253817489d3 0x129e36281af00da 0x109c0c481db08e5)) (q (w 0x13c42d1844507ce 0x14dc29d84ab094a 0xb2c1f2844489df 0x1b161f183668a6f) (w 0x1a4a294c52904b1 0x6ec08046d38392 0x74c0e081008dab 0x1b360c786cd0383))))) (q (q (q (q (w 0x112230bc6170895 0x14e42cf82c907ca 0x15fc2be46d78946 0xd1c1f085550afb) (w 0x1b6604382f08aab 0x5da36dc43b066e 0x64421046dd80da 0x197434746df8906)) (q (w 0x18c0b7465d83c6 0x68e04281a280c7 0x1fa370c3ad06e5 0x12d603686a7096a) (w 0x124624984910001 0x11ca249c18f0d25 0x1ae42744693866e 0x10a40c88423048a))) (q (q (w 0x129c2e2847d0bc6 0xbf41c180d50812 0x63c36944e988d2 0x1b8e19d848a8da7) (w 0xbc2a285970959 0xaa415c800d0656 0xd1c16582cf050e 0x154429d807f0686)) (q (w 0x168c25184a5096e 0x116c35c84450b3e 0x171405282fd0dc6 0x13bc1918342894b) (w 0x14e425186b90aa2 0xf9421482cb0bc6 0x171405284a505fa 0x63c21182450da6)))) (q (q (q (w 0xe1401480d50812 0x11a427485bf0706 0x37436643838bc2 0x13a42df838300ce) (w 0x8421c1c5e10052 0x120c2e240b18162 0x2c24b44698706 0x139426c86d10932)) (q (w 0x6b40a684ab01f6 0x193432e84f1034e 0x78c0b1868f096a 0x12662c784b8892f) (w 0x11d406a84970bc5 0x75c24944a3814a 0xa423484a30b7e 0x10d423544698706))) (q (q (w 0x11ac09e86ac8927 0x125c35844a3886a 0x128c2f14497814a 0x10841c284970476) (w 0x3541c1840908d2 0xe1436f85c4870b 0xe0e2e884090706 0xe0c014823b0c01)) (q (w 0x108a014c38305ba 0x8cc1ba438385ba 0x10a40f186908467 0x11a6034807e870b) (w 0xd1a24bc083011d 0x21c04744a38c5e 0x12ae1ce8444894b 0x6860d0819f0809))))))) (q (q (q (q (q (q (w 0x12d61d281b3088d 0xcac12c861b0a8d 0x14609f80508657 0x176209fc1c70da9) (w 0xa420f81c785be 0xb7c20f44b98812 0x13a610d82d889b3 0x12e42f1847b0bb1)) (q (w 0xfac1b444b98052 0x13c632c83da89df 0x114c1fe811102f9 0x12c02e4111822a) (w 0x14ee1db845c8a73 0xe322a2c58f0b61 0x24a2cfc40906be 0x1a342b146018082))) (q (q (w 0x6f40e681008c37 0x73616f8422837b 0x15ea317c297079d 0xdfc2b683db0b1e) (w 0x19662f883da8af7 0xc5c348c2b106ad 0x158e2c785628d5b 0x15ba2a2c5450ad9)) (q (w 0xe74223456f8afe 0x15962bf85648d73 0x1632366c4090845 0x1a36224858d8d1a) (w 0x17bc308c611081d 0x1b56042808e8da7 0x5f2011c0230719 0x102c1c646df8802)))) (q (q (q (w 0x1b9620081808dc7 0x103a24fc49f0001 0x76c10946e78b1a 0xd6c1bf46e9834a) (w 0x1bb61db83da8dd7 0xa7a289c5150a25 0x1514231429f809a 0x15b62c7856c8ddf)) (q (w 0x6fe0e781bf0201 0xdca2c7c29104a9 0x185c10346f1822a 0xb7c2124207873a) (w 0x4040fb846c8de7 0xfc423846f5887a 0x6413c446f88de 0x146012805084f3))) (q (q (w 0x1a22031c19f00c5 0x62c320419f806a 0x4460ea811088e3 0x20eac49d0001) (w 0x126c0004495892a 0x126e26a80fa8003 0x3ea24ec4d701f5 0x138c09a40fb89b6)) (q (w 0x4d6270813489ab 0x9620cdc4fd0335 0x149c12c44d78a4a 0x1386295825889b7) (w 0xaea12cc52d04b1 0x14c415d44e38a6a 0xaee29982ba89fb 0xd72292c55f06b9))))) (q (q (q (q (w 0x16141f7435d8aba 0x10ce2cd843287df 0x13521f7c5a107dd 0x156425d44d58afe) (w 0x12ce28a84b28977 0x126a0cdc5150335 0x165c26b449b8b2e 0x12562cc849489af)) (q (w 0x136a24ec5990939 0x16641ae44db8b32 0x12be2c384ae86bb 0x1332263c587098d) (w 0x161c28c44cd8b0e 0x14662c385208a2b 0x227ec58709f9 0x15d407d40018aea))) (q (q (w 0x12c62a584b081f7 0x146a261c54b0985 0x152c291451b8a96 0x148e2a585488a43) (w 0x13820eac54b03a9 0x152c27144e18a96 0x134e28484d289c7 0x82a282c5090a09)) (q (w 0x59436145098d02 0xec408e84548a4f 0x104433381748a57 0x19fc102452d82c6) (w 0x55434145318822 0x14ae29584508a67 0x109c1c883b508bd 0x145c111442787f2)))) (q (q (q (w 0x14d615c86988a2f 0x5f413d811b0761 0xfc41fb845308aa 0x189c34381748a93) (w 0x454335454b8cea 0x11b22acc45908aa 0xc942d6455d886a 0xa8c15382588abf)) (q (w 0x15fe217845c8aeb 0x15fa2c2c39f07b1 0x5a40d1457f864a 0x13842b983a88b0f) (w 0x157c30f83428753 0xb322b9c2f5064a 0xbd4164459780ce 0xbd419283428b33))) (q (q (w 0x18140f982ca8b37 0xd0c2a8854f0c4e 0x140607d85008a9f 0x1ec16941b98372) (w 0x9ee13d84548b43 0xdf22d6c31b0c71 0x62231cc35b076e 0xdc02f464187ce)) (q (w 0x11e42ae4037807e 0x19ae1cd83d88ccf 0xd1a33fc1f50429 0xbf41a34681854e) (w 0x1a2621486b88d07 0x141a0dac4ff0369 0x7ae0ca81eb01f6 0x117a283c42d0891)))))) (q (q (q (q (q (w 0x19fa34cc1270252 0x190434c467f815a 0x1472320c127024a 0x1bde0098223093e) (w 0x141a37cc1070895 0x1b1422246fb8352 0x1baa37ec3a704ca 0x164237fc129024a)) (q (w 0x10541b487018aca 0x87429a470386b6 0xdf2382c2cb059e 0x1652383c28b051e) (w 0x9941114709897a 0x1c361ad83668e17 0x9be135826f06d9 0x1c3e0c183fd08a9))) (q (q (w 0x111a384c709082d 0x42437c46c58d8a 0x1be619384608213 0x462388c43108bd) (w 0x11ca389c26504d2 0xae4164471587f2 0x1c6614383428e2f 0x138238dc4fb0ae1)) (q (w 0x14a238ec327064a 0x166238fc327064a 0x16dc23145998572 0x1c8e23a86428e43) (w 0x1112392c2fd0685 0x185c10547278856 0xada30bc1b1074a 0xb2a15bc2530ce6)))) (q (q (q (w 0x1c8a314c3430c52 0x187c22e427b84f6 0x10c049461f8686 0x16602480588ce7) (w 0xe0c03d83f505a5 0x1ca614a83ce8e47 0xd1a395c62d0685 0x1bfc104462d8c5a)) (q (w 0x1c1c1a246ff83c2 0xe9c10e81188e0f 0xd1a08cc5f90c4e 0x35c0c443a78e32) (w 0x8e41be471983c2 0xa24142837c8e5b 0x3ca383c7070e5f 0x82a398c0d50292))) (q (q (w 0x1ac167415182a2 0x19f420747338442 0x12e41c445538aa6 0x19f6203845b070e) (w 0x109239ac1af088d 0x10a4306473785ba 0x17e435c4739876e 0x10a4278473b8b5e)) (q (w 0xb0c20244f1873a 0x8e01080228e7b 0xf8239fc4790925 0xaa42aa47418552) (w 0x154c1a3455582aa 0x186e30d844a8aa7 0x112a3a1c2a1049d 0xeb422b45fb8bf6))))) (q (q (q (q (w 0x1d1e20484208e8b 0xa61c380290711 0xdc23a4c35f06e5 0xc7c30a474b86be) (w 0xd7c014461583a2 0xef422e474d8812 0x16ae2d583d88e9f 0x15723a8c3b70a76)) (q (w 0x16342224753880e 0x1d56214840f0b1b 0x1d5e16d822b05a1 0xda22a2c54508bd) (w 0x82a3acc35b0726 0x117a084c1b10212 0xb2a3adc4290c26 0xb223aec2e305ce))) (q (q (w 0x17dc2c442c98c7e 0x10161af84048c7f 0xb4a3afc16302e9 0x26a00ec2d1003a) (w 0xb623b0c46f028a 0xd9a3b1c079045a 0xe1a380c4110e02 0x1d9620583c50476)) (q (w 0xb5a3b3c22b05a9 0xd7c34a476986de 0x1db611583788ed7 0x188a3b7c4a90acd) (w 0x6340bf4623880e 0x1d4e23a87528ee3 0x107a3b9c409083d 0xd523bac47b080e)))) (q (q (q (w 0x9dc1d847778166 0xd9c2f883d88ef3 0x17c6057835086cf 0xdc23bdc3330699) (w 0x19c0ba477d8456 0x1af605186bc8eff 0x8fc1af80df0dc5 0x1e061db875a8dc7)) (q (w 0xb4a3c1c22b05b1 0x191c10542d3857e 0x1e1608f83b28c8f 0xdd23c3c2bf0ecd) (w 0xccc1a7478986be 0x1e360f182028f17 0x1dda35dc1b10d75 0x4741d94777866a))) (q (q (w 0xbc618482f08f1f 0x118a184c4fb0e41 0x3a412846218c42 0x1e46021805e8e43) (w 0x3b23c9c18d0841 0x2ec1bc479581aa 0x1e6611d82528f2f 0x18da3cdc0df01e1)) (q (w 0xc4c168463780ce 0x1e7e17984568f3b 0x161a3d0c1af0409 0x4ec1e7458783ee) (w 0x32c0b4817c8f47 0x193e0ab864e8f4b 0x1e9e0f381e90cbd 0xa7a380c39d0e01)))))))) (q (q (q (q (q (q (q (w 0xbf436b429f855e 0xab415882608daf 0x4740ce81008f53 0x5ba0cec45508a2) (w 0x3aa0b7c06102f6 0x5d200dc01b002e 0x43422540eb8a4e 0x51414e83cc82f7)) (q (w 0x6cc0bd8172879b 0x114a0bdc5f90cea 0x115a293c3170762 0x1424179839b034a) (w 0xaa4053834707c2 0x2b4108450982aa 0x1bbe377837e8f57 0x18d227ac4f508bd))) (q (q (w 0x121c37947ad80ce 0x62c0dd87a48f5f 0x1ece13a82548f63 0xec23dac27506e1) (w 0x1a023dbc27f023e 0xfec16b47b985f6 0x13a603384e88f77 0x14fa3dec63d02e5)) (q (w 0xc8422847bf85fa 0x2dc15a80368f83 0x9fe13f8784806f 0x1012014c4090051) (w 0xe4c31c44058812 0x1c0e1ca87028c73 0x9ea08cc3010231 0xe64380427b886a)))) (q (q (q (w 0x109e1f884268e03 0xe3a30bc1530c2d 0x9ea1c5c38b07e6 0x99c37e427b88ea) (w 0x1bf61808712871f 0x962389c035000d 0x1da23c2c2f505f6 0x115422c870f07f6)) (q (w 0x1da603d81d7063e 0xfec08d877905ad 0x75c334870f08b2 0x24a334c31f00f6) (w 0x2fc0bb470f8f6e 0x1f0e23b86968f6f 0x1dbe0bb876f06d5 0x65e0ca81970311))) (q (q (w 0x49c352c6a506fd 0x1bdc03f41298252 0xd5e05c83568def 0x1ae23e2c3c70715) (w 0x186c3ac469f8d3e 0x1f1e23a86968c37 0x1f26092812f07bd 0xaea3a7c3e50e9d)) (q (w 0x1a3420942e785ce 0x54605081508d1b 0xda413683a10cbd 0x87c166426d86d6) (w 0x17ce0b285f2843f 0x9423e5c3ff05ad 0x134406c422d845a 0x1dac2ee47cd83aa))))) (q (q (q (q (w 0x1b435a47cf8bb6 0xedc1c986ee8fa3 0x124425646ef86b6 0x1f4e3db84ad805e) (w 0x1b743e9800b0bf9 0x101c3e347d380da 0x7a427a86a68f8f 0x17f227ac0d70786)) (q (w 0x1f560b981750022 0x197c3ad812f0d4d 0x6ac18082f90f4e 0xa1c1ec475b8366) (w 0x162430283bd08ba 0x17fa3ebc5910afa 0xedc27847d98852 0x1f6e1d2865e89e3))) (q (q (w 0xca23a1c2370e85 0x1cfa3eec4db0a8e 0x294324473f8816 0x1f8605282088fbf) (w 0xda23f1c0110181 0x137a1b4c10b021e 0x80a3f2c1a7035a 0xe4c27846318c62)) (q (w 0x1f9e17e84a689e3 0x1b023f4c6b70e3d 0x11123f5c0c1098e 0x1c2c3f6c42b05f2) (w 0x1fbe1fb817c8e17 0x191a3f8c3bb0cbd 0x10a422347f3814a 0x1ae40b187d48feb)))) (q (q (q (w 0x12a421481af0d76 0x1f642d785f90b6e 0x101c1c146bb83c6 0x10a439d845e8fab) (w 0x7fc2ff473b876e 0x15dc2d986b907b6 0x15ac2b4856f0bf2 0x15de21483b7073a)) (q (w 0xe7e1d0839f0cbd 0x5ca3fbc0690d85 0xf0422e47f982ca 0xbe438b43c1864e) (w 0x1fee0ef87108e2f 0x11123fec4df0ae9 0x111a3ffc42b05c6 0x197a400c42d0356))) (q (q (w 0x10a429d4803820e 0x1e8605287a0900b 0x1fa1a7c2db069d 0x127426547d38fa6) (w 0x111413383d8900f 0x15f42c585f90746 0x201c06c48098b22 0x117c3ec83bf100f)) (q (w 0x77c26e480b8d4e 0x10c42ff41df83ca 0x203e1f1837e901b 0x4ae095813306fd) (w 0xf7a408c0d301dd 0x14ca409c28f050e 0xa3431948158142 0x20662168446902f)))))) (q (q (q (q (q (w 0x6da40dc1e308bd 0x2f40bc45018a02 0x6a440c481d835a 0x72c24282189033) (w 0x160e0cc8582903f 0xa36142828d07b1 0xaa410c3bf08c5 0xbe4294402b8092)) (q (w 0x6ac3fc48238602 0x11e09880468ff3 0x4c6112851b0991 0x209620583c70f85) (w 0x13720b3c1670b05 0x126c0da458383c2 0x84c0dd864e836b 0x6ee0fa847f042e))) (q (q (w 0x209e0f8864f0421 0x15643d884390a4d 0x207c0ab81110c9e 0x7e408041118396) (w 0x207e01f801e8a4f 0x5ca414c1af0895 0x6b426e482b87ce 0x20ac224482d834e)) (q (w 0x4c609880c28893 0x26a417c35b06d5 0x102c0fb846f079a 0x1d821e6c6f50202) (w 0x1e221e6c3cd03f2 0x21408046f58196 0x714049808f0082 0x20c60e184548ec3)))) (q (q (q (w 0x20ce0d680bd02e5 0x17f600a81ad0bf9 0x19260f0814d0c91 0x1b560e286d50201) (w 0x25a042c085104d 0x23a413c08503e2 0x57c0224835810a 0x20d4046821104fa)) (q (w 0x442022c08503e2 0x56c0f84111890a 0x20d6035849e84fb 0xf6a41bc3bf08bd) (w 0x42c0614839877e 0x20f60ab81bc9077 0x7a317c62f0711 0x1b8200fc37904fe))) (q (q (w 0x182c35c483f818e 0x17b433280448c17 0x10f42c340458392 0xb435b443d8202) (w 0x114413a8352805b 0x10d423b83350a56 0x199637081008b0f 0x1992103c155040d)) (q (w 0x4dc0e187a50dbe 0x3ca332c0f101ea 0x70421e47a582b2 0x167430287d8887b) (w 0x210e28985809083 0x1e52332c0cb0cc9 0x1baa3cac1490176 0xd43cd471b8e36))))) (q (q (q (q (w 0x96c11a824e8f37 0x11d433d48458e52 0x3140804847880e 0x21260bf818502d2) (w 0x8a43c7484b8382 0x1fbc1ba884d86e6 0x73606581cd07e6 0xd7c37a824b0941)) (q (w 0xeec06b837e8943 0x1f6e1d187da909f 0x16f2428c4810de5 0x4bc22f45bd83a2) (w 0xf8414483da90a7 0xf2e1e5847290ab 0x1366203847b09b1 0x215e24083190be1))) (q (q (w 0x1f0e1e2840b0f85 0x20e20c9c1710325 0xa441214839829a 0x1cd242cc25104aa) (w 0x16a422f820307a6 0x19d425486050a1a 0x3ba101c17509ca 0x152a378c0c70de2)) (q (w 0xfcc1ba485b802a 0x1556053855490bb 0x38a2a2c5450dd5 0x38e07a80f1026e) (w 0x197a42fc7a708bd 0xd1a430c30105f2 0x1bca431c0a30552 0x55410446f38322)))) (q (q (q (w 0x17f436e4865814e 0x1d022fec06d02ea 0x7742c1474182aa 0xf1c0fc84928b07) (w 0x12a42fa48678816 0x21ae01d80f490d3 0x1cf2390c72110b9 0x84a031c0630106)) (q (w 0x84e05685c104fa 0x10d423582990ab9 0x1cf60d1810084fb 0x1bd637a824b0cc9) (w 0xe2239fc3c70e7d 0x3343c44389878e 0x18bc1c6486d845e 0x73c0f7873e8c5f))) (q (q (w 0x20ec2fa41bf837e 0x1b3c1c441ef8da2 0x1a821c4c40b0202 0xc3c22b46a18452) (w 0x7dc293430f886e 0x149e18c861c83ef 0x1d6208fc11f0119 0xab43bd46598cb2)) (q (w 0xa9615283448e7f 0x1f023bdc1d51059 0x2dc02e47c18756 0x20ee0a6882c816f) (w 0xa021dcc3b90fe1 0x8a419082b30086 0xbbc16142818756 0x18c40ba406580ca))))))) (q (q (q (q (q (q (w 0x1bb2161c16303c6 0xe4c2bb42ef872e 0x6ee0c581ba8643 0x732088c18b0221) (w 0x62c02241cd90a2 0x4a606b8128808b 0x1962042c0ad0109 0x75c33045778726)) (q (w 0xdbc08d87788c63 0xff422b840305ae 0x1ec0c2831f02fe 0x1da4334465983ae) (w 0x7360c781cc8cd3 0x209a022c0ad0089 0x20940ce46ed815a 0x21c031455d8aba))) (q (q (w 0x1da608783da80c7 0xa7e19c83c5053d 0x29c15484a310c9 0xce40fc83ca814f) (w 0xa7e11d829e8797 0x78c1e183090e31 0x128e0f184628613 0xd423f8c1c31091)) (q (w 0x1e2a412c307065e 0x12a432a478b855a 0x2fc07548278b2a 0x14aa075c81d02f2) (w 0xafc337481d886e 0x120c3a3466f80e6 0x1c26384807e90df 0x77c102883b0411)))) (q (q (q (w 0x136026809a9077 0x21c6086810507c1 0x982439c11b01a5 0x204218dc30b0636) (w 0x20463d180fd81fa 0x77a437c19110dd 0x20b4075487582a6 0x81443a820a81d7)) (q (w 0xdae006836a90eb 0x102c23b83350ab9 0x3dc416455d886a 0x1f8207bc83b10ea) (w 0xc401547e18296 0x21d60b281749077 0x82a24bc073092d 0x21de0d68179020a))) (q (q (w 0xb0a3a3c1910e8d 0x1e0a161c1ad02a6 0x8c4130478385b6 0x21e6189855c8463) (w 0x20ea3b0c0ab0ec1 0x12402d487b846e 0x9c414a826080b7 0xa5615e82d084e3)) (q (w 0xec079487d8616 0x2206010825290ff 0x1cfe18982db0e7d 0xf2407082410721) (w 0x88e28e822281c3 0x90616d82ad0699 0xac616d82b10699 0xfec1c8c7c104c1))))) (q (q (q (q (w 0x1f0a118c2310f3a 0x79c26e43fb8662 0x16f60eb85bc8a3b 0x82c10281530b05) (w 0xc7c38785ea8b07 0x1c3e0af886a8bd7 0x127a3ccc2af0f31 0x2fc1b547c180d2)) (q (w 0x341b6436b88d2 0x78c298436d8016 0x21ae15e86da8f87 0x161a321c1a50c85) (w 0xbba2c3c313015e 0x57c0584883820a 0x10c40f384608163 0x221617e868c88c3))) (q (q (w 0x168a15dc2bb07dd 0x58c101462b8c56 0x35c2a242038852 0xfcc34d454583d2) (w 0x210e42183dc910f 0x11622f8c3070be1 0x18fc35341cf839e 0xc9c1de84628c7f)) (q (w 0x1fc00682ce9113 0x189c2ad84bd00d6 0xc34435488b8aa2 0x42437d86c090d7) (w 0x223e3998704911b 0x116422b84350919 0xb2c006853488b3 0x1902448c07f059e)))) (q (q (q (w 0xa9c2c246138c26 0x1ef60d787bc8b0b 0x224e0c5813f1091 0x1846214861108bd) (w 0xd9416c82f30895 0x14140db48958436 0x1a4618886908a0b 0x88a44bc1e70e21)) (q (w 0x1922111c2ff09be 0xbdc3934899814a 0x189c2fc85368e4f 0x1eda29bc4130b16) (w 0x2fc33a856109de 0x7840ee86c289df 0x1bce24386f29137 0xedc214860b07b5))) (q (q (w 0x112a305c39d0726 0x284105489d858e 0x1ac0ea489f82aa 0xe1c0a083ce9143) (w 0x14643964387871a 0x232294c5291147 0x2f441548a58082 0xb42415c4b50366)) (q (w 0x11dc2f848a785ba 0x1ed63da869a9153 0x4d61bf856d0269 0x112202dc03300b5) (w 0x17a21bfc6750bf2 0x12a434e444985fa 0x170441e82128bd3 0x5cc1f386b88b83)))))) (q (q (q (q (q (w 0x159c2b284a90b4a 0x93a2b2c39d0eb2 0x1ef2019c23f0066 0xc543c1424f82c6) (w 0x1d9c1ff83748f07 0xd3a3dec2dd0456 0x1bf4316434f862a 0xf5c325462d85fa)) (q (w 0x1ba4278483d8c42 0x2104223460b8c16 0x86410b81a503b6 0x10a41ce860b0292) (w 0x8661de8860842f 0xe2a305c3210c71 0x78c37746e9878a 0x1c7c217853a8ddf))) (q (q (w 0x14ee28f851909b6 0x14a63dc87070a51 0xec2420c8a30d81 0x15b4352425b84b6) (w 0x2d410b43b189f6 0x1a961c9870c842f 0x1940d0470d873a 0x686151832a80cb)) (q (w 0x6d60f381e90369 0x117c2db83b10b61 0x14ee29d872c8763 0x1a32451c5690c0a) (w 0x78c0da48ab8852 0x1dde15a8776836b 0x197a294c59b0a51 0x2943e148ad912e)))) (q (q (q (w 0xafc03982d68f87 0x196c1ec48af8456 0x1fae1b487ea8cb7 0x82236cc30d0db1) (w 0x50c34b48b1820e 0x67621a846d033a 0x1a5e2b085f90d89 0x1e220a1c143079d)) (q (w 0x39c074838d048e 0x1942123c40906be 0x11a623480690016 0xbaa362c2b300b5) (w 0xb0421f42eb8582 0x1c403b8006887f 0xaf418682d09167 0x73e1d781ce916b))) (q (q (w 0x61406886cb02fd 0xebe19688a881a3 0x1b62158c3110561 0x21b400346cb857a) (w 0xe6c3cb46d98dc6 0x86c163882906fe 0x542163c1af0bf2 0x43434e41518362)) (q (w 0x165425481b30fea 0x1fa1bfc58b0bf2 0x10a425546e3906a 0x10e02186c48f2f) (w 0x1b32169c07305a5 0xa2c40b46c5831e 0xa241438632902f 0xdfe1bf84128513))))) (q (q (q (q (w 0x21b605081550d45 0x11ee16f847b0eed 0xbc23bbc3150ec5 0xc143ab42f1810e) (w 0x11c43674757857a 0x11b2238c18b01e6 0x1e6a236c43b066e 0x212c21e88b3018a)) (q (w 0x1dee234877a8d9f 0x10dc213823b04c1 0x12342a982f308aa 0x134c26d82630aea) (w 0x1be406a80d90996 0x17840dc8199032e 0x116c0fe840d0676 0x1624302855f034a))) (q (q (w 0x1a8c309877b020e 0x12f40f184fb0a26 0x2943e184170b2a 0xbfc222419986f6) (w 0x6a437c865f0fb6 0x162c2fc81990852 0x18142af84fb0c26 0x1a8c08381e30b12)) (q (w 0x29420b85950a26 0x186a0ccc5dd0f86 0x5fc0c081a50176 0x135c28b4181873a) (w 0x109e052868284c7 0x137432f851b0e15 0x1c9c2ba44d384ca 0x10d424744d7873a)))) (q (q (q (w 0x1d740098224891f 0x145e148826089b7 0x2094130427584ea 0x18fc20a451b8d5a) (w 0x44608885be8c37 0x16fa31fc28b06f9 0xc5c13046838f62 0x72c2df4307860e)) (q (w 0x9ae13586c68397 0xc5e196833104c1 0x1292196c63d0be9 0x1d3c3d34331861a) (w 0xbf416541f383e6 0x1e603c8608894b 0xbc2304c06d0f7d 0x4a426a42f1865e))) (q (q (w 0x7a409683c301ae 0x1b1e23486b68c7b 0x35c26ac64109a9 0xf0e0f4812d0786) (w 0xd4237cc1ab0ebd 0xc443294351862a 0xe9e1d3888e8623 0xa6e04b829b0129)) (q (w 0xc42329c6e70fe9 0x4340bc431185b6 0x1c2e0d987f50dcf 0x47a3aec47d079d) (w 0x45e08b8373023a 0x82a08ec4830f25 0x69c2f9411f9086 0x10fe21f82608be7))))))))) (q (q (q (q (q (q (q (q (w 0x101621d82c10809 0x176221dc3e70e69 0x3743e2477b8902 0x1d1e23e87468f27) (w 0x1a07bc71d01ed 0x5d23d3c76305a6 0x17e434f443b8876 0x171234fc39d0ac2)) (q (w 0x1bf432f47b18fce 0x1efe18682d28dfb 0x1f1606e815701d9 0x1d7a3edc1910d99) (w 0x9c412947f5835e 0xd406f82510716 0x80a138c7a7047e 0x1cc4355482583c6))) (q (q (w 0x156c28984fb0412 0x1a7a398c1e3068e 0x17e41ce8697112a 0x12c0fc80988d3f) (w 0x10f40e088a48133 0x210e03880830132 0x26404680410879 0x1b1636285be811b)) (q (w 0x212e11f802304a1 0x16fa447c42f0fb9 0x1b3a250c6c50942 0x17b4003823f0f26) (w 0x102433d46cf8cc2 0x1d406f8006912b 0x1b7c449862f00fa 0x1b1203ac7c5027e)))) (q (q (q (w 0x68c327413f838e 0x1f1605681f10422 0x55c200802308e1 0x224c3b8800701fe) (w 0x3240e4807b0cc2 0x10240c6874700ea 0x55c422875c8047 0x67c01a823f0716)) (q (w 0x8c2f6800701be 0x19ec0c781c90cc2 0x116c24584090b7e 0x16fc33d813f0676) (w 0x8e22084a10812 0xaa412487a50b71 0x7042fd80dd0f26 0x2941ce86cf034a))) (q (q (w 0x17442e285db05fa 0x1b1416e818f027e 0x178c3a384410942 0x1742011c5bf0046) (w 0xf54456407585ba 0x1a8c4448153029a 0x78c2cd87b9068e 0x16bc2a8850d014a)) (q (w 0x63606e87a481ff 0xb3c2a7821d0fd1 0x6340e1884900ce 0xec33285db0e66) (w 0x78c31380a70b72 0x107423a85e301fe 0x16fc08e85c5014a 0x1b1401185e10812))))) (q (q (q (q (w 0x1d42df8895027e 0x96c22b40a78d8a 0xe341c583f90f46 0x1e6c0cf823f018a) (w 0x18c42f6800701be 0x29c179840903ae 0x16fc362818f0dea 0x219c418411d88b6)) (q (w 0x4742f18475086a 0x8c05382f30bc2 0x9ec34240238b7e 0x6740ed87d1034a) (w 0x8c0b184090ea6 0xba413040a788ea 0x10d423a827b08aa 0xf1405381c5023b))) (q (q (w 0x472053c0a5078e 0x76c3e881a50672 0x29405384930f8e 0x8c0b184090b8a) (w 0x1d443780a788ea 0x171208ec1c70bc6 0x139443786050946 0x9143c480bb0da2)) (q (w 0x116c03a8409070e 0xa6419183b5023a 0x8c1af81c70e9a 0x50c0a2809c827f) (w 0x98421b8063079e 0x47422d82dd0812 0xd7c35081c70e9a 0x50e0118171027e)))) (q (q (q (w 0x17140ed80ad0135 0x13942fb86ab0d4e 0x1a9c0ed809c831b 0xbec1f2885e833f) (w 0x16dc2cc82cf059a 0x67c27984fb0c4e 0x1b8410d810100ca 0x1b7408580bb0f12)) (q (w 0x167c06a818d0bea 0xa0c11d829d0792 0x1d341da813f0286 0xb740b1840906be) (w 0x71c08e807500da 0x52c36040658046 0x69c03f86b7095a 0x21bc2e280a50d46))) (q (q (w 0x17d436e87b70216 0x17dc33a84bb0a16 0x1b40b184f309f2 0xe9a09fc0230bb6) (w 0xc9c31385570f0a 0x1a8c325850d0a22 0x1f3424f8125025e 0x171405281e30d1e)) (q (w 0x58c1bd87b710de 0x49601185db00da 0x6b40a1c641100d 0x1a3c10281a70d46) (w 0x52e0b180a503c6 0xdec0a5886f0b89 0x19d428684e50c0a 0x71c032813f024a)))))) (q (q (q (q (q (w 0x1960118075023a 0x4761fd83070ab9 0x39614b80e50b3d 0x37c0778873061d) (w 0x1d8c3d3803b04e2 0x5240aa85b9063e 0x178c326865d034a 0x8c0b8816308ea)) (q (w 0x1dca0c6c06506c2 0x6342e2419f80ca 0x4ec07e418d833e 0x8fc129838b0e52) (w 0x3543b18007006a 0x19bc0118171031a 0x67c23a831f00ca 0x171207ec36110de))) (q (q (w 0x174443780fd014a 0x4ee3bd819e81fb 0x21f413040fd81fa 0x1dac11586a101ca) (w 0x1d3403286cd06be 0x3f42e8813b0bb6 0x201c091862e81cb 0x1f4a07ec37b01aa)) (q (w 0x13e40aa86750976 0x3f4353865d09e6 0x78c16187d1034e 0x120c2f185c5014a) (w 0x10241af87730c46 0x8c036806502c6 0x14340a540fd81ca 0x49427286750c0a)))) (q (q (q (w 0x3f4072837b027e 0x171405385e30046 0x1dca053c0e510de 0x19603280a70ef6) (w 0x45c25c80ab056d 0x1840b683890de2 0x984115840500c6 0x116c03284090d36)) (q (w 0xd7c33e84650eca 0x5c43b982470db2 0x1d2a030c6cd0046 0x91c03082290f66) (w 0x1f6c24540618d9a 0x1dcc032806100c7 0x29e0b6843e80c3 0x1403087bf0469))) (q (q (w 0x5bc175400584c2 0x102421188a705aa 0x1ec42e840e58582 0x3f601180650bc2) (w 0x176208bc7e70ba1 0x4963ed80fd81fa 0x984053800501ca 0xaf403c40058812)) (q (w 0x1411f800704c2 0x8b40034079824a 0x1e41c680df01ce 0x10242118005024a) (w 0x143b28062800b 0x252002c0650ee6 0x834107875d028a 0x8fc032838b0916))))) (q (q (q (q (w 0xe2a031c0df08b6 0x178c233807981be 0x108c3b982ed00c6 0x1b2c11f82610812) (w 0x14130812507f2 0x743df800680c7 0xffc1308063061a 0x81a00ec005024a)) (q (w 0x17142dc80a5035e 0x76c2ec80230bb6 0x94c3cc829308e6 0x122c1e2838b01ce) (w 0x1943d382f30fb6 0x1dcc204842307f2 0x49400e823b00c2 0x37c3744005800a))) (q (q (w 0x22041c540638916 0x13c04d82990526 0x14031820d041e 0x1024211877300ca) (w 0x1942f0801d0476 0x89c18e88a6800b 0x1942f0401d800a 0xe433b8006809f)) (q (w 0x1f6c07e82271096 0x47a031c409000a 0x2940d78155073a 0xa8415985c50b72) (w 0x3f4113806304aa 0x140118029076a 0x492002c04f0fb6 0x176a00ec3ff003a)))) (q (q (q (w 0x1764030801d000a 0x78c3ba85e2800b 0x11ec10185e2803b 0x143444f85b9003a) (w 0x174403685f50cea 0x178401185c5035e 0xf3a00ec065000a 0x97c3ab838b1022)) (q (w 0x9c411f80df006a 0x5c418a87770f4e 0x7401180050eea 0x742438772803b) (w 0x1c3c2dc4005800a 0x7636888630176 0x189c0c884a90aa2 0x12942e280298a82))) (q (q (w 0x174417e87e700da 0x178416e82df0bb2 0x13e0118065000a 0x169c25485570039) (w 0x17140c884ab0b52 0x17642e882fd0fce 0x178416e82df0046 0x13c1f28065000a)) (q (w 0x84414d87a2803b 0x69406381f1010a 0x1d1c3048635015a 0xd7c1f285c50322) (w 0x1d3417e87e700da 0x17642e885db009e 0x178416e82df0046 0x1600e8065000a))))))) (q (q (q (q (q (q (w 0x1a2200ec6250ebd 0x13e40280238c0e 0x200414680bf09a5 0x1d642a287510d4a) (w 0x15841db839d0c72 0x16cc2be85b10ada 0x16bc2fc8429096a 0xd41214061900a)) (q (w 0x984114824d04aa 0x1724199832f0f52 0x18e379800505be 0x18c032c39300c1) (w 0x142e585e10646 0x18e26c86f30b9e 0x1d640d280bb0fdd 0x108c2e4839d009e))) (q (q (w 0x18c2df818f039a 0x173c40285af0ac2 0xc8c26c80050b96 0x13e16f86f30bc2) (w 0x1bbc3ac879509e1 0x16bc2b081e3073a 0xc8c2f18063900a 0x7342ed85dd031e)) (q (w 0x29e26c80050b7e 0x5d2011c0230c89 0x19d42fc8697113a 0xee4146860e81bf) (w 0x20643f6830110c2 0x3961c9839d0896 0x1c6407288690b51 0x37c279856b0af2)))) (q (q (q (w 0x2f41c9839d02c6 0x6bc00285e70aca 0x5d427486a481bf 0x16a42d184a90ac6) (w 0x9415a80b681cb 0x5240aa80ef0b76 0x99c1dc40b7806a 0x1a7a073c3db07c2)) (q (w 0x16042bc84a90efe 0x206421580b701ce 0x1e9c07287350896 0x2f406f85d7062a) (w 0x179c1c985650176 0xb7c002839d0046 0x178a011c1af02c6 0x1e0c2e940b789b2))) (q (q (w 0x80c2f2806700da 0x8c05b86bb03c6 0x1402780a7035e 0x8e2f0832309b2) (w 0x16e405983330a35 0x118c2db851310da 0x178c2ee81e3076e 0x1bcc16f83230b8a)) (q (w 0x136400280230902 0x148408281de8047 0x1cb43ec875907b6 0x1cbc30285630afa) (w 0x18342ce85a30b4a 0xedc190835b0f2e 0x13e2148393073a 0xa2c39685191045))))) (q (q (q (q (w 0x37e1828294814f 0xb4a072c4810be1 0x1b441240fd862a 0x215c2f080b7035e) (w 0x171208fc2df0046 0x29a08fc11f0de6 0xedc30583930642 0x1774031835b009e)) (q (w 0x21442f085c50bb6 0x47c2df818f039a 0x174405b86f3000a 0x1ad2031c315009f) (w 0x952053c16303c6 0x47e11587570f52 0x37a092c18f0e45 0xa843d483670436))) (q (q (w 0xd6c1c980af069e 0x172c2e483b7073a 0x177206fc2df000a 0x4942df80df0d76) (w 0xb4c0038035023e 0x1bcc00280630eee 0x8c02782df016e 0xac4120826080c7)) (q (w 0x1784240831301ca 0xb7c011804f00c6 0x8a4227878e8047 0x32c42e83730fde) (w 0x13e21183f3084a 0x18d40d280c70f89 0xbf4214806d0a7e 0x108c1fb83f307e2)))) (q (q (q (w 0x17842e885d90322 0x16fc01186190906 0x63c02740638b8a 0xa9c451404f80c6) (w 0xe4c255860d0b3a 0x10a41ad83b7073a 0x2de24185e080c7 0xf0403140df884a)) (q (w 0x12ac2ce86050bba 0x178421485d905fa 0x10942418023000a 0x14ea072c5c50322) (w 0x18c17f833d0cb6 0xe4c1ad88050782 0x1742031c39d0852 0x13e02785db01ca))) (q (q (w 0x1c12031c3b700c5 0x3fc141862709de 0x11541cd82f303b2 0x1f4403681a508a6) (w 0x78c0b180a50ba2 0x1882072c41f07e2 0x78c1db83090ffa 0xe8405e8576824b)) (q (w 0x161429d413b82a6 0x15a4302857d1112 0xd6c1db84e509d6 0x1c6c355413f8726) (w 0x16dc444872c828b 0x16fa0a5c3b70ae2 0x97440e416d8392 0x75426481ee82df)))))) (q (q (q (q (q (w 0x5a40f681a2831b 0x181c3cb418f8392 0x2fc3b7406380c6 0xc2c0b7419f8442) (w 0x68e1f2861e82df 0x6940e4832d0b7d 0x13619c804c8387 0x16fa03dc07b0b7d)) (q (w 0x22404d41818302 0x5ac2df4089813a 0x5ae0e985be813b 0x16fa062c0c50b7d) (w 0x5fc2df417d82fa 0x60e0c185be82ff 0x16fa0c2c1850b7d 0x1c42df407780ee))) (q (q (w 0x1f603e85be80e3 0x16fa0c5c18b0b7d 0x5a42df40c98192 0x32e06585be82d3) (w 0x34a067c0cf0b7d 0x75c2df40d382e2 0x7060e085be82e3 0x16fa0e3c6df0b7d)) (q (w 0x15242df41c98dca 0x74e34585be839b 0x16fa0ebc6690b7d 0x10f42df41df8fde) (w 0x6ee0dd85be83db 0x16fa022c0450b7d 0x211c2df42038cca 0x83632c85be840f)))) (q (q (q (w 0x16fa107c6310b7d 0x198c2df421d8fe2 0x8a645985be844f 0x16fa068c0d10b7d) (w 0x2342df422d9086 0x8ee2d085be811b 0x1eda0c7c18f0b7d 0xd4a120c2210d0e)) (q (w 0x1562121c2ad0666 0x73c0f8821502ae 0x10dc22a41cf890a 0xcb40d281cf04c2) (w 0x12142e883190486 0x202a088c0b50222 0x1c4c07741cf8852 0x25c0a480510106))) (q (q (w 0xef419183dd0136 0x110c0f982830512 0x14c15c83010eb6 0x5405482cd059e) (w 0x130435b800908d2 0x76c0f4849b0d82 0x2d40fe833b039e 0x162c31384bd09f6)) (q (w 0x16442be85890c0a 0xcb40d981ab00da 0x1b4405d81110bc2 0x174420985950952) (w 0x56c19a83cc839f 0x178c23f81f5042a 0x2d419681a5039e 0x19c02241cf8ba2))))) (q (q (q (q (w 0x32c0e38376842b 0xb3c2ed839b0436 0x17e431387970d52 0x17bc14787dc8487) (w 0x932122c42908be 0xd2c1a48279004e 0x2143768091012a 0x8a410981b50206)) (q (w 0x76c05882f3008a 0x90c17c8301048a 0x104c2c486050b16 0x178c10a81c30676) (w 0x4442f080b50376 0x1ae40e7818b0ba2 0x84432786830bb6 0xbe4180824503b6))) (q (q (w 0x10a410a81c30486 0x73c0dd818b0bc6 0x2d408885e10676 0x1624302858b0bf2) (w 0x5e2013c5d10826 0x12a42c5806f10b6 0x18dc3b340458b2a 0x8ac44340858d2a)) (q (w 0xbcc18e80630bb6 0x110432b80050bba 0xd9c19e8060812b 0xe741c9835b00c6) (w 0x229c10d822b0bb6 0x17741db83f5012a 0x13c030c657000a 0x1762027c65703fa)))) (q (q (q (w 0x37c0c8804f0f5e 0x10642e0404f8322 0x3aa027c191009e 0x1d4036819f03aa) (w 0xc7c295409582c6 0x3941f883f50b5a 0x176409f8095083e 0xe4c0a280d70046)) (q (w 0x78c1db836106b6 0x3a42c7831a812b 0x8ac34a88a70e42 0x1972058c3f507e6) (w 0xb3a05ac0d7029a 0x3fc33a86270bfa 0x1f440d2845505e6 0xfc405885d100da))) (q (q (w 0x78c0b1841f084a 0x1ee2058c0a50bb6 0x1c743c280df9116 0x1f940ea8125064e) (w 0x1f44161882d034e 0x1d4072c57300da 0x176405280b50162 0x17840f181630046)) (q (w 0x1aec2f080950d76 0x65434c8802812b 0x194c3eb83db0ffe 0x16442be858b0bf2) (w 0x162430286330c22 0x2c621484111012 0x102c239848f08dd 0x70430081ec81d7)))))))) (q (q (q (q (q (q (q (w 0x4460e4837481ff 0x23604680990381 0x2660d980bd0ac9 0x2f633a85f90875) (w 0xa441ff86a104c1 0x22d412a8251114e 0x4fc3db41258456 0xc7c2f181250bb6)) (q (w 0x6bc03485e10c46 0x3cc0c885c503fe 0x176400285dd0292 0x174403a81630046) (w 0x2fc1c9876e81e7 0xb542ed821b06b6 0x1a415f80730ece 0x240798035000e))) (q (q (w 0x1d40b180050bba 0x18405b40098ba2 0x17640c883830e6e 0x176a030c5d10046) (w 0x2ec36187bd1066 0x29c0b9806700d2 0x193406b83b70ff6 0x181400285dd02c6)) (q (w 0x81428686750a16 0x178c05280a783c6 0x171401185d90c46 0x1862e8807500c2) (w 0x2de0d7831f0bc1 0x171405b801d1051 0xbcc22685e10322 0x107c211839b05a2)))) (q (q (q (w 0x1a5442e837907fe 0x762e8822b00ea 0x94445a82730a2d 0x2de21180e904aa) (w 0x19c00e85d10456 0x94413a837081e7 0x229c07483ff04aa 0x19c00e80f3052a)) (q (w 0x762e8822b0846 0x743de80b705b1 0x108c35885d10456 0xec42b7880e803b) (w 0x78c35583b709ee 0x7641e581c4816f 0x3a621a845108a6 0x1b5a079c2fd00c5))) (q (q (w 0xbf435f81af058e 0x4bc099861a824b 0x4ce1f38446825f 0x176209fc62b0d51) (w 0xaf413041bb8626 0xce41f987148383 0x1ce03987868387 0x60a0e4c2af04c1)) (q (w 0xc7433940cf819e 0x7fe2ba83d8839f 0x54c0b9810d07b5 0x69c43a4213835a) (w 0x90e0d7832c842b 0x24a123c1e51041 0x18ea01fc03f00ee 0x41434e4077824a))))) (q (q (q (q (w 0x9264588530824b 0x12741f1851f0e59 0x2242126c71108be 0x60a129c2cf04ca) (w 0x10e40c7425b8d92 0x1be0378240831f 0x177a120c8270829 0x1cfc12ec0270046)) (q (w 0x1d5c118425f890a 0x1ea41ab423185b6 0xb6c189848502de 0x974242825f0462) (w 0x181442986a682df 0x14da118c1e90bee 0xdfc28e425d85fa 0xf942c6425f83d2))) (q (q (w 0x18a2132c2c90826 0x126444841a38346 0x3dc286850f0c4e 0x68e052806d0346) (w 0x10d413e846d0721 0x190a133c475080e 0x76c0fb87d1075a 0x15ea133c47504ce)) (q (w 0xe6c1dd80d7029a 0x69c0d680e90d82 0xe4c0cf87d10d6e 0x99c2ed835b00da) (w 0x58c01185d9014a 0x139c2e881910b8a 0x108400285dd040e 0x1b0a074c475080e)))) (q (q (q (w 0x78423583b50276 0x67c07481db03ba 0x99c2ed835b0726 0x1b42e28163014a) (w 0x81c2e885d90322 0x177427380230842 0x11d42038435000a 0x73406581de81d3)) (q (w 0x4ee35886b302e2 0x197a0cfc5ab08bd 0x15840a985790b0a 0x22241cf826d0aee) (w 0xd6c1db855f0e22 0x21ec2dc41cd8726 0x144c2b6886d0c72 0x7342db85b1040f))) (q (q (w 0x32404e85db000e 0x48c09e80bb0196 0x177410e818502fe 0x178c0f186b1000a) (w 0x120c2e284810bb2 0x1742133c0e90276 0x20ec00382270a52 0x16e406a82370036)) (q (w 0x21b437586390292 0x144c2b685570d46 0xedc2db85b10b6a 0x6e1c9835b014a) (w 0x7ec09c813d01d9 0x73405d817d02d2 0x6c22f83e7016a 0x1ac400285dd076e)))))) (q (q (q (q (q (w 0x17142f181e3014a 0xdd412584228273 0x32c10181df038e 0x99c09c85db027b) (w 0x176424186b101d2 0x4f209cc13b0902 0x94044413d8d62 0x1ac4003803501e2)) (q (w 0xc00b80e2804b 0x2ec0be809d004a 0xf9c19180b5039a 0xedc00d845f08c6) (w 0x17740f180a50d62 0x36c1034003800a 0x73400385b70b62 0x48c05d80c9013a))) (q (q (w 0xc10e818502fe 0x78c09c813d0bb6 0x3a42f180050bba 0x176424185c50d62) (w 0xe0b8813b0902 0x58c0f187d100c1 0x29400180e90bc6 0x108200dc1a5002f)) (q (w 0x962418191009e 0x6e001801b0b8a 0x6c027c0230bb1 0x9601280028037) (w 0x18600280950bb9 0x21940a4887f0b71 0x2260f180a50d46 0x15a42c082130499)))) (q (q (q (w 0x144c30286751112 0x354044850b0a1a 0x2d40f183b7016e 0x68a044c0a502c6) (w 0x17443f287b90f0a 0x19d42ab8085002e 0x2d41db850d0a22 0x8c2ec80a502c6)) (q (w 0xfd41f980050bba 0x942e280610832 0x5e07485e30006 0x115c2e8836f114d) (w 0x3d439882f305f6 0x5241eb85b90076 0x5c351886501ee 0x6c1db883d064e))) (q (q (w 0xe4c2ed81e3014a 0x171401185d90112 0x3a42f18003004a 0xfd41f880050bba) (w 0x1e1406f81d4802f 0x69c41687e50cbe 0x1f442b983270586 0x108c03a883d00da)) (q (w 0x78c1db8089002e 0x2940018163016a 0x942e280230bb2 0x3a42f180050bba) (w 0x2d40f180e4802f 0x1ada00dc0a502c6 0x35428986a30012 0x51436085210296))))) (q (q (q (q (w 0x6b4416835b0726 0x7405385db034e 0x78c1db801b0ba2 0x17640528163016a) (w 0x106c00285dd0046 0x17140308017083a 0x3a42f18003004a 0x11cc19c82608007)) (q (w 0x65438840098d26 0x6e2568708802f 0x223a00ec1e9106d 0xbfc39c402584d2) (w 0x142ee40618746 0x22616d80fc810b 0x1c60418071011d 0x1a42021c0ab0085))) (q (q (w 0x14075408f85b6 0x29e0d780bc812b 0x3fa046c0ab0119 0x32c1ba40b58156) (w 0x2f62f48594816f 0x4bc09680d70269 0xcaa06bc1290256 0x223206fc7270d52)) (q (w 0xf1c04a40e58d6e 0x8bc00f409583f2 0x44061401f819a 0x1e611f807881d3) (w 0x3ae1af80cd0465 0x195207bc6b10845 0x162009c0150026 0x3d2018c0410062)))) (q (q (q (w 0x36c0108101018a 0x16605e84148043 0xd42010c02101d9 0x23e047831705b6) (w 0x31c020815d0241 0x45408d80f4817b 0x1ac1128716818f 0x3b6145860e80d7)) (q (w 0x7b207ec8770d85 0x5b4108815b02ae 0x3fe0fa818b015a 0x1e1414780ed0185) (w 0x127c43186bd098a 0x12f4234801b0922 0x164c2ab85890ad2 0x12a4368810b00da))) (q (q (w 0x30e19684130b2a 0x104c2ca84bd0d8d 0x4341b2813081db 0x1140bc854b0602) (w 0x162c0d784a7014e 0x11603685950952 0x17642ee80a50185 0x4561cb85dc814f)) (q (w 0x149c2f040a7814e 0x29c19681a5035e 0x13413040a78b8a 0x2f61d680bc809b) (w 0x392053c0a70ba1 0x1372072c6ff0e66 0x14d4450858302ce 0x1c0c11083a10036))))))) (q (q (q (q (q (q (w 0x162c2b08513105e 0x16242ca864906b6 0x2c00d411b881e 0x86c05b41218e12) (w 0x160c1b487e28257 0x46c09088a10992 0x136c38b411b8e0e 0x223414385150cbe)) (q (w 0x1ee439586170aa6 0x189c2ca85130c92 0xbf437d85930aae 0x486207858b0bf2) (w 0x1c0400a884f0fd5 0x15a42c5856106b6 0x1a098c40f0b12 0x116209ac0350072))) (q (q (w 0xbd4195828f0cd6 0xfdc0c1413985e6 0x50406d80090452 0x7dc0f6815901de) (w 0x10d40658281017a 0x46a05ec03b02e2 0x16e405e85db06b6 0x162c2b084350a12)) (q (w 0x16442be85890ad2 0x164c2ab80a50f72 0x2f620785950a26 0x484151839d01bd) (w 0x178417e84270e4a 0x29c05287b9017a 0x17e42ec85dd0b8a 0x103c2c985570b16)))) (q (q (q (w 0xbe422180e6817b 0x215437e83e081bf 0x100412d40e78fda 0x46e1bc83730436) (w 0x37c07381218736 0x5540a881a50352 0x74a06fc649113e 0x7b209dc477086a)) (q (w 0x124020805d02b2 0x1a024c03b00b6 0x8b40248229003e 0x28406f401f8076) (w 0x16e415a801e80b7 0x2bc19a80cb00b6 0x207c003401f8bc2 0xec11680490452))) (q (q (w 0x4c444f85b9056a 0x1d6440c821b0176 0x7c2ed839d0e1a 0x4ec2f08335015e) (w 0x158431385950a26 0x16442be858b0bf2 0x2f42e285dd0822 0x7e2e88115014e)) (q (w 0x213a02dc2b30391 0x186c25281eb07d2 0x3bc23c80d50bc2 0x16e40af803b0cfe) (w 0x69408580bb0146 0x1b419686d10186 0x7c0fe845b0bba 0x162c31385950952))))) (q (q (q (q (w 0x45420985890ad2 0x17600f80270bb2 0x3fa053c1a50241 0xf6a00fc01f00ba) (w 0x110c36183b90252 0x1fe40b980690366 0x12a427d81630482 0x15f42c485690b2a)) (q (w 0x1761cb84110b22 0x174200dc4690035 0x2004361401f803e 0x4e42a940bd873a) (w 0x30e20687b9068a 0x7dc20181c50e79 0x98436d8337012a 0x10d441f86a103b2))) (q (q (w 0xd7c03b87650bc2 0x176a03bc5d9003e 0x3b436040958732 0x17cc419864901bf) (w 0x1dc2ed8163014a 0x104c2ca85d90952 0xc5c0ce40778b8a 0x3b623b83070d42)) (q (w 0x1d9407682430bc1 0x3b600f840b06be 0x105c022811d0bc1 0x7c07685db0732) (w 0x632022c5c500ee 0x974167839d0026 0x12a417e807780da 0x104c2c586270b2a)))) (q (q (q (w 0x1af40af85b881db 0x7d433383230cfe 0x6fc20985930aae 0x102c2f085d908f2) (w 0x176208ac045003e 0x114013811501da 0xe6c10d8264808b 0xd7c065837306ea)) (q (w 0x48606c8196822b 0x2ac020815d00bd 0x145426b806a8083 0x223426f82530cbe) (w 0x192431681090546 0x12f428980a5084e 0x164c2ab86270b2a 0x104c2c585f90df6))) (q (q (w 0xf1c004405f85fa 0x20fc35081f703da 0x1ae21a840b06be 0x9540ec877908b1) (w 0xa8401d829f0082 0xe6428480c30b72 0x2940b8806b0bb6 0x16442ab857d05c2)) (q (w 0x171421a84130b26 0x7c22d840d0bc2 0x17c2e2406b808a 0x3fa02fc5d900d6) (w 0x39a02fc05f008a 0x5540a880a10c92 0x15f431385950a26 0x162c2fc88190b22)))))) (q (q (q (q (q (w 0x47400f406b881e 0x1d9413040c380be 0x2bc048808701cf 0x9dc3c7811505e6) (w 0x32c1b9837504fe 0x1784022801f06be 0xda00fc05f0186 0x10400381ed02b2)) (q (w 0x8b415a803b0092 0x1ac05785b9066a 0x176c1ce8399008a 0x171406185e1003e) (w 0x7e02f802700be 0x7e40258159028d 0x174201bc3c701ba 0xd7c350401f803e))) (q (q (w 0x1260b580ce808b 0x12e0b6822901a1 0x1ab43d4831706a9 0x1a0202fc477075e) (w 0x21c046406b85fe 0x43c2224087866e 0x6ac283408d8d1a 0x58c38c80fc8123)) (q (w 0x11a43af81a7014a 0x33407a40c3814a 0x4bc23140398072 0x5c28040cd83d2) (w 0x54c00886c2802f 0x1c6434e87f503ba 0x13ec25487a10416 0x33e0b181af0a26)))) (q (q (q (w 0x3462e382fd0b99 0xf7a07ec3b7033d 0x11242eb4109829e 0x4c61df8218823b) (w 0x7a409687c909a9 0x4ee42788408273 0x4f60d581b30d81 0xd0c1a382b90341)) (q (w 0x189c2ad82cb0f72 0x9820a0c4b7097a 0x11f4210414585e2 0x540f741478322) (w 0xb3c135871c802b 0x19e42d4863309ba 0x13b425486050462 0x1820a5c42909ca))) (q (q (w 0x186192871d0aea 0x23e23f80b9011d 0x3ac00c87bb0bd5 0xc7c3b040198126) (w 0x178c32b81468173 0xe00185e0828f 0x95445383ff0f69 0x177a0a8c2dd0456)) (q (w 0x11f42e041558006 0xcf41b3415b8bc6 0x176c031835b073a 0x5ae1db821b0456) (w 0xc7403188870bb5 0xfd422082d105e6 0xe4c0b5806482e7 0x195c0b9822b0bb6))))) (q (q (q (q (w 0x17140c882dd0706 0x55400285d90bba 0x8f433840658bbe 0x4d40a8825110b2) (w 0xb74002822b00e6 0x1c34427822280e7 0x16a440c8829017e 0x159404c85670ae2)) (q (w 0x33c1ad8393073a 0x177c00285dd0bb6 0x177c03980a5035e 0x55403282c50882) (w 0x1962ef80230bb2 0x177a039c1170bb1 0x131c00a40298052 0x13d40a5813d0dba))) (q (q (w 0x142ee8147076e 0x58c17e806d0bbe 0x5630481b30356 0xf9400a80f302b5) (w 0x177401484a5059e 0x174417e806d000a 0x177c0c8815500ca 0x1ca00ac5d90b8a)) (q (w 0x8c0aa801500ca 0x3e409040158bbe 0x13fc24a81b70996 0x4e2011c10b0922) (w 0x165427d8163025e 0x16442be85890c0a 0x1742014c0150826 0x1a8a032c015065a)))) (q (q (q (w 0x13ec28986ab0286 0x104c2c486050b2a 0x12fa039c0a5002a 0x66c19280810d6e) (w 0x44218846103ce 0x58c25481750d3a 0x1b0c08688828103 0x58c34e81750022)) (q (w 0x41c3b44011802a 0x18603088048133 0x2fe2f086150b89 0x17e4048817b0d85) (w 0x5bc2e2409182c6 0x4cc0ba40cf8bc2 0x7ac4038188821b 0x4860d58080822f))) (w 0x4360d986e70219 0x4960d681250f19 0x5402c80e90a59 0x16636084c70a02))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3284996),(1,2039932),(2,2040039),(4,9408965512754617745598),(8,911216960888087107245294657582),(9,169329421623301),(10,983093),(11,945824577984091255926673489964),(12,626467483462011926451460407429),(13,84629271953493380393238544),(14,210015244730415),(15,17114497145),(16,6863017554519419576372),(17,93696326272066391466352644),(18,38387933162751751164141646),(19,123709286785145),(20,572014332649840687),(21,891803995416363143),(22,26642358281),(24,792728652911616135),(25,1040445876286398599),(27,140203236122769),(28,125906430853253),(31,8117414157132810461236),(32,114360820310152),(33,13758505095),(34,139103724937421),(35,148439304757263),(36,1031422182813761588),(37,1031430429889052724),(38,9408821374473576120465),(39,2039904),(40,113260906021007),(44,307040565503721365540981555244),(45,14631444625),(46,309521583627836574689952964644),(47,1148557008301654176),(48,1010281489889990783714854756449),(49,4686036001307275042908),(50,14227570741),(53,1585335794821341216),(55,12545173134338767101957),(56,990895282853142580),(57,38387158345440414921039916),(58,16711884884),(59,841892318614399920692645240885),(60,15973802119),(61,14295408692),(62,117107988668468),(64,130880313857766405276393525),(66,2039910),(67,1148538311436017716),(68,15101239443),(70,14020088513051010760749),(71,140202833780929),(72,15385147558008279384068),(74,15301812329),(76,1657385142991691821),(78,12013690932),(83,841868443768254523571012345908),(88,4686036011203483762792),(90,9408830365177337749556),(91,125909249589300),(92,1139527815391248529),(94,114852565004300901494915076),(95,140202027745344),(97,53175408141029460405726969369209511956),(98,11611185204),(99,130304477339784),(100,11074052148),(101,15369281588),(102,115457101791184544235692079),(103,15100510272),(104,9298167925025503092800),(105,1026915284114505781),(107,7261870197505498377578058785112111),(111,4464373303756244484128),(112,9076838540037728886919),(113,1035929080371937414),(114,4237628928568929682220004850327736573636386848),(115,1148544913740873932),(117,127008962683013),(118,563016480385048629),(121,4686036001307275042901),(123,136905708208180),(125,220455974060076),(126,38387896264764402701041726),(127,17114341428),(132,13577299091389214482449),(134,14020912673427523215380),(136,8449491592452016078900),(138,69823915254547073863426100),(139,6287858968851887605418867718209580),(140,1878069770868924493),(141,841870561786871402707760619572),(142,9372081013107238641757),(143,1031448024223228040),(144,130880313857781800922210357),(146,11807303385682694021165),(148,13209264929842041069615),(149,125909248548916),(150,170427658133519),(151,544996584786927663),(152,38388006958733595318370348),(154,1196169),(157,886398317425758371104587989036),(159,572025880273846364),(160,84931687844334021424447508),(162,1126023615995297996),(170,1015928),(179,1860040527677202491),(180,12550823988),(182,12953559092),(184,16980090932),(190,846777896962129972),(192,455615737116792044564228309044),(193,846774597487591476),(194,846777896022474804),(197,12953526324),(198,1387163666516189188),(199,139101174456372),(201,136352328261685),(203,170428396429350),(204,4686017987458588483649),(218,571991791386394668),(220,4575067281746565644332),(221,139103053717600),(222,12953559214),(224,117112150016204),(225,1148548762098589886),(226,16980091054),(227,1022420481855488052),(229,139101174472756),(231,7859236316688711581841),(235,140754468642868),(239,1112492474402897972),(246,140199410892852),(248,12953575596),(249,115457101669579656977285164),(251,17114325164),(255,123324010899785765668790362),(262,139102516609076),(263,139100570148916),(266,1387144423317872660),(267,633893309312739968250129735781),(271,12544168821175965876229),(275,959370087072161844),(276,10000318516),(280,1860056473280094255),(285,990910679573217332),(290,115457101809194544430415934),(291,1720444882952658991),(292,96718530149646271223537696),(294,63477898215837859505081233349349326892),(295,563016478237302820),(297,841883854916015371039973572628),(300,224306412503116),(303,14905541237437591183413),(305,3320792278522472734724),(311,13134550210374026240036),(324,1720444885033164879),(338,12986944728737727643665),(349,126045274639577095753859122),(371,219908701585491),(375,13577375661930608123952),(392,123709353992340),(395,140202833862860),(400,13245334270802523889729),(408,986405429000274068),(430,216060880781411),(437,881497936615941464543983828997),(438,13134568226422339477509),(447,572025880273395757),(449,136905708183736),(450,4686035995257544867872),(455,114861087508177387602452557),(468,37480722248671019093557292),(471,1148557008301678808),(481,128462463042712374295805999),(503,1878068121400131634),(537,15053110685878018850874),(560,210015244501051),(564,1261074419674251269),(586,3219460),(587,990909028627644563),(589,213858904293420),(591,3350532),(596,3547445),(598,1073815556),(599,3252489),(600,3318031),(601,3547409),(606,3547417),(609,3318049),(614,3252519),(615,3285287),(622,222105241501740),(623,224854020571180),(624,222657145061452),(625,222657145110611),(632,4686036001307274756144),(637,3547447),(638,218259098599507),(642,15089995133836673368108),(644,7464798320405253631381003559247889),(649,3547457),(656,3318087),(657,3318111),(658,224307217989731),(662,544992733543440404),(665,4464580475937246937105),(668,7674638264415596716168),(670,2924885),(682,3984965147614998175761),(683,3514721),(687,1720444883154198590),(688,3416421),(692,3383655),(698,224306882363473),(702,3481969),(703,1720444884026663003),(706,13577299091390624178253),(707,1148557008503054549),(715,1531305792627163204),(716,1531277205727518788),(717,12987079838376621940768),(734,139100905013300),(736,17181450424),(759,1720444885033271358),(761,1387155418836852789),(764,3416445),(767,1720444884832018494),(769,1130524467246309524),(770,3383679),(773,4686036001307274821697),(776,4686036011203483729982),(777,1396185711593791535),(781,544992733677658150),(782,1148557008301686972),(787,3416405),(793,1720444885033402462),(798,1052357243690982083009507115055),(799,108202919607636519910367311),(800,1720545490481061935),(803,544971293066657824),(804,66524815941664),(807,12953534641),(808,66524010545172),(809,4686036011203349512252),(815,3320765255823988736044),(822,1720444883556876350),(824,14832804046),(839,1396185707835703334),(842,125909249728676),(846,169328817643556),(849,1441221704109391904),(851,170428463489062),(852,1711437685778645084),(853,1396185707835727910),(855,1711437685778513980),(856,16711622708),(859,3252228),(860,1711436586065633340),(862,193520556818449),(864,217707194990636),(865,31888924573700),(872,169330495365156),(873,4686036011203080994878),(874,9335043388884110278804),(881,1842126184926937096),(891,10330555025432120655880),(892,1387177408666705940),(896,563016480653590596),(899,886471457437845056170932953120),(900,544992731664121864),(901,114859316629765052390809620),(902,1603350193733673028),(908,1396172513696170031),(911,1783495277937418316),(915,1711436585126076507),(917,544988887534764064),(921,1531279404817883141),(925,4686036001307274756156),(928,13577290084191100739601),(929,107761266991175),(930,9335178527112722612397),(932,129757876101284),(935,1720444882952806479),(938,4686036011203349512284),(941,6287861451685392711917971521904693),(943,169328817643540),(944,1139531663681945745),(946,140203236540623),(949,127008962683044),(950,129757741752484),(958,129757741859029),(960,572025880273805374),(965,1013430876934627488),(968,7674768869354546274440),(974,9335065929974743187652),(975,1139548160517439581),(976,11806479210458210877493),(978,828758549844861064),(980,15101280465),(981,869299194305118384),(982,567044848352715553701045698645),(987,11363649242107861958661),(988,1585320400853245984),(992,27447959573),(993,4686017987458252677180),(997,1022438075987951764),(998,56078180343812),(999,117108995047524),(1002,140204444393656),(1006,432397797070323788),(1007,544988885588361264),(1008,11806353092076257009681),(1009,1315079681447600149),(1012,572010485365964804),(1017,544988885588344880),(1018,1387177409069359124),(1019,261237918532993045),(1020,1387177408666705956),(1024,1711436585125765173),(1027,459399050916364327),(1030,1720444883556614203),(1033,1657381843852976176),(1034,544992733879058449),(1035,1720444885033148487),(1037,1720444884832075841),(1045,14020912673430744506413),(1049,11363649248705133297709),(1050,27448221717),(1051,1720444884831682607),(1052,13577375654783513796655),(1055,139103590695085),(1062,9298190461722317791396),(1070,135805055565988),(1077,17114554581),(1078,175930383802385),(1080,1657381842846064677),(1084,1148557008704381141),(1090,4612235524108890841148),(1092,1720444883154100286),(1099,210015244632123),(1100,66526963572783),(1101,35738356121604),(1103,175926223011857),(1109,572025880273715260),(1111,125908847075475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716816,get4 s2716816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd7416784e302cd 0x1a426584d1067e 0x1f3406c84690026 0x79c04083250c36) (w 0x165425484bd08c2 0x1624302858b0c4e 0x3a602c8015082e 0xfbc19482b905cd)) (q (w 0x1344267835d0a46 0xa3c30d80d90996 0x162c23081e7112e 0x5420b85890c0a) (w 0x3a402c843102ca 0xf6c15383a880b3 0x1904014842f064e 0x165427d8231019a))) (q (q (w 0x16442be85890c0a 0x1641df8015082e 0x204c13487dc819b 0x13ec320802907b6) (w 0x15f42c486050b2a 0xefc00a84170b22 0x740f4842f08c6 0x1641df80cd003b)) (q (w 0x5420b85890c0a 0x14b43db80228053 0x165425484fb0ca2 0x1660b18015082e) (w 0x33600a87cd0c35 0x1a406681e70d85 0x15202cc02900b2 0x176202ac3d107a6)))) (q (q (q (w 0xaa408440e9819e 0x140c0db81748213 0x20dc2af84e107ce 0x18142ca84a91112) (w 0xdaa099c0f90b12 0xf9c1f5845d0682 0x165425484bd0f6e 0x1624302858b0ac2)) (q (w 0x1c2209cc015082e 0x1c7c1a084af005e 0x5d42828574805f 0xbc22e83e7085e) (w 0x4cc09383df0272 0x162430285950952 0xefc084858501f2 0x5420b85910afa))) (q (q (w 0x4ce3e08258805f 0x162430288890abe 0x16442be83bf0b0a 0x4ca09cc015082e) (w 0x49c1ef82a30afe 0x18142c2802f0272 0x105c2c8857d0b12 0xefc00e83bf002a)) (q (w 0x1624302802900b2 0x7a00ec015082e 0xa600a85e3017e 0x105c2ca84bd0035) (w 0x74014401b802a 0xa640386aa803b 0x165425484fb042a 0x332017c015082e))))) (q (q (q (q (w 0xbe017806903c6 0x1654254821501bd 0x1d8202cc015082e 0x142418f85b9006e) (w 0x178c00f8435019b 0x155c052805900ce 0x105c2c8857d0b26 0x21e42ec4059802a)) (q (w 0x177402c85e3003e 0x22bc0034059802a 0x3342ec40df81d6 0xbc02c85e0819b) (w 0x20dc3ef8024805f 0x91c0f283df1026 0x53400a8839077e 0x16644c8014804b))) (q (q (w 0xaac12b84330575 0x1adc24f80010a5e 0x9a40b187b706c6 0x150c15c83028003) (w 0x435b82cd059e 0x1d242ed87b706ca 0xf7c05d839b04d2 0x4bc328881507b6)) (q (w 0x1654254816303c2 0x16442be858b0c4e 0x1640a680f9082e 0x21e40664001802a) (w 0x19c2f1801f086a 0x942ee85e10002 0x155c2be801d005e 0x16242c985910c0a)))) (q (q (q (w 0x7ca000c015082e 0xb3416782fb067e 0x63400984690b32 0x189c2ca84a9097a) (w 0x104c2c486050b16 0x20200ec06d002a 0x18142ca8073034e 0x9600a84130b12)) (q (w 0x1b5413083f501c1 0x2b419882d701be 0x5dc0d28067063e 0x8ac41f80bb0d3a) (w 0x17741af80450ed6 0x171420985950952 0x5404a801502c6 0x8c037801c805f))) (q (q (w 0xbc2e880650da2 0x12a427d85e10002 0x104c2c586270b2a 0x252011c025002a) (w 0xb6c0448135023e 0xec05085b8804b 0x2ec32080f10412 0x1b44014819301aa)) (q (w 0x7f420681e30d56 0x942e880150be6 0x144c27d84a90c0a 0x5420985950b12) (w 0x401180e90bb2 0xd7c02280e68047 0x7c43583990bb6 0x178401180150bc6)))))) (q (q (q (q (q (w 0x70a000c0010bba 0x1d7a011c765078a 0x9600a86510216 0x34c1e4804504c1) (w 0x4d400380ef00f2 0x6424b815701ba 0x2b40e886d50662 0xc7c08181250b8a)) (q (w 0xa605d87ce8033 0x6b4419802f8d3a 0x174400c85e3017e 0x12a4012806700da) (w 0x420985950a26 0x178400a81630bba 0x4404c80168003 0x181425483b7112e))) (q (q (w 0x15a40b1863d0afa 0x16442ca84fb0b12 0x52008c0150826 0x4200bc16301ae) (w 0x178a008c015072e 0x660008011017e 0x5400f80110bc5 0x1fda008c0010032)) (q (w 0x58c38c81ad034e 0x4140ee87f68033 0x6432382050d3a 0x12a425e85130186) (w 0x13ec0b18719014a 0x6600a84130b2a 0x16c022c1590a71 0xec43580ab0172)))) (q (q (q (w 0x19600f85e280b3 0x4600880190001 0x93423183e30c7d 0x18f41db81e31036) (w 0x144c2c88163024a 0x15a42ca84a909f6 0x3a420885890c0a 0xe5c0008011002a)) (q (w 0xc42000c001002a 0x1ea41a683170116 0x18741d7847700be 0x17640dd82db0bc6) (w 0x44000801500ca 0x1be436140018bc2 0x1edc3e740118952 0x162c2fc870b0022))) (q (q (w 0x8c42ca84a902c6 0x420985890852 0x17e00a86510176 0x443db801d0ba1) (w 0x10a40b1823100be 0x162c2fc870b0b12 0x420985950952 0xdfc361401d802a)) (q (w 0x8c42ca86050242 0x5420985890852 0x76000801d00d2 0x1c9c097849f03fd) (w 0x1f3c1ce83990f6e 0x12a40b180ed0ba2 0x15f42c585f90b2a 0x2ec00084130b22))))) (q (q (q (q (w 0x9408b80150ca2 0x13ec0b186f90ebe 0x420985950952 0xa202fc015003a) (w 0x6ac3fc842d0d72 0x162c2fc85950952 0x6cc415802e8053 0xaa40a78056805f)) (q (w 0x24c2dc803d0146 0x48c09681bd039e 0x12a4014802f0d86 0x2b42c585f90966) (w 0x7d401182610ce2 0x165427d85c502c6 0x178c43585dd0826 0x1b403485d1002a))) (q (q (w 0x74000805f00ce 0x1e84234889a803b 0x16540828513097a 0x5412784130fe6) (w 0x740528001035e 0xec02d8790803b 0x7c2eb402382be 0xbe09a80ee8053)) (q (w 0x137400a839700c1 0x16440b183c309be 0x1814090837f09f6 0x5420985950b12) (w 0x1b0c0978108807b 0x15f425e84690036 0x165425480250b22 0x6e00a83970826)))) (q (q (q (w 0x28c2dc80230099 0x178c0fa886b0036 0x165425486f9015a 0x5401e85c50826) (w 0x176c1cd877c8037 0x4a41ac835b07b6 0x541cb8017025e 0x21c424f8574802f)) (q (w 0x1db2011c015072e 0x2f440085db0736 0x17405d80230fee 0x5c04882ff05ee) (w 0x162c2fc859509f6 0x16442be85890ad2 0x6c03480150826 0x175c08e8076802f))) (q (q (w 0x110401e8017003e 0x162c31385950952 0x7400080150826 0x43200bc01d0032) (w 0x162c2fc85950952 0x4611880108033 0x642c485950852 0x178a00dc0150826)) (q (w 0x7601485d9011e 0x171400e82c500c9 0x10a42348010803b 0x165425e80190b12) (w 0x7400080150826 0x1aa2008c015002e 0xb94319804700aa 0x1a9c27e82e704ae))))))) (q (q (q (q (q (q (w 0x133406c83ef0152 0x3c29284b10986 0x137436080fb0016 0x8c400d87b709be) (w 0x6421481630ca2 0x162c2fc84b309f6 0x12a437c85890c0a 0x3e00a84130b2a)) (q (w 0x26c0418051005d 0x14c0ed8149012e 0x2a435383dd0646 0x110c14182890e9e) (w 0x130c26680d90262 0x1b0416782cd0eb6 0x4c00780bb09ba 0x1d7c32882310036))) (q (q (w 0x189c27d80190852 0x15f42c486050b16 0x165425486f90b22 0x27c00a801d0826) (w 0x3e00880170002 0x1e2c30181c10289 0x2bc18a82db0622 0x5c2ec85d10023)) (q (w 0x3c009c06700da 0xe0440b8238801f 0x15a412f8521030e 0x5420885890c0a) (w 0x541cb83b70f02 0x400b8015003a 0x12a43fa400f801e 0x3c00a84130b2a)))) (q (q (q (w 0x1712000c0130002 0x12242e0400f804e 0xc0417c82448027 0x66440681b8802b) (w 0x5e00081e30f86 0x103419d848d03ad 0x40200cc00103fa 0x116c00c401b82ae)) (q (w 0x7616d879c8033 0xed41be874307b1 0x16e40fb803b0012 0x15a400c85e30e82) (w 0x105c2c8857d0b12 0x62c0e34009872e 0x176400485c50396 0xfe41ff8359003a))) (q (q (w 0x1a541cd83ad0756 0x8ac3b6885d0f9e 0x42f080cb06c2 0x6600080f68013) (w 0xe0a004c0090bbd 0x1ac4065822b10ba 0xdca004c0090002 0xc741d9401d838e)) (q (w 0x110403d80490f96 0x1a5400084010012 0x4065822b0eda 0x43cf811a8013) (w 0x1abc05386a88047 0xcec00940258002 0x31c00e4013803e 0x406580f50226))))) (q (q (q (q (w 0x9e00485d0803b 0x1c7c26683b701b1 0x6e42308897032e 0x408382fd05f6) (w 0x94c41a8574805f 0xbc3958347064e 0x1a8c2cd82050c26 0x13ec28980a503c6)) (q (w 0x162c3138595097a 0x164c2ab85890c0a 0x9c00f85e30826 0x62c009402f8012) (w 0x55c3d540138002 0x5f40b481f10202 0x20fc000818b0196 0x62c00981cb038e))) (q (q (w 0x4e00080090196 0x170a01ec001031d 0x4e01780090026 0x6d43c081150b95) (w 0x1734455813f074a 0x7c19d85cf01a2 0x1702023c0010012 0x12624480010316)) (q (w 0xbc00980470676 0x82023c009003e 0x1a010c0010196 0x4040ab80210072) (w 0xff404e81690e8a 0x16f42e2818b02fa 0x8600080cb05e6 0x71c033812b059d)))) (q (q (q (w 0x17140e5818b030a 0x189c00080cb0042 0x4c02384130b16 0x7400d4013805e) (w 0x5f401a816901ea 0x62c065816d0096 0x71c3d6401b8002 0x177a010c001030a)) (q (w 0x69401040138026 0x442010c429070a 0x32c01a824b0452 0x4dc0f6402f8002) (w 0xbc07a801d01e2 0x101c00c80010196 0xc17e8020803b 0x742f14021814a))) (q (q (w 0x1ac40138021003b 0x4e00080130196 0x4e009801b0b89 0x61200dc0010305) (w 0x403d40218002 0xd6000807c805f 0x30201cc0010139 0x40b440478002)) (q (w 0x13600081708097 0x5b2028c0010371 0x40ef40538002 0x15e00081ec80ab) (w 0x6d202ec001041d 0x4113405f8002 0x1a6000818080c3 0x832036c0010475)))))) (q (q (q (q (q (w 0x4114406f8002 0xfe000803e80e7 0x2da03bc0010169 0x4358407b8002) (w 0x20600080ca80fb 0x322041c0010315 0x403840898002 0x22e00080c480e3)) (q (w 0x1f8a047c00101fd 0x404340918002 0x154426885c8003 0x54012405587e6) (w 0x162431385f90c0a 0x242e884130b16 0x176200ac1e30026 0x78c3c040138026))) (q (q (w 0x125441a821e804b 0x1f7419485470a9a 0xf94217837d0516 0x189c22f866d07c6) (w 0x162430285690b16 0xaa043c3b7082e 0xe6c17785dd047e 0x10e400d802300e6)) (q (w 0x57408081c50096 0x204077814902b2 0x16442be858b0c4e 0x144c43685b90076) (w 0x2400784130b2a 0x86c2cb801a8047 0xd7c06e807b038a 0xf9c1f685ff0bba)))) (q (q (q (w 0x8c06a868f02c2 0x178427d86270c0a 0x542ca858b0b12 0x9c00781e30826) (w 0x5604080130012 0x20403e80550031 0x6e00a85de8033 0x110400d82df0031)) (q (w 0x4e009801502aa 0x175200ac0850bbd 0x1942ef40198052 0x2600980090037) (w 0x4c004807d0039 0x4e03281548013 0x192400b80250331 0x144c30280a50492))) (q (q (w 0xe6420885950b12 0x242ef85db03c6 0xa9200bc5c50bb2 0xb4371401d864e) (w 0x1ccc08c87e88047 0x96209858b0c4e 0x14c05681f10421 0xa60448020804f)) (q (w 0xd4014402b800e 0x1cc0154029800e 0xa603080288057 0x17ba016c45b0091) (w 0x2214012808d00be 0x162c2fc842905fa 0x9620985890c0a 0x7438f802304b1))))) (q (q (q (q (w 0x28c35e859b0f72 0x164c2ab8595097a 0xb400b401d8826 0x8e00b808300de) (w 0x9c00e80310b71 0x17401e802b0c9e 0x9402980ad0bc2 0x20c2ed80230ba2)) (q (w 0x177c00480170bb2 0xbcc1fa806c802f 0x1f403180750706 0x5400180f30ba2) (w 0x176400485db081a 0xbc0084017802e 0x10c11a80328023 0xc64038803f000e))) (q (q (w 0x174404385dd009a 0x16e415a80b30022 0x17842ef8399102a 0x176c00b833b0006) (w 0x1c2200ec00903c6 0x11c00580910402 0xe3c13784c507c2 0x15842fc857d0936)) (q (w 0x16440d481b10cbe 0xb8c1df83bd0b16 0x18443aa84110ca6 0x78c2ef83990da6) (w 0x242ed801d073a 0x6a4142813a8017 0x13c439d80fd02a6 0xe4c1ad860b0642)))) (q (q (q (w 0x2c00285dd076e 0x176c00e8429073a 0x33c005c00903c6 0x1e4014401d802e) (w 0xed41db85dd0106 0xe6432980b1034a 0x2c2e28017001e 0x2400e85db073a)) (q (w 0x742438216801f 0x177c0c880150bb6 0x5c00585c5001e 0x242ed400b8012) (w 0x16e40178058801f 0x15f42c985570a12 0x10d41ca84110b22 0x161c00585d90bc6))) (q (q (w 0x2c00485e10bc6 0x177c0058013001e 0x1bdc00682628027 0xe74380806b0e4e) (w 0x12f42c585f9058a 0x15a405287070b2a 0x164c2ab835b0b12 0x392006c3950822)) (q (w 0x189c2ca851305fa 0x16242b4858b0bf2 0x5e05283950822 0x4c00b800d0031) (w 0x1c32006c00b001e 0xc5401782d90436 0x10442c5856105b6 0x3c009801b072a)))))))) (q (q (q (w 0x36005800d0bb2 0x177a009c1e10fc1 0x2c2f1400d801a 0xdc0208056802f) (w 0x14200cc03b00b6 0x227c1ce810f03ba 0x4c1cc87410a66 0x7c43580190b72)) (q (w 0x144c2c8857d014a 0x242ed84130b2a 0x1762004c00d0bba 0x5c00f80090022) (w 0x36c3d240098bbe 0x22c0448101000e 0x402003c04b0072 0x3c407a80db0226))) (q (q (w 0x12c003802101c6 0x1603e800500d2 0x2403e87d5002d 0x16c0228076800f) (w 0xec002800105e6 0x1c2e840018156 0xe0018008800b 0x12b4399853d06d9)) (q (w 0x4033814100fe 0x2400b80a50b72 0x3c1ce83930aaa 0x2c002800305fa) (w 0x13c004840d002a 0x5a000c5c50012 0x1011e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h107 h116 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u81 := (R (R Z3998 u43 43) u107 107)
  have u84 := (R (R (R Z4024 u20 20) u43 43) u107 107)
  have u33 := (R (R Z4083 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u53 := (R (R Z4127 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
  have u56 := (R (R (R Z4129 u43 43) u107 107) u120 120)
  have good : Claims4 f s2716816 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z1620,(R u121 Z2943 121),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),Z1957,Z3302,(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2346,Z3602,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1338 u122 122),(R Z2619 u59 59),Z3832,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z117 65),Z1732,(R (R Z3100 u116 116) u122 122),(R u65 Z117 65)⟩,⟨(R u12 Z794 12),Z2011,Z3328,(R u12 Z794 12)⟩,⟨Z1128,(R u78 Z2375 78),Z3645,Z1128⟩,⟨(R u85 Z1493 85),(R u56 Z2766 56),Z3875,(R u85 Z1493 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1810,Z3158,(R u78 Z287 78)⟩,⟨(R (R Z904 u17 17) u20 20),(R u121 Z2109 121),Z3469,(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1168 85),Z2444,Z3715,(R u85 Z1168 85)⟩,⟨(R u78 Z1532 78),Z2823,Z4042,(R u78 Z1532 78)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3234 u59 59) u64 64),(R u65 Z440 65)⟩,⟨Z981,(R (R Z2272 u76 76) u107 107),Z3539,Z981⟩,⟨Z1235,Z2541,Z3776,Z1235⟩,⟨(R u27 Z1558 27),(R (R u56 Z2885 56) u64 64),(R (R Z4131 u43 43) u107 107),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1631 u28 28) u64 64),(R u121 Z3027 121),Z35⟩,⟨(R u78 Z698 78),(R u37 Z1961 37),(R Z3311 u120 120),(R u78 Z698 78)⟩,⟨(R u21 Z1080 21),(R u78 Z2359 78),Z3613,(R u21 Z1080 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2642 u116 116),Z3858,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1750 100),(R u57 Z3106 57),(R u65 Z130 65)⟩,⟨(R (R Z801 u14 14) u15 15),(R u56 Z2031 56),Z3339,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1133 21),(R (R Z2404 u15 15) u43 43),Z3665,(R u21 Z1133 21)⟩,⟨Z1504,(R Z2778 u53 53),Z3879,Z1504⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1853 100),(R (R Z3181 u58 58) u64 64),(R u79 Z331 79)⟩,⟨(R u84 Z923 84),(R (R Z2138 u44 44) u58 58),Z3495,(R u84 Z923 84)⟩,⟨Z1182,Z2467,Z3755,Z1182⟩,⟨(R u78 Z1538 78),Z2851,Z4071,(R u78 Z1538 78)⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1908 37),Z3258,(R u12 Z473 12)⟩,⟨(R u84 Z1029 84),(R u101 Z2304 101),Z3566,(R u84 Z1029 84)⟩,⟨(R u121 Z1268 121),(R Z2563 u58 58),Z3784,(R u121 Z1268 121)⟩,⟨(R u27 Z1571 27),(R u57 Z2926 57),Z4167,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1653,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u1 Z43 1)⟩,⟨(R u78 Z721 78),(R u101 Z1985 101),Z3317,(R u78 Z721 78)⟩,⟨(R u85 Z1103 85),Z2366,Z3618,(R u85 Z1103 85)⟩,⟨(R u84 Z1438 84),Z2646,Z3862,(R u84 Z1438 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1755,(R u57 Z3118 57),(R u84 Z173 84)⟩,⟨(R u79 Z811 79),(R u100 Z2048 100),Z3388,(R u79 Z811 79)⟩,⟨(R u21 Z1143 21),Z2416,Z3701,(R u21 Z1143 21)⟩,⟨Z1515,(R (R Z2802 u117 117) u120 120),Z3883,Z1515⟩⟩,⟨⟨(R Z349 u69 69),(R (R u100 Z1868 100) u116 116),(R Z3205 u122 122),(R Z349 u69 69)⟩,⟨Z929,(R Z2164 u122 122),Z3505,Z929⟩,⟨Z1196,Z2484,Z3759,Z1196⟩,⟨(R u78 Z1542 78),(R u56 Z2862 56),(R (R Z4114 u43 43) u107 107),(R u78 Z1542 78)⟩⟩,⟨⟨(R u78 Z491 78),(R u101 Z1932 101),Z3262,(R u78 Z491 78)⟩,⟨(R (R u84 Z1039 84) u116 116),Z2325,Z3572,(R (R u84 Z1039 84) u116 116)⟩,⟨Z1288,(R (R Z2588 u116 116) u122 122),Z3792,Z1288⟩,⟨(R u79 Z1587 79),(R u121 Z2935 121),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1658,Z3084,(R u65 Z68 65)⟩,⟨(R u79 Z774 79),(R u101 Z1998 101),Z3322,(R u79 Z774 79)⟩,⟨(R u85 Z1108 85),(R u78 Z2371 78),Z3635,(R u85 Z1108 85)⟩,⟨(R u21 Z1456 21),(R u56 Z2658 56),Z3868,(R u21 Z1456 21)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u43 43),(R u121 Z3138 121),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u78 Z819 78),(R u57 Z2070 57),Z3434,(R u78 Z819 78)⟩,⟨(R u85 Z1157 85),(R u79 Z2428 79),Z3708,(R u85 Z1157 85)⟩,⟨(R Z1525 u14 14),(R u56 Z2812 56),(R (R Z3908 u43 43) u107 107),(R Z1525 u14 14)⟩⟩,⟨⟨Z400,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3210 u122 122),Z400⟩,⟨(R (R (R Z959 u3 3) u17 17) u20 20),(R Z2169 u122 122),Z3521,(R (R (R Z959 u3 3) u17 17) u20 20)⟩,⟨(R u84 Z1214 84),Z2488,Z3763,(R u84 Z1214 84)⟩,⟨(R u78 Z1546 78),(R (R u56 Z2880 56) u64 64),(R (R Z4124 u43 43) u107 107),(R u78 Z1546 78)⟩⟩,⟨⟨(R u78 Z503 78),(R u101 Z1938 101),Z3294,(R u78 Z503 78)⟩,⟨(R u21 Z1050 21),Z2335,Z3578,(R u21 Z1050 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2593 u116 116) u122 122),Z3827,(R (R Z1314 u28 28) u58 58)⟩,⟨(R u79 Z1599 79),(R u121 Z2939 121),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1628 u28 28) u64 64),(R u121 Z2944 121),(R u65 Z19 65)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1958,Z3303,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1076,(R Z2353 u14 14),Z3603,Z1076⟩,⟨(R Z1339 u122 122),Z2636,Z3833,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1734 u33 33) u36 36),(R (R Z3102 u116 116) u122 122),(R u65 Z118 65)⟩,⟨(R u12 Z795 12),(R u56 Z2019 56),Z3331,(R u12 Z795 12)⟩,⟨Z1129,Z2382,Z3649,Z1129⟩,⟨Z1496,(R u56 Z2767 56),Z3876,Z1496⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1817 u97 97) u107 107),Z3178,(R u78 Z288 78)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2112 u97 97) u107 107),Z3473,(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1170 85),(R (R Z2458 u44 44) u64 64),Z3745,(R u85 Z1170 85)⟩,⟨Z1533,Z2824,Z4068,Z1533⟩⟩,⟨⟨(R u65 Z449 65),Z1905,(R (R Z3236 u59 59) u64 64),(R u65 Z449 65)⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z2278 37),Z3540,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2548,Z3778,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u27 Z1560 27),(R u57 Z2923 57),(R (R Z4132 u43 43) u107 107),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1632 u28 28) u64 64),(R u121 Z3036 121),(R u1 Z38 1)⟩,⟨(R u78 Z709 78),(R u37 Z1969 37),(R Z3314 u120 120),(R u78 Z709 78)⟩,⟨(R u21 Z1081 21),Z2361,Z3614,(R u21 Z1081 21)⟩,⟨(R u84 Z1431 84),(R Z2643 u116 116),Z3859,(R u84 Z1431 84)⟩⟩,⟨⟨(R Z139 u75 75),(R u100 Z1752 100),(R u57 Z3111 57),(R Z139 u75 75)⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z2033 u36 36),Z3341,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1140 21),(R (R Z2408 u15 15) u43 43),Z3668,(R u21 Z1140 21)⟩,⟨Z1507,Z2796,Z3880,Z1507⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1859 100),(R (R Z3184 u58 58) u64 64),(R u79 Z334 79)⟩,⟨(R u84 Z924 84),(R (R Z2140 u44 44) u58 58),Z3500,(R u84 Z924 84)⟩,⟨Z1190,Z2469,Z3756,Z1190⟩,⟨Z1539,Z2852,Z4072,Z1539⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z1910 37),Z3259,(R u12 Z474 12)⟩,⟨(R u84 Z1036 84),(R u101 Z2310 101),Z3568,(R u84 Z1036 84)⟩,⟨(R u121 Z1271 121),(R Z2565 u58 58),Z3786,(R u121 Z1271 121)⟩,⟨(R Z1577 u15 15),(R u57 Z2927 57),(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1655,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z44 1)⟩,⟨(R u78 Z723 78),(R u101 Z1986 101),Z3318,(R u78 Z723 78)⟩,⟨(R u85 Z1104 85),Z2367,Z3619,(R u85 Z1104 85)⟩,⟨(R (R Z1443 u76 76) u91 91),(R u56 Z2648 56),Z3863,(R (R Z1443 u76 76) u91 91)⟩⟩,⟨⟨(R u100 Z174 100),Z1758,(R Z3129 u53 53),(R u100 Z174 100)⟩,⟨(R u79 Z812 79),(R u100 Z2050 100),Z3399,(R u79 Z812 79)⟩,⟨(R u21 Z1144 21),(R u79 Z2417 79),Z3703,(R u21 Z1144 21)⟩,⟨Z1518,(R (R Z2803 u117 117) u120 120),Z3884,Z1518⟩⟩,⟨⟨Z353,(R (R u100 Z1869 100) u116 116),(R Z3206 u122 122),Z353⟩,⟨(R Z934 u81 81),(R Z2166 u122 122),Z3506,(R Z934 u81 81)⟩,⟨(R u56 Z1197 56),Z2485,Z3760,(R u56 Z1197 56)⟩,⟨(R u78 Z1543 78),(R u56 Z2863 56),Z4117,(R u78 Z1543 78)⟩⟩,⟨⟨(R u78 Z492 78),(R u101 Z1933 101),Z3263,(R u78 Z492 78)⟩,⟨(R (R u84 Z1040 84) u116 116),Z2329,Z3574,(R (R u84 Z1040 84) u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2589 u116 116) u122 122),Z3816,(R (R Z1310 u28 28) u58 58)⟩,⟨Z1588,(R u121 Z2936 121),Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1712,Z3085,(R u65 Z69 65)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1999 101),Z3323,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u85 Z1109 85),Z2372,Z3639,(R u85 Z1109 85)⟩,⟨Z1470,Z2753,Z3872,Z1470⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u100 Z1797 100),(R u121 Z3143 121),(R u100 (R u84 Z186 84) 100)⟩,⟨Z883,(R (R (R Z2086 u9 9) u33 33) u43 43),Z3437,Z883⟩,⟨(R u85 Z1159 85),Z2435,Z3710,(R u85 Z1159 85)⟩,⟨Z1527,(R u56 Z2813 56),Z3917,Z1527⟩⟩,⟨⟨Z401,(R u101 Z1889 101),Z3211,Z401⟩,⟨(R u84 Z968 84),(R u100 Z2260 100),Z3522,(R u84 Z968 84)⟩,⟨(R u84 Z1219 84),(R u57 Z2490 57),Z3764,(R u84 Z1219 84)⟩,⟨Z1553,(R (R u56 Z2881 56) u64 64),(R (R Z4125 u43 43) u107 107),Z1553⟩⟩,⟨⟨(R u78 Z504 78),(R u101 Z1939 101),Z3296,(R u78 Z504 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2340,Z3579,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1317,Z2594,Z3828,Z1317⟩,⟨(R Z1601 u91 91),(R u121 Z2940 121),(R Z1601 u91 91),(R Z1601 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1629 u28 28) u64 64),(R (R u121 Z2945 121) u122 122),(R u65 Z21 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1959 37),Z3306,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1077 21),Z2356,Z3604,(R u21 Z1077 21)⟩,⟨(R Z1340 u122 122),Z2639,Z3835,(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1735 u33 33) u36 36),(R (R Z3104 u116 116) u122 122),(R u65 Z126 65)⟩,⟨(R u12 Z796 12),Z2020,Z3333,(R u12 Z796 12)⟩,⟨(R u21 Z1130 21),Z2385,Z3661,(R u21 Z1130 21)⟩,⟨Z1500,(R u56 Z2768 56),Z3877,Z1500⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1846 100),(R (R Z3179 u58 58) u64 64),(R Z296 u69 69)⟩,⟨(R u84 Z920 84),Z2117,Z3488,(R u84 Z920 84)⟩,⟨(R u85 Z1171 85),(R (R Z2460 u44 44) u64 64),Z3750,(R u85 Z1171 85)⟩,⟨(R u78 Z1536 78),Z2849,(R (R Z4069 u43 43) u107 107),(R u78 Z1536 78)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1906 37),Z3239,(R u65 Z450 65)⟩,⟨(R u84 Z1017 84),(R u37 Z2281 37),Z3563,(R u84 Z1017 84)⟩,⟨(R u57 Z1242 57),Z2560,Z3780,(R u57 Z1242 57)⟩,⟨Z1562,(R u57 Z2924 57),Z4141,Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1639,Z3052,(R u1 Z39 1)⟩,⟨(R u78 Z718 78),(R u37 Z1970 37),(R Z3315 u120 120),(R u78 Z718 78)⟩,⟨(R u21 Z1083 21),(R u78 Z2362 78),Z3615,(R u21 Z1083 21)⟩,⟨Z1433,(R Z2644 u116 116),Z3860,Z1433⟩⟩,⟨⟨(R u12 Z152 12),(R u100 Z1753 100),(R u57 Z3112 57),(R u12 Z152 12)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z2042 100),Z3351,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1141 21),Z2411,Z3670,(R u21 Z1141 21)⟩,⟨Z1511,Z2797,Z3881,Z1511⟩⟩,⟨⟨(R u79 Z335 79),(R (R u100 Z1865 100) u116 116),Z3198,(R u79 Z335 79)⟩,⟨(R u84 Z925 84),(R (R Z2141 u44 44) u58 58),Z3501,(R u84 Z925 84)⟩,⟨(R u56 Z1191 56),Z2482,Z3757,(R u56 Z1191 56)⟩,⟨(R u78 Z1540 78),(R (R Z2855 u117 117) u120 120),Z4077,(R u78 Z1540 78)⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1911 37),Z3260,(R u12 Z475 12)⟩,⟨(R (R u84 Z1037 84) u116 116),(R u101 Z2317 101),Z3569,(R (R u84 Z1037 84) u116 116)⟩,⟨(R u121 Z1280 121),(R Z2567 u58 58),Z3787,(R u121 Z1280 121)⟩,⟨(R u79 Z1582 79),(R u57 Z2928 57),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1656,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u1 Z45 1)⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1987 101),Z3319,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u85 Z1106 85),(R u78 Z2368 78),Z3620,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),Z2649,Z3864,(R u21 Z1449 21)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R Z1763 u97 97),(R u121 Z3132 121),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u79 Z813 79),(R u100 Z2055 100),Z3432,(R u79 Z813 79)⟩,⟨Z1154,(R u79 Z2418 79),Z3704,Z1154⟩,⟨(R Z1521 u14 14),Z2806,Z3885,(R Z1521 u14 14)⟩⟩,⟨⟨Z376,(R (R u100 Z1870 100) u116 116),(R Z3207 u122 122),Z376⟩,⟨Z936,(R Z2167 u122 122),Z3517,Z936⟩,⟨(R u56 Z1202 56),Z2486,Z3761,(R u56 Z1202 56)⟩,⟨Z1544,(R u56 Z2869 56),Z4121,Z1544⟩⟩,⟨⟨Z495,(R u101 Z1934 101),Z3291,Z495⟩,⟨(R (R u84 Z1041 84) u116 116),Z2330,Z3575,(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2591 u116 116) u122 122),Z3823,(R (R Z1311 u28 28) u58 58)⟩,⟨(R u79 Z1589 79),(R u121 Z2937 121),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1729,Z3097,(R u65 Z70 65)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z2000 101),Z3325,(R u79 (R Z776 u75 75) 79)⟩,⟨(R u85 Z1111 85),(R u78 Z2373 78),Z3641,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R u56 Z2764 56),Z3873,(R u85 Z1475 85)⟩⟩,⟨⟨Z247,(R u100 Z1798 100),(R u121 Z3144 121),Z247⟩,⟨Z901,(R u121 Z2096 121),Z3439,Z901⟩,⟨(R u85 Z1166 85),Z2437,Z3712,(R u85 Z1166 85)⟩,⟨(R u78 Z1529 78),(R u56 Z2814 56),Z4035,(R u78 Z1529 78)⟩⟩,⟨⟨Z404,(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),Z404⟩,⟨(R u84 Z969 84),(R u100 Z2263 100),Z3524,(R u84 Z969 84)⟩,⟨(R u84 Z1220 84),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3767,(R u84 Z1220 84)⟩,⟨(R u27 Z1554 27),(R (R u56 Z2883 56) u64 64),(R (R Z4126 u43 43) u107 107),(R u27 Z1554 27)⟩⟩,⟨⟨Z505,(R u101 Z1940 101),Z3297,Z505⟩,⟨(R u85 Z1060 85),Z2341,Z3596,(R u85 Z1060 85)⟩,⟨(R Z1336 u122 122),(R Z2615 u59 59),Z3829,(R Z1336 u122 122)⟩,⟨Z1606,(R u121 Z2941 121),Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1630 u64 64),(R u121 Z3026 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1960 37),Z3309,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1078 21),Z2358,Z3610,(R u21 Z1078 21)⟩,⟨(R u27 (R u11 Z1358 11) 27),(R Z2641 u116 116),Z3854,(R u27 (R u11 Z1358 11) 27)⟩⟩,⟨⟨(R u65 Z127 65),(R u100 Z1749 100),Z3105,(R u65 Z127 65)⟩,⟨Z797,(R u56 Z2025 56),Z3337,Z797⟩,⟨(R u21 Z1131 21),Z2390,Z3663,(R u21 Z1131 21)⟩,⟨Z1501,Z2770,Z3878,Z1501⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),(R u100 Z1848 100),(R (R Z3180 u58 58) u64 64),(R (R (R Z326 u3 3) u5 5) u15 15)⟩,⟨(R u84 Z922 84),Z2135,Z3491,(R u84 Z922 84)⟩,⟨Z1180,(R (R Z2461 u44 44) u64 64),Z3752,Z1180⟩,⟨Z1537,Z2850,Z4070,Z1537⟩⟩,⟨⟨Z459,(R u37 Z1907 37),Z3245,Z459⟩,⟨(R u84 Z1023 84),(R u37 Z2287 37),Z3564,(R u84 Z1023 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2562 u58 58),Z3783,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u27 Z1566 27),(R u57 Z2925 57),Z4153,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1651,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z41 1)⟩,⟨(R u78 Z720 78),(R u37 Z1972 37),(R Z3316 u120 120),(R u78 Z720 78)⟩,⟨(R u21 Z1085 21),(R u78 Z2365 78),Z3616,(R u21 Z1085 21)⟩,⟨(R u84 Z1435 84),(R Z2645 u116 116),Z3861,(R u84 Z1435 84)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u100 Z1754 100),(R u57 Z3117 57),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z2044 100),Z3353,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1142 21),(R u79 Z2412 79),Z3691,(R u21 Z1142 21)⟩,⟨Z1513,Z2799,Z3882,Z1513⟩⟩,⟨⟨(R u79 Z344 79),(R (R u100 Z1867 100) u116 116),Z3199,(R u79 Z344 79)⟩,⟨Z927,(R (R Z2143 u44 44) u58 58),Z3503,Z927⟩,⟨(R u56 Z1192 56),Z2483,Z3758,(R u56 Z1192 56)⟩,⟨Z1541,(R (R Z2856 u117 117) u120 120),Z4078,Z1541⟩⟩,⟨⟨Z479,(R u37 Z1913 37),Z3261,Z479⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z2320 101),Z3570,(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2586,Z3789,(R (R Z1282 u81 81) u91 91)⟩,⟨Z1583,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1657,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u65 Z63 65)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1996 101),Z3321,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u85 Z1107 85),Z2369,Z3632,(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),(R u56 Z2652 56),Z3866,(R u21 Z1452 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1765,(R u121 Z3137 121),(R u100 Z180 100)⟩,⟨(R u78 Z818 78),(R Z2061 u120 120),Z3433,(R u78 Z818 78)⟩,⟨(R u85 Z1156 85),(R u79 Z2424 79),Z3707,(R u85 Z1156 85)⟩,⟨(R Z1524 u14 14),(R u56 Z2811 56),Z3886,(R Z1524 u14 14)⟩⟩,⟨⟨Z377,(R u37 Z1879 37),(R Z3209 u122 122),Z377⟩,⟨(R u27 Z954 27),(R Z2168 u122 122),Z3519,(R u27 Z954 27)⟩,⟨(R u84 Z1213 84),Z2487,Z3762,(R u84 Z1213 84)⟩,⟨(R u78 Z1545 78),(R u56 Z2878 56),Z4123,(R u78 Z1545 78)⟩⟩,⟨⟨(R u78 Z502 78),(R u101 Z1937 101),Z3293,(R u78 Z502 78)⟩,⟨(R u21 Z1044 21),Z2332,Z3577,(R u21 Z1044 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2592 u122 122),Z3826,(R (R Z1312 u28 28) u58 58)⟩,⟨(R u79 Z1595 79),(R u121 Z2938 121),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨Z87,Z1730,(R (R Z3099 u116 116) u122 122),Z87⟩,⟨Z777,Z2009,Z3327,Z777⟩,⟨(R u85 Z1112 85),(R u78 Z2374 78),Z3644,(R u85 Z1112 85)⟩,⟨(R u85 Z1490 85),(R u56 Z2765 56),Z3874,(R u85 Z1490 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u100 Z1801 100),(R u121 Z3150 121),(R u78 Z284 78)⟩,⟨Z903,(R u121 Z2100 121),Z3445,Z903⟩,⟨(R u85 Z1167 85),Z2439,Z3713,(R u85 Z1167 85)⟩,⟨Z1530,(R u56 Z2815 56),(R (R Z4040 u43 43) u107 107),Z1530⟩⟩,⟨⟨Z405,(R u101 Z1895 101),(R (R Z3233 u59 59) u64 64),Z405⟩,⟨(R u84 Z972 84),(R u100 Z2266 100),Z3525,(R u84 Z972 84)⟩,⟨(R u84 Z1225 84),(R u121 Z2516 121),Z3774,(R u84 Z1225 84)⟩,⟨Z1557,(R (R u56 Z2884 56) u64 64),(R (R Z4130 u43 43) u107 107),Z1557⟩⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u101 Z1941 101),Z3300,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2343,Z3598,(R u85 Z1066 85)⟩,⟨(R Z1337 u122 122),(R Z2616 u59 59),Z3830,(R Z1337 u122 122)⟩,⟨Z1608,(R u121 Z2942 121),Z1608,Z1608⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
