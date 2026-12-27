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
private def s2720617 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1376419) (lf 548869) (lf 548869)) (lf 864788446912544912) (lf 990910679573217428) (lf 2072701)) (node (node (lf 114908697043081) (lf 136352327729216) (lf 114908697043081) (lf 114908697043081)) (lf 12685107381) (lf 69825498701915) (lf 3293449)) (node (node (lf 53330676293649) (lf 138555109113976) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021381) (lf 13208364209916567371846) (lf 3547567)) (node (lf 1532077) (lf 14027432077) (lf 1144045712696983758) (lf 3228009))) (node (node (node (lf 2483134469) (lf 15436374118) (lf 2483134469) (lf 2483134469)) (lf 103915996995733) (lf 16711950553) (lf 69827243663455)) (node (node (lf 46732801122309) (lf 1597552) (lf 46732801122309) (lf 46732801122309)) (lf 69823350956091) (lf 17114587355) (lf 3326245)) (node (lf 1351843) (lf 15503843527) (lf 1621357445551800420) (lf 3440973)) (node (lf 15906250925) (lf 7449731087) (lf 1007667) (lf 3506545))) (node (node (node (lf 13355835527) (lf 14228455508) (lf 13355835527) (lf 13355835527)) (lf 136902151184553) (lf 14698569883) (lf 141304359002337)) (node (node (lf 14698111123) (lf 125359358771296) (lf 14698111123) (lf 14698111123)) (lf 35738356260913) (lf 141302345474257) (lf 3309873)) (node (lf 125906229436549) (lf 114362498449544) (lf 68727060930605) (lf 3178845)) (node (lf 7449600047) (lf 62128917192721) (lf 17114800375) (lf 3375485))) (node (node (node (lf 13758472325) (lf 126455917625396) (lf 13758472325) (lf 13758472325)) (lf 9224227824150620029082) (lf 15101305051) (lf 3195139)) (node (node (lf 990895282853200012) (lf 15772467302) (lf 990895282853200012) (lf 990895282853200012)) (lf 9445602264933595545760) (lf 59930430971941) (lf 3522875)) (node (lf 101716705222821) (lf 1794255) (lf 69826572574823) (lf 3162467)) (node (lf 62125695688721) (lf 14295916691) (lf 1153058410315055288) (lf 11275468816)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (lf 483379) (lf 14967054547) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953559221) (lf 1576329145188302926) (lf 3522833)) (node (lf 1843361) (lf 15369609413) (lf 131407143526599) (lf 3342661)) (node (lf 1925295) (lf 15906611405) (lf 62129856946281) (lf 3260781))) (node (node (node (lf 9463472261) (lf 917539) (lf 9463472261) (lf 9463472261)) (lf 846777897163571348) (lf 16711885013) (lf 1720444884832075838)) (node (node (lf 12147925125) (lf 16913031292) (lf 12147925125) (lf 12147925125)) (lf 8523341883) (lf 17114587343) (lf 3309863)) (node (lf 1351717) (lf 15503777927) (lf 909419) (lf 3293521)) (node (lf 12684992653) (lf 16040714439) (lf 1666398938913718322) (lf 3506547))) (node (node (node (lf 145136608681988) (lf 1376363) (lf 145136608681988) (lf 145136608681988)) (lf 136352328261800) (lf 68725987057755) (lf 141304358772929)) (node (node (lf 10805797013) (lf 15033303136) (lf 10805797013) (lf 10805797013)) (lf 1441187619047702560) (lf 9445746397716005191840) (lf 3424565)) (node (lf 6912598055) (lf 647245) (lf 110016824881924623630630956) (lf 3211615)) (node (lf 11879702671) (lf 15101206735) (lf 2089207) (lf 3473789))) (node (node (node (lf 113809185431687) (lf 136351522422836) (lf 113809185431687) (lf 113809185431687)) (lf 68723570860085) (lf 123709890928845) (lf 3293443)) (node (node (lf 14966546575) (lf 139653412798566) (lf 14966546575) (lf 14966546575)) (lf 1597507) (lf 13134550210374361710628) (lf 3277117)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 69826572574767) (lf 3375461)) (node (lf 62126769446929) (lf 1744981) (lf 8523849851) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 837768498751226002) (lf 135254830153938) (lf 141304224653533)) (node (node (lf 12013707411) (lf 15302418532) (lf 12013707411) (lf 12013707411)) (lf 16980123837) (lf 15101321423) (lf 3490073)) (node (lf 12953329809) (lf 15369543813) (lf 1071983720075411622) (lf 3293511)) (node (lf 3288703013) (lf 1695823) (lf 62129454063665) (lf 3211631))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 4228276263) (lf 6241869907) (lf 141304358887615)) (node (node (lf 954862087049461892) (lf 125358553464916) (lf 954862087049461892) (lf 954862087049461892)) (lf 140200686117051) (lf 53332689952801) (lf 3244331)) (node (lf 10773348923200854310916) (lf 14027382981) (lf 1958123) (lf 3293523)) (node (lf 1433647) (lf 8781650092566125265038) (lf 2023603) (lf 3424633))) (node (node (node (lf 92918464454789) (lf 16912810108) (lf 92918464454789) (lf 92918464454789)) (lf 8254890043) (lf 68725987057741) (lf 141303956119745)) (node (node (lf 14832328853) (lf 126459138850916) (lf 14832328853) (lf 14832328853)) (lf 106115691421873) (lf 1859683) (lf 3359031)) (node (lf 127004935774343) (lf 876623) (lf 139104127590605) (lf 3342687)) (node (lf 16040452263) (lf 14027432081) (lf 25233924200) (lf 3383707))) (node (node (node (lf 13892706439) (lf 13087801408) (lf 13892706439) (lf 13892706439)) (lf 68723570810925) (lf 15101305037) (lf 3449251)) (node (node (lf 122058542678170) (lf 16644923512) (lf 122058542678170) (lf 122058542678170)) (lf 811075) (lf 129757741858980) (lf 3277119)) (node (lf 385069) (lf 7315529805) (lf 69826438094895) (lf 3506533)) (node (lf 106114751783081) (lf 1531274456545771588) (lf 8523833403) (lf 126453501706256)))) (node (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (lf 1387141674136125460) (lf 15101272277) (lf 1153060609606779068)) (node (node (lf 1220629) (lf 1925187) (lf 1220629) (lf 1220629)) (lf 16980091053) (lf 15101321423) (lf 3293473)) (node (lf 303139) (lf 8412670172895966150788) (lf 62129454243941) (lf 3244363)) (node (lf 7315234853) (lf 6375989319) (lf 13577312605488242360368) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 12080971828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 170428463464486) (lf 14832853203) (lf 9445881521099197104318)) (node (node (lf 18925436955) (lf 14227996756) (lf 18925436955) (lf 18925436955)) (lf 17114325179) (lf 1585320401457250336) (lf 3457327)) (node (lf 99517145063557) (lf 14564253833) (lf 68727060930661) (lf 3424597)) (node (lf 4228243495) (lf 62127843434513) (lf 1859795) (lf 3539321))) (node (node (node (lf 9731940485) (lf 13087703092) (lf 9731940485) (lf 9731940485)) (lf 12819325107) (lf 12839492372788973043788) (lf 1157564758855778496)) (node (node (lf 14832607373) (lf 136354743648356) (lf 14832607373) (lf 14832607373)) (lf 141300197728433) (lf 8634112179769926238370) (lf 3506487)) (node (lf 97318121824421) (lf 1679555) (lf 1135037413930598572) (lf 3473761)) (node (lf 8781505959783715618958) (lf 6107603027) (lf 141303956299961) (lf 3506559))) (node (node (node (lf 82209907356971112272592904) (lf 126456722931776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11658900736126696718380) (lf 16980353237) (lf 3383707)) (node (node (lf 1318945) (lf 17047576702) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 1892455) (lf 3440961)) (node (lf 876603) (lf 100344827939109294114897932) (lf 140203773452495) (lf 3424615)) (node (lf 97318390276241) (lf 1531274456545656852) (lf 16980598971) (lf 136349106503696))))) (node (node (node (node (node (lf 141841429446660) (lf 12080021539) (lf 141841429446660) (lf 141841429446660)) (lf 1466419) (lf 972894631594852500) (lf 68727731888189)) (node (node (lf 6493974569610265067656) (lf 138551351017536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100906021045) (lf 69825498701903) (lf 3326217)) (node (node (lf 1297089473536073744) (lf 139654620758136) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 11953868503918561476612) (lf 13208364209916567371814) (lf 3178821)) (node (lf 1925293) (lf 14832738501) (lf 1144045712696983726) (lf 3309929))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 99517816152213) (lf 2040025) (lf 69827243663423)) (node (node (lf 12147925139) (lf 16643981379) (lf 12147925139) (lf 12147925139)) (lf 4362592303) (lf 17114587343) (lf 3211559)) (node (lf 1368227) (lf 13893165191) (lf 1621361843598311524) (lf 3178833)) (node (lf 12684992677) (lf 14027448519) (lf 811091) (lf 3539313))) (node (node (node (lf 891803995215036551) (lf 15033761888) (lf 891803995215036551) (lf 891803995215036551)) (lf 105565532881064) (lf 9224371956933029675162) (lf 141304359002305)) (node (node (lf 14698373275) (lf 126458870415456) (lf 14698373275) (lf 14698373275)) (lf 35738356260897) (lf 141302345441441) (lf 3326257)) (node (lf 6641602578041397330052) (lf 118760544960648) (lf 62129722466349) (lf 3244381)) (node (lf 91277957943850287122137102) (lf 12396644407632502292496) (lf 16712130791) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 1548349) (lf 139103053766869) (lf 3227907)) (node (node (lf 990895282450497676) (lf 15435956326) (lf 990895282450497676) (lf 990895282450497676)) (lf 9445602264933595480224) (lf 59930162274341) (lf 3178813)) (node (lf 101716168319113) (lf 1925327) (lf 62129856897103) (lf 3195235)) (node (lf 35737416605713) (lf 1794259) (lf 136905708208312) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 548899) (lf 1597573) (lf 1597573)) (lf 12550840499) (lf 14967005383) (lf 1711436586065559612)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139101174472885) (lf 15101321435) (lf 3375385)) (node (lf 12953329809) (lf 13758931077) (lf 131407143297191) (lf 3162439)) (node (lf 1925307) (lf 14832738445) (lf 62129856946257) (lf 3309933))) (node (node (node (lf 10000343173) (lf 1335408) (lf 10000343173) (lf 10000343173)) (lf 828761849185206420) (lf 16711950553) (lf 1720444884831944766)) (node (node (lf 14295408773) (lf 17046683715) (lf 14295408773) (lf 14295408773)) (lf 8523341871) (lf 1843297) (lf 3326247)) (node (lf 55528894341157) (lf 15503843527) (lf 876643) (lf 3162451)) (node (lf 15906349229) (lf 13893165199) (lf 2056439) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 1925288) (lf 92918464454791) (lf 92918464454791)) (lf 1531963) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 10805797005) (lf 136354475212896) (lf 10805797005) (lf 10805797005)) (lf 11806208975238779502624) (lf 9445746397716005126304) (lf 3473717)) (node (lf 1324114368627269666) (lf 745549) (lf 110016382146554406048989228) (lf 3244383)) (node (lf 16040468655) (lf 14027448465) (lf 2023655) (lf 3506557))) (node (node (node (lf 11745239183) (lf 138550545711156) (lf 11745239183) (lf 11745239183)) (lf 35738221977645) (lf 139103322218709) (lf 3326211)) (node (node (lf 14966841487) (lf 917611) (lf 14966841487) (lf 14966841487)) (lf 565315) (lf 13134568224772871192612) (lf 3309885)) (node (lf 828755251310133384) (lf 1679437) (lf 62129856700463) (lf 3391845)) (node (lf 11215908654132681342992) (lf 51132995625029) (lf 8389615707) (lf 116557896908816)))) (node (node (node (node (lf 1335443) (lf 14227767331) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 135254427451590) (lf 141304224522429)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 12685058221) (lf 17114603743) (lf 3522841)) (node (lf 15100813457) (lf 125908377247941) (lf 1108012517094375590) (lf 3342663)) (node (lf 4094042157) (lf 5436465223) (lf 13577312605488510992464) (lf 3285391))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 516147) (lf 6376087635) (lf 9445881521099734106334)) (node (node (lf 270357) (lf 126458065109076) (lf 270357) (lf 270357)) (lf 12953575599) (lf 53332555735073) (lf 3260715)) (node (lf 99517413531813) (lf 14564253893) (lf 1925347) (lf 3342675)) (node (lf 3288719399) (lf 1712209) (lf 2056419) (lf 3449251))) (node (node (node (lf 9731907717) (lf 17047027838) (lf 9731907717) (lf 9731907717)) (lf 8254906427) (lf 68725718556749) (lf 1157564759124410592)) (node (node (lf 14832328845) (lf 15301697636) (lf 14832328845) (lf 14832328845)) (lf 106115691389105) (lf 6913040483) (lf 3408183)) (node (lf 127005338427527) (lf 745539) (lf 139104127590573) (lf 3375457)) (node (lf 12819226767) (lf 123709085556881) (lf 3080313) (lf 3408255))) (node (node (node (lf 927837190414786694) (lf 116561118134336) (lf 927837190414786694) (lf 927837190414786694)) (lf 11658630518499585720364) (lf 16980386013) (lf 3482023)) (node (node (lf 999903581619568782) (lf 16912449643) (lf 999903581619568782) (lf 999903581619568782)) (lf 1614019) (lf 125909249589412) (lf 3350935)) (node (lf 876589) (lf 6241755205) (lf 110620845065368920025317422) (lf 3539301)) (node (lf 97318524493969) (lf 1531274456545771540) (lf 114248139091603012690067514) (lf 9664552976)))) (node (node (node (node (lf 2483101701) (lf 15301640227) (lf 2483101701) (lf 2483101701)) (lf 1387137825643986964) (lf 1777877) (lf 1139548160517701820)) (node (node (lf 3556941829) (lf 1597547) (lf 3556941829) (lf 3556941829)) (lf 9298023808194401697964) (lf 17114603743) (lf 3178789)) (node (lf 319523) (lf 1630279) (lf 66527500755045) (lf 3260747)) (node (lf 7315365933) (lf 7449731143) (lf 13577312604388730732592) (lf 3441009))) (node (node (node (lf 11208302727) (lf 12886278208) (lf 11208302727) (lf 11208302727)) (lf 106115288703145) (lf 16846135515) (lf 9445881518900173848766)) (node (node (lf 1269907) (lf 136353669906516) (lf 1269907) (lf 1269907)) (lf 17114325167) (lf 1585320401323032608) (lf 3178801)) (node (lf 125906229469349) (lf 14564237449) (lf 62129722662989) (lf 3473749)) (node (lf 3154436111) (lf 62128917192781) (lf 1859763) (lf 3187075))) (node (node (node (lf 11611021453) (lf 116560312827956) (lf 11611021453) (lf 11611021453)) (lf 12819325083) (lf 12839492374438441812044) (lf 1157563659344150720)) (node (node (lf 846764701211852940) (lf 138553766936676) (lf 846764701211852940) (lf 846764701211852940)) (lf 141300197695665) (lf 1876069) (lf 3522871)) (node (lf 101716168335525) (lf 1794253) (lf 1067481769849749676) (lf 3490145)) (node (lf 1450033) (lf 1522266157712302146) (lf 141303956054201) (lf 3539327))) (node (node (node (lf 82209907429028706310520840) (lf 12885778496) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106115557187765) (lf 16980353229) (lf 3178761)) (node (node (lf 4362346513) (lf 16643981424) (lf 4362346513) (lf 4362346513)) (lf 1613893) (lf 61029942616103) (lf 3473729)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 140203773452463) (lf 3457383)) (node (lf 106114751766673) (lf 117112149942421) (lf 17114816731) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 434227) (lf 990909030104334484) (lf 68726792364093)) (node (node (lf 7674566190327676371080) (lf 139650862661696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980091067) (lf 1576312652513886286) (lf 3293455)) (node (node (lf 1319057) (lf 139654889193596) (lf 1319057) (lf 1319057)) (lf 11953940561512599404548) (lf 13208337187768711561254) (lf 3227973)) (node (lf 1433763) (lf 15906480325) (lf 1076488969238724782) (lf 3178861))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 101716973625493) (lf 15101272277) (lf 69826438225983)) (node (node (lf 14295408787) (lf 16644595832) (lf 14295408787) (lf 14295408787)) (lf 8523358271) (lf 1827023) (lf 3227943)) (node (lf 1466531) (lf 1892551) (lf 1925227) (lf 3211601)) (node (lf 11611185293) (lf 14966989007) (lf 811059) (lf 3359091))) (node (node (node (lf 1122313) (lf 15302197348) (lf 1122313) (lf 1122313)) (lf 136352328261812) (lf 1810525) (lf 141304358969569)) (node (node (lf 12550627475) (lf 15033262176) (lf 12550627475) (lf 12550627475)) (lf 35738221944865) (lf 9445746397716005191888) (lf 3375413)) (node (lf 8412526040113556504708) (lf 118761216065672) (lf 68726792429645) (lf 3277149)) (node (lf 11879702695) (lf 12396716465226540220432) (lf 2040055) (lf 3416479))) (node (node (node (lf 148439304617999) (lf 15772057652) (lf 148439304617999) (lf 148439304617999)) (lf 35738222026805) (lf 14832853205) (lf 3252619)) (node (node (lf 990895282853150860) (lf 136354877866086) (lf 990895282853150860) (lf 990895282853150860)) (lf 9445602264933327044768) (lf 13134568226422340206660) (lf 3195197)) (node (lf 6789194545579406164104) (lf 1794243) (lf 62129856897071) (lf 3228003)) (node (lf 62126769446957) (lf 1728659) (lf 140754200232120) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 1597475) (lf 1204359) (lf 1204359)) (lf 12148170899) (lf 1108007568621060294) (lf 1711436585126035516)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953559213) (lf 140202833862875) (lf 3408153)) (node (lf 15100813457) (lf 15369674949) (lf 1108016365720846534) (lf 3211591)) (node (lf 1053944579064430754) (lf 15906480269) (lf 62129856946225) (lf 3342701))) (node (node (node (lf 11074084997) (lf 16643981347) (lf 11074084997) (lf 11074084997)) (lf 846776247694688404) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 14295670933) (lf 17047249022) (lf 14295670933) (lf 14295670933)) (lf 11732696719620923932718) (lf 53332690051153) (lf 3162411)) (node (lf 55528894275589) (lf 13893165191) (lf 1007723) (lf 3227987)) (node (lf 15906218125) (lf 16040845519) (lf 2023651) (lf 3375481))) (node (node (node (lf 9731907719) (lf 1376368) (lf 9731907719) (lf 9731907719)) (lf 4228358203) (lf 53332555767885) (lf 141304224751809)) (node (node (lf 14832378011) (lf 138553498501216) (lf 14832378011) (lf 14832378011)) (lf 1441187619047604256) (lf 9445746397715736690848) (lf 3506485)) (node (lf 96218610196615) (lf 647235) (lf 110016824881924623630434348) (lf 3293535)) (node (lf 12819226791) (lf 123709085573265) (lf 2039929) (lf 3539325))) (node (node (node (lf 13892722831) (lf 139650057355316) (lf 13892722831) (lf 13892722831)) (lf 68723839311925) (lf 15101305045) (lf 3350935)) (node (node (lf 104464343318670) (lf 1925232) (lf 104464343318670) (lf 104464343318670)) (lf 581699) (lf 13134568226422339960868) (lf 3326269)) (node (lf 828759099802173576) (lf 5436448837) (lf 69826438291535) (lf 3424613)) (node (lf 11216124835161333678124) (lf 46734814781461) (lf 8389615675) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 14228414548) (lf 1597587) (lf 1597587)) (lf 33538661720085) (lf 135254830153926) (lf 1153060609606910172)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 139100905971885) (lf 1843423) (lf 3244315)) (node (lf 15101075617) (lf 125907840311429) (lf 1108016365720617126) (lf 3162443)) (node (lf 7315267629) (lf 6376005711) (lf 13577312605488510992432) (lf 3342703))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 417831) (lf 8255168603) (lf 9445881521099734106302)) (node (node (lf 270345) (lf 14227955796) (lf 270345) (lf 270345)) (lf 140200686117039) (lf 1585320401457348688) (lf 3309867)) (node (lf 95119098552453) (lf 13356277897) (lf 2056427) (lf 3375445)) (node (lf 4228259887) (lf 62128917192783) (lf 2056403) (lf 3473785))) (node (node (node (lf 11342520453) (lf 105565196386356) (lf 11342520453) (lf 11342520453)) (lf 94905178124558541550665754) (lf 12839492374438441861204) (lf 1157564759124410560)) (node (node (lf 12684796045) (lf 15772450916) (lf 12684796045) (lf 12684796045)) (lf 141300197744817) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 783718705347707014) (lf 12175328519692063703106) (lf 130307497500845) (lf 3408225)) (node (lf 16040583343) (lf 15101206673) (lf 25233924200) (lf 3441023))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 11658900736126696767532) (lf 139103053717709) (lf 3514795)) (node (node (lf 122058542678158) (lf 16913358972) (lf 122058542678158) (lf 122058542678158)) (lf 1630403) (lf 1062975421309026468) (lf 3375425)) (node (lf 483375) (lf 7315497029) (lf 110621361578709332567638062) (lf 3359079)) (node (lf 106114751783057) (lf 1531270608053633044) (lf 17114833147) (lf 15771762704)))) (node (node (node (node (lf 4630585349) (lf 15302156388) (lf 4630585349) (lf 4630585349)) (lf 1387141674136010772) (lf 16711885013) (lf 1153060608667254972)) (node (node (lf 5704425477) (lf 1925315) (lf 5704425477) (lf 5704425477)) (lf 1564735) (lf 17114587355) (lf 3227941)) (node (lf 417827) (lf 179225630400578) (lf 66528037642343) (lf 3293515)) (node (lf 11879686309) (lf 7449862223) (lf 1007715) (lf 3457393))) (node (node (node (lf 13355786375) (lf 1376323) (lf 13355786375) (lf 13355786375)) (lf 136902151184565) (lf 14832853147) (lf 9408965512754617893054)) (node (node (lf 1532059) (lf 138552693194836) (lf 1532059) (lf 1532059)) (lf 1144019871287689390) (lf 141302345490641) (lf 3211569)) (node (lf 125905424130181) (lf 118761216065732) (lf 62129722662957) (lf 3490133)) (node (lf 7449468967) (lf 53331750395921) (lf 1728691) (lf 3219847))) (node (node (node (lf 13758505101) (lf 123157382692916) (lf 13758505101) (lf 13758505101)) (lf 16845889723) (lf 123709890978005) (lf 3162371)) (node (node (lf 990879889287708812) (lf 139653278580836) (lf 990879889287708812) (lf 990879889287708812)) (lf 7121298999747529801888) (lf 59930162520101) (lf 3359035)) (node (lf 101716705222823) (lf 1925325) (lf 1135037413930401964) (lf 3514795)) (node (lf 35737416622097) (lf 1745107) (lf 140754200477912) (lf 9663963152))) (node (node (node (lf 82209907429036952849055752) (lf 15772155968) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953559227) (lf 9298167940976811344076) (lf 3211529)) (node (node (lf 6509830161) (lf 16912449648) (lf 6509830161) (lf 6509830161)) (lf 55531042086981) (lf 61029808365607) (lf 3506497)) (node (lf 1433773) (lf 14832771277) (lf 131407143362735) (lf 3506535)) (node (lf 106114751733905) (lf 121510330671253) (lf 17114816699) (lf 139647641436176))))) (node (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (lf 3959857203) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106115557138605) (lf 1576329145255452762) (lf 3326223)) (node (lf 1581217) (lf 14295867589) (lf 13208364209916567142438) (lf 3293509)) (node (lf 1532079) (lf 13758931085) (lf 1144045712696787118) (lf 3195245))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 846777897163571364) (lf 136904298930389) (lf 1720444884832075870)) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (lf 69823350956079) (lf 2089183) (lf 3260711)) (node (lf 1859747) (lf 1630343) (lf 893035) (lf 3244369)) (node (lf 15906218149) (lf 16040730831) (lf 679987) (lf 3391859))) (node (node (node (lf 1140924421) (lf 15436415078) (lf 1140924421) (lf 1140924421)) (lf 136351858458792) (lf 53332555817045) (lf 141304358969537)) (node (node (lf 14698111123) (lf 15772418144) (lf 14698111123) (lf 14698111123)) (lf 1441187619047702576) (lf 8302034753247350751392) (lf 3391797)) (node (lf 1368103) (lf 118761216049288) (lf 68726792429613) (lf 3293533)) (node (lf 12819243183) (lf 12396716473473078771728) (lf 17114783975) (lf 3441021))) (node (node (node (lf 9731956871) (lf 12080513076) (lf 9731956871) (lf 9731956871)) (lf 68723839311931) (lf 16980353243) (lf 3260675)) (node (node (lf 12819062927) (lf 138553901154406) (lf 12819062927) (lf 12819062927)) (lf 9445602263833815416992) (lf 13134568226422340206628) (lf 3244349)) (node (lf 828759099802173604) (lf 1925339) (lf 69826572574799) (lf 3342691)) (node (lf 62125695672337) (lf 14698569875) (lf 2056315) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 12550824083) (lf 122060287918278) (lf 141304224768237)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 139101174472877) (lf 15101321435) (lf 3424537)) (node (lf 15101075617) (lf 14295801989) (lf 1108016365720846502) (lf 3227975)) (node (lf 1417261) (lf 8707854109071898083468) (lf 62129856716849) (lf 3162479))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (lf 846777897163456660) (lf 6376104027) (lf 141304358887647)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 12953575611) (lf 53332690051105) (lf 3195179)) (node (lf 10773132750418740527108) (lf 15503777927) (lf 1941739) (lf 3277139)) (node (lf 8707709976289488437388) (lf 16040714383) (lf 2023635) (lf 3408249))) (node (node (node (lf 11342520455) (lf 16644374648) (lf 11342520455) (lf 11342520455)) (lf 4094124083) (lf 68725987057749) (lf 141304224555201)) (node (node (lf 12684845205) (lf 139653010145376) (lf 12684845205) (lf 12684845205)) (lf 1441187618913386528) (lf 9445746396616225063072) (lf 3522869)) (node (lf 127005338443943) (lf 745551) (lf 110016824868412175078228012) (lf 3318163)) (node (lf 11745419407) (lf 15101206733) (lf 25233924200) (lf 3359103))) (node (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (lf 68723839311917) (lf 139103322218701) (lf 3416479)) (node (node (lf 122056529363086) (lf 16643981419) (lf 122056529363086) (lf 122056529363086)) (lf 680003) (lf 129757741859012) (lf 3211583)) (node (lf 828759099802157192) (lf 6241787981) (lf 69826438291503) (lf 3457381)) (node (lf 11216124826914795126800) (lf 51132995510293) (lf 8523833435) (lf 125353990062096)))) (node (node (node (node (lf 873787397950718084) (lf 15033172003) (lf 873787397950718084) (lf 873787397950718084)) (lf 1387141674136125476) (lf 135254830104774) (lf 1153060609606910140)) (node (node (lf 945853788618653843) (lf 876611) (lf 945853788618653843) (lf 945853788618653843)) (lf 16980091061) (lf 140202833862863) (lf 3326235)) (node (lf 1335331) (lf 125908377182341) (lf 9076870067985174806694) (lf 3195211)) (node (lf 4094009381) (lf 7449747535) (lf 13577312605488510795824) (lf 3375473))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 516135) (lf 14967087323) (lf 9445881521099733975230)) (node (node (lf 153933775536136) (lf 15772319828) (lf 153933775536136) (lf 153933775536136)) (lf 17114341567) (lf 1585320401457348640) (lf 3326251)) (node (lf 125905692598437) (lf 14564335815) (lf 1941613) (lf 3391829)) (node (lf 7449485359) (lf 53331750412305) (lf 2056371) (lf 3506553))) (node (node (node (lf 11342585993) (lf 12080144436) (lf 11342585993) (lf 11342585993)) (lf 12819341499) (lf 12839492374438441861196) (lf 1157564759124213952)) (node (node (lf 14832279693) (lf 15301738596) (lf 14832279693) (lf 14832279693)) (lf 106115557171377) (lf 15504023779) (lf 3473719)) (node (lf 1035923583015338118) (lf 1695949) (lf 139104127393965) (lf 3440993)) (node (lf 16040452239) (lf 1728595) (lf 25233924200) (lf 3473791))) (node (node (node (lf 44533509398537) (lf 125357211287616) (lf 44533509398537) (lf 44533509398537)) (lf 11658900734477227950124) (lf 14832804045) (lf 3547567)) (node (node (lf 122058542629006) (lf 17046683755) (lf 122058542629006) (lf 122058542629006)) (lf 1728707) (lf 129757741613220) (lf 3408193)) (node (lf 876591) (lf 7315628109) (lf 110621361574202983892762670) (lf 3408231)) (node (lf 106114751766697) (lf 12544200348022960848916) (lf 16980599003) (lf 9664593936)))) (node (node (node (node (lf 1409392645) (lf 15435874339) (lf 1409392645) (lf 1409392645)) (lf 101716973740181) (lf 1843417) (lf 2089087)) (node (node (lf 5704687637) (lf 917571) (lf 5704687637) (lf 5704687637)) (lf 4362592315) (lf 1827035) (lf 3309861)) (node (lf 811043) (lf 1695943) (lf 66528037642341) (lf 3342667)) (node (lf 12685025453) (lf 6375989263) (lf 1007699) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1597608) (lf 11208351879) (lf 11208351879)) (lf 136901614280873) (lf 14967070875) (lf 141304359002361)) (node (node (lf 1794203) (lf 139652204838996) (lf 1794203) (lf 1794203)) (lf 1581121) (lf 123709890961617) (lf 3244337)) (node (lf 99517413499013) (lf 972891882010476680) (lf 68727060930637) (lf 3539285)) (node (lf 4228243471) (lf 62127843418129) (lf 1126035161941164210) (lf 3342715))) (node (node (node (lf 11610988677) (lf 125356405981236) (lf 11610988677) (lf 11610988677)) (lf 12550824091) (lf 139103322218715) (lf 3187075)) (node (node (lf 990895282853200020) (lf 15435915366) (lf 990895282853200020) (lf 990895282853200020)) (lf 9445602264933595545776) (lf 55531981545509) (lf 3391803)) (node (lf 101716168335497) (lf 1695939) (lf 1957999) (lf 3539297)) (node (lf 62126769446959) (lf 14698586323) (lf 140754200477880) (lf 10939924496))) (node (node (node (lf 97316511015053) (lf 12885819456) (lf 97316511015053) (lf 97316511015053)) (lf 139101174472891) (lf 1826911) (lf 3227913)) (node (node (lf 6510092321) (lf 17046683760) (lf 6510092321) (lf 6510092321)) (lf 46734412128261) (lf 56631493189671) (lf 3522881)) (node (lf 1417379) (lf 15906513101) (lf 140203773255855) (lf 3539303)) (node (lf 864788446912544936) (lf 990910679573217476) (lf 16846119099) (lf 1376291))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186a2f9c52d0be5 0xa4c117490788f2 0x8ba484c0a9027e 0x18aa485c0a90272) (w 0x167c1f8490d8bd2 0xad40c6490f8c0e 0x167c31542b18562 0x24463e2876a856b)) (q (w 0xe1c03149138f32 0x245e04f8218922b 0x128c2064919840a 0x1f44368491b8b92) (w 0x247e3e287c2923b 0x12dc30389218eaa 0x197c34d81309247 0x1ca492c0030cba))) (q (q (w 0x1584314492783ae 0x16bc2da86329253 0x24b62da84009257 0x1042497c5f50c29) (w 0x1f443e749318b92 0x105249ac7c11267 0xc7c207c40f0b5e 0xc3c20149378922)) (q (w 0x24ee48f87989273 0x1a9a49ec5930c0e 0x18fc49746a78f26 0x24fe11f85e2925f) (w 0x2506326864b10e9 0x250446686511105 0xabc159818c9283 0x251626985009287)))) (q (q (q (w 0x251e434842910b5 0x25263e787d10f59 0x190c30c494b8ba6 0x1e942d4494d8bea) (w 0x1f1437b47a58cf2 0x191c31f8882929f 0x2414326888492a3 0x9042f2495392a2)) (q (w 0x255e3de871692ab 0x18623c4c7930f11 0xa2c4a649598bea 0x1f3c3e8875292b7) (w 0x17724afc4b912bb 0x1ecc36449618c7e 0x259628e859892c7 0x1bf433a875b0971))) (q (q (w 0x25a6193804292cf 0x22024b5c2b70c6d 0x254c48089030c86 0x25b63e2873692a7) (w 0x1b1c10d496f8eaa 0x1ec42e949718cde 0x25d63ab89738ce2 0x1cdc33787550975)) (q (w 0x19e43e7862c92ef 0xc9428949798ea6 0x1d6e3ae875a92f7 0x253c363497d8dfa) (w 0x2606192841292ff 0x1ce24c1c5e90c4d 0x1b3410d49858f66 0x10424c3c73d0cea))))) (q (q (q (q (w 0x1f143aa4989892a 0x263618383fe9317 0x19bc4c7c7af0ba5 0xfd44c9c7371323) (w 0x265e2f48628932b 0x10524ccc5f50c2d 0x10562e484a7064e 0x4cc09d88d50319)) (q (w 0xc9c207499b8242 0x267e152862a933b 0x54402149a18bd2 0x26963e886f49347) (w 0x1be24d3c64112b1 0x26ae16689a992e6 0x1f3c33c86f50599 0x26be48e86f4935b))) (q (q (w 0x6324d8c5b10451 0x264436349b383ee 0x26d6102821b1323 0x6ee0df81bb0471) (w 0x86a4dbc307080d 0x14dc30d49b9840a 0x1f443cb49bb888a 0xb324dfc775137b)) (q (w 0x1d3c38e49c1935e 0x270e0bd83550d6a 0x5a4e2c20d0451 0x4cc11749c7864e) (w 0x272e14586189393 0x1ade0bd866d0d6d 0x273636387c50f5d 0x18624e7c3dd0801)))) (q (q (q (w 0x17e40c649d1852e 0x27560f881f713a7 0x10024ebc5610c59 0xdec1a249d988f2) (w 0x1f1436349db8686 0x20bc452801693bb 0x1cf43ae86cc914b 0x261e4c383f493bf)) (q (w 0xc9c20949e1840a 0x11dc052840693c7 0x26943e749e5860e 0x26b64d6862c934b) (w 0x24f24f3c97f059d 0x17a429c85610a32 0x27ae4bb83f893d3 0xfd24f6c75d0e79))) (q (q (w 0x8fc2ef49ef93be 0x271e17a89c693e3 0x27ce090812302d5 0x1be44fac7b30f61) (w 0xb344fcc5d113ef 0x27f64b687ae93f7 0x1dd24ffc2a51355 0x17bc31547758fa2)) (q (w 0x280e2fb84429403 0x5ea502c5a707e9 0x17042f046b58d6a 0x26f64de87ce940f) (w 0x19cc3da4a098c52 0x110a339c79d0ba2 0x282e1f380c18182 0x27f61fa89fd0b9d)))))) (q (q (q (q (q (w 0xb22506c55f0c59 0x258c3e349af935e 0x28463d987c6941f 0x862509ca0f0c15) (w 0x1141a34a1592fe 0xa9411c4a178766 0x21cc32388be9433 0xa944d782389437)) (q (w 0x253e4a787c2935f 0x283c10b4a1d8592 0x287e18684f2941f 0x1e42510c5a70431) (w 0x15cc511c35512ae 0x289e2fa8632944b 0x1b563ea87b30da9 0x1ac4514c7ab0cc5))) (q (q (w 0x69c2ae4a2b8006 0x632516c4ef09e6 0x1c62141c283052a 0xa561aa80031452) (w 0x85a514c9210c15 0x1eac38c4a2f840a 0x2fc23384429463 0x28d6105818c9467)) (q (w 0xb3251bc55109dd 0x15442784a39854a 0x83c2fc85be9477 0x28fe2d28238947b) (w 0x632520c2050471 0xaf2142c2850532 0x96e07a80ef04b6 0x1392335c66d0cd5)))) (q (q (q (w 0x1cdc3b583f10b46 0x1d6c25a466d8cde 0x28c4e2476b8fb2 0x290e2f48606938b) (w 0xfd2522c2a51481 0x17dc2df4a478b46 0x292e2f4860a9493 0x12ea4c5c98b0d8d)) (q (w 0x25f416449219242 0x28743054a4d896e 0x293e4bf82c8943b 0x28a425b4a518432) (w 0x294e20e85dc9453 0x182252ac5fd0319 0x9b44d74a57929e 0x18224d7c20501fe))) (q (q (w 0x16343044a598a82 0x1a4e33b869294b7 0xb9c172828d1285 0x9f41704a5d820e) (w 0x29740fb818d1286 0xf0425c4a5f820e 0x26164c287c694c3 0x14dc17d860707f2)) (q (w 0xfca531c4f109e6 0x1f1c39e860b0b3e 0x1b2436686710cea 0xa364c9190ceb) (w 0x23fa331c6650cc6 0x1ce41f946658a72 0x8643e385a70ce2 0xfca338c6750c16))))) (q (q (q (q (w 0x3c239cc21b0b4e 0x9b4338473d817a 0xdd43034671813e 0x299e0ed82cc94cb) (w 0x1b6a534c09907f1 0x29ae11c86db8cee 0x18a2536c14f0319 0x76c2c682dd053a)) (q (w 0x29c605e80e094df 0x1b3a539c09f1371 0x28ac0bd46778cee 0x29d612088389457) (w 0x13ca53bc5370c0d 0x19d410c4a7985f6 0x19c4136809f0b42 0x19d641d88390ce3))) (q (q (w 0xfca358c6b102f5 0x181a4c2c607130a 0x1f0453dc3f30b3e 0x16742724a7d8e6a) (w 0x1c6638c835494ff 0x632540c27b0319 0x21f4149c2930502 0x253e4a7860c9507)) (q (w 0x1f0c1f8859f0c15 0x1e72542c66f0e6e 0x2a1e3ac879d8f3e 0x8b2544c4bb0b36) (w 0x2fc2214a8b8b6e 0xf8c546c5fb0942 0x2a461f28a3c951f 0x232549ca050435)))) (q (q (q (w 0x27c10d4a95820a 0xfd42cf8628952f 0xa944e08a189533 0x2a6e04982109383) (w 0x267a54ec05b035d 0x1b443e78a190b42 0x1cdc1fc46798cf2 0x1be416646d18cde)) (q (w 0x2a7e05e82608f9f 0x18aa550c55309e1 0x25b43464aa38b42 0x197c32e8002954b) (w 0x197e05d80f08cbb 0x1cde337873707e5 0x2952553c26305b9 0x47454b4a558a6a))) (q (q (w 0x11fc25b4aa98232 0x2ab608582dc9557 0x18d2347c7b30d1d 0x11142004aaf8bea) (w 0xf742084ab18132 0x12e255ac41d1567 0x10a42f14ab78b1e 0x287255dc23f1573)) (q (w 0x2da50ec5e9054a 0x11fc2084abd8136 0x2b0605d80de957f 0x182a561c05b0111) (w 0x1b1c3e182190b42 0x12ec3aa866f8cde 0x1f0e37b82c88d8f 0x12ea562c2b90c79))))))) (q (q (q (q (q (q (w 0x2fc06f4ac792fa 0x2b2e04780ee9593 0x181a527ca4f042d 0x9c43044acd8a72) (w 0x255c3a44acf8a82 0x2b124abc48906aa 0x73c0394ac58bfa 0x2a061438a80839f)) (q (w 0x2b4631389bd0b29 0x1772569c49b0c65 0x131a56ac5c30856 0xe142784ad7892a) (w 0x129c2084ad989e6 0x2b7607c82c895b7 0x86c56fc5a509cd 0x1c043d986cf0eda))) (q (q (w 0x1652367c7cd0f8e 0x7d45404a099412 0x189a570c2e505c2 0x1ecc3ea4ae38ac2) (w 0x170c26b851295cb 0x2ba602d80e495cf 0x2bae1f1848b0819 0x2a02576c3e50825)) (q (w 0x632577c28b11ea 0x18da578c27d051a 0x10ac2f14af38936 0x2bde094822e95eb) (w 0x270a57cc3a90b0d 0x165257dc56d0ade 0x167428049139226 0x2bfe1e784ce95fb)))) (q (q (q (w 0x1de23b6c7b30ed9 0x1e7c3bd4ae595ca 0x2c0624a84cc8ef7 0x1322581c471099d) (w 0x1822582c48b08c2 0x1e7c3b74b078a72 0x2c262e185e28edf 0x2a044a181c505c9)) (q (w 0x7ec4a142e5850e 0x762585c2e105ce 0xb944a181f500d6 0xa1e58582871502) (w 0x26430c85b70451 0xb961f883f5088a 0x182c3d8ca110f61 0x2c362f485cf1423))) (q (q (w 0xcfa587c9490b9d 0x2c3c4864b1185f6 0x2ace20c8ab29627 0x2c5645c85611165) (w 0x3d258bc03d0a25 0xbc2794b1980de 0x2c762dd82269637 0x16ec1154b1f89e2)) (q (w 0x2c8e2e585169643 0x103a335c66b0005 0x124c2074b258916 0x2ca62e58512964f) (w 0x22a595c7b10b9d 0x5041154b2d80ce 0x2cc62698502965f 0x173a599c3290689))))) (q (q (q (q (w 0x15842ca4b358f5e 0x2bde1318af6966f 0x1bfa59cc55f0c79 0x134c28246ff8e02) (w 0x14dc2f3861a9677 0x6760ce81fe967b 0x18b259fc06d0761 0x1ecc3bc4b4195ca)) (q (w 0x1ece23584008ef3 0x2d0e147827f0319 0xb2a5a2c55f0a2d 0x1792165c539129e) (w 0x28c43824b478856 0x18da518c30506aa 0x2d2652a818d0572 0x18e631c85ab0c75))) (q (q (w 0x245231dc3af124d 0xfc0e749158062 0x73e0928210807f 0x1612108c5310b01) (w 0x14c42c145818a62 0x136617c84d88b07 0x24da18cc2f30631 0x48c0aa4585883e)) (q (w 0x55e091815682ab 0x156a2c3c5310b0d 0x14bc2ae455b8a5e 0x156629785588abb) (w 0x5120a1c1210285 0x171452941458242 0x97e12f8a9a924f 0x2be249bc5c51571)))) (q (q (q (w 0x149c2a74a9b8a62 0x1536293854c8a9f 0x15222a5c5270a95 0x46c0a545498a4e) (w 0xf6e17783da8297 0xc72182c2eb0609 0x464097431d85da 0x15d62948574825f)) (q (w 0x15da181c2eb0605 0x14a42b945778a52 0x135629584d48ae7 0x2a0a098c1190261) (w 0x170c57a4a839012 0x2be60858b0a9573 0xa1a57dc52915f5 0x46449242878216))) (q (q (w 0x19a63348002924b 0xa330c6610005 0x1ab40bd40038cce 0x1ab6357817a8ccf) (w 0x70a0bdc6b302f5 0x1b7412a41c38d72 0x1ace36f82548d5f 0xd5212ac6e104a9)) (q (w 0x1c5c1aa46b98e2a 0x1b7e38d83548dbb 0xd52370c71d06a9 0x1c841bc43558e3e) (w 0x1c5639883da86f3 0xf6a38bc72d07b5 0x1ccc1ed471b8e5e 0xf6e39583da8e3b)))))) (q (q (q (q (q (w 0x135238fc76509a9 0x1d8c26a47218ece 0x13563b084d48e57 0x16a2396c7a70b51) (w 0x1efc2f945a98f52 0x1abe3e886ae8be7 0x1cb2359c7c50d65 0x1e7c0e1472d8f8a)) (q (w 0x1a463ae86908387 0x952344c7010d11 0x1eec38542558e02 0x1c2e3dd878e8e03) (w 0x1ae2333c7bb0ccd 0x1eec1ed46b98f76 0x13563dd84d487b7 0x1e1a372c7bd0dc9))) (q (q (w 0x1ef4330472f8f7a 0x1ab63de86ac8cc3 0x1caa36ec7bd0db9 0x1eac33f472b8f7a) (w 0x1a763d5869c8cff 0x1c12352c7ab0d49 0x1eac38747058f56 0x1cc63d587808e1f)) (q (w 0x1c7a38bc7ab0e2d 0x1e4c001471f8f56 0x5ee3c9817a8007 0x1a0236fc7930dbd) (w 0x1d3c34246818e9e 0x1a663a786988d0b 0x1c42383c74f0e0d 0x1d3c39447118e9e)))) (q (q (q (w 0x1cce3a787468e53 0x19a23a3c74f0e99 0x1d3c37046698e9e 0x1c563a787148dc3) (w 0x1a82343c6f30d0d 0x1bcc34b46a18de6 0x1aae37986aa8d2f 0x1bb2341c6f30d05)) (q (w 0x1bcc36146ed8de6 0x1bce44e80168d87 0x5a1afc35f002d 0xbcc00b42f785ee) (w 0x1d36406801685e7 0x5a3a7c89b002d 0xbd400b42e985d2 0xbe617c801685eb))) (q (q (w 0x5a1acc359002d 0x20fc00b436586ca 0x1d8644880168ebb 0x5a3b1c889002d) (w 0x22a400b476590e2 0x1e0645680168ecf 0x5a3c3c8a1002d 0x223400b478f912a)) (q (w 0x1e7e42c80168f27 0xda200bc7e9002d 0x20441b44015802a 0x2e00583688f4f) (w 0x1e9a008c01106d1 0x209c3794369904e 0x136609384d88de7 0x1d3212fc12504bd))))) (q (q (q (q (w 0x20943a7474d822e 0xba640782e88e9f 0x1c8217cc12705f1 0x47c26a4721823e) (w 0x1cae08f872a89ab 0x1d7238fc11f0e3d 0x20743b0475d9002 0x1d8e40a87628ec3)) (q (w 0x1d9a3b2c8090ec9 0x20dc3c047679066 0x1e1e41587868f03 0x1e4a3c7c8210f1d) (w 0x20143cf47939032 0x5e3ef80168f3f 0x28aa3d3c9f9059d 0x5445247a9840e))) (q (q (w 0x1eae478800b0022 0x1eee2ad81ab0c31 0x1ef62e889cd0431 0x83411547bf840a) (w 0x27dc164422b8276 0x158443047c58ba2 0x7a44fd47d190ce 0x219c28f885e8fbf)) (q (w 0x237428f88fe8fd3 0x236c28f88fc901b 0x22c428f88b89023 0x146c28f88e2904f) (w 0x1eee3dd8614907f 0x1674365876f09cd 0x21c64f3821690b3 0x222602e83d10119)))) (q (q (q (w 0x179c28b855f0c51 0x106c201488d8b66 0x225601982269123 0x181a44dc7030605) (w 0x244448f84e70b3a 0xa561ec8294913b 0x228605b8aa507f1 0x27744b68a050431)) (q (w 0x18640d089d29153 0x10742f048ad8c3a 0x17d431b49d38b8a 0x7ec0fa818c93cf) (w 0x27ee2408a0093ef 0x28061da83bb06a9 0x189a552c0a30ec5 0x14ec2c94b0b8bde))) (q (q (w 0x2d362da84129697 0x166a585c4811615 0x2a7a4ddc4bb1376 0x2d462fc8b4f8416) (w 0x2d4e29385290b29 0x17dc24f83e31465 0x2d561f280969467 0x28c05d8b57841a)) (q (w 0x23c44fb87f896b3 0x1e2c2a74b5b905e 0x2a2c30d4b5d8dc2 0x2d7e4ae84b69517) (w 0x2d86223848113f6 0xfc25b1c39d06a9 0x120425b4b65888e 0x129c4f34b67888e)))))))) (q (q (q (q (q (q (q (w 0x17244f34b698b92 0x2db601383f896d7 0xfca5b7c3890ab5 0x1d4c4b68933056a) (w 0x1ba25b8c4b70eaa 0x3d25b9c27702f6 0xadc5b54b7580ce 0x2de632184a716ef)) (q (w 0x10025bdc1050fc9 0x2dfe0568b7d8836 0x2e0605380af05d1 0x246a5c1c3890c31) (w 0x11d44c64b85863e 0x23c05789c6970f 0x12742218401081a 0x2e145c387ab08c6))) (q (q (w 0x17d41ee882f0836 0x127c3d540af8b92 0x1584280482f894a 0x543b24b8989a6) (w 0x189a5c5c00b0022 0x23259ec593167a 0x168411c4b8d80b2 0x2c0088780971f)) (q (w 0x14c0464b9191f2 0x1345964b9380b2 0x2e5629b8592965b 0x2325cbc2b705c5) (w 0x164029800b0796 0x2e6e02d80829733 0xeec25d4b9d80ce 0x149c2948592973f)))) (q (q (q (w 0x47c273881a9743 0x106c2084ba38232 0x24cc3454ba587ba 0x229c29c84e4974f) (w 0x2ea617582f1111e 0x23ca5d5c44f0975 0x2eb6293852d0c12 0x9ca5d7c5e9160d)) (q (w 0x113c44e4bb18dc6 0x5ec3784bb38a72 0x1002378c24d055a 0x14b43034bb58132) (w 0x2dfe1ee8b7e976f 0x103a5dcc2090e59 0x17b43054bbb894a 0x2efe2e4863c977b))) (q (q (w 0x2f065c98b2d1149 0x18a25e1c2b70c79 0xfc25e2c1b5036e 0x18b25e3c2ef05d6) (w 0x250a5e4c1b5036e 0x9241174bcb80b6 0x2e5e0838b96979b 0x149c35c87850a99)) (q (w 0x2f125e8c195179f 0x2e3e0da81b3171e 0x2f4e1e286b90e45 0x2f562e583250819) (w 0x94181866b0e11 0x14ac2734bd785d6 0x14c40e8828297b3 0x149c5db4bdb8246))))) (q (q (q (q (w 0x2f760c9860c976f 0x181a5efc2671779 0x2f862a2836d14fe 0x2cc25f1c4a71109) (w 0x2da5f2c1b70366 0x1dbc3da4be7813a 0x134c2ea84e717d3 0xfe417e829497d7)) (q (w 0x14025f6cbc707e6 0x1ee25f7c399073a 0xdb41814bf18d26 0x2fd6253890497e7) (w 0x1392594c3251651 0xd2c1e24bf789a6 0xddc2764bf9869e 0xf745be4bfb86e6))) (q (q (w 0x8b42db861897fb 0x2f461bb8bd097ff 0x300629685290c4d 0x300e15085f10c55) (w 0x23cc43d895b11ed 0x23fc321887e980b 0x30261f78bd6980f 0x175a603cc0711f9)) (q (w 0xc942864c0b97e2 0x303e1ee8404981b 0x120c25c83970c4d 0x2f662938bd89823) (w 0x1822609c2a10591 0xdc1794c1594fe 0x540088760982f 0x6545ee4c198016)))) (q (q (q (w 0xf7420d898097bb 0xa2c4198aee9837 0x307623f8b1295df 0x305a60fc09901bd) (w 0x11fc2074c178242 0x2e2e43e8b8a9843 0x19b2611c12909d9 0x3082612c36d06e2)) (q (w 0x120c3154c278636 0x149c29584e49853 0x30b62f886289857 0x1ed2617cba5110d) (w 0x30ce2ea8c318ef6 0xbd261ac0d30111 0xdc44874c37802a 0x1e542b94c3986da))) (q (q (w 0x30f638787189877 0x2f02609c2671825 0x1d442444bc1820a 0x31061ee8416987f) (w 0x1eaa621c3d907e1 0x186a622c47b08ce 0x20bc2074c478bf2 0x106c1ee8bd49893)) (q (w 0x312e192834497ab 0x12da5afcb5f1219 0x16cc2864c4d872a 0x1b6c3bf4c4f8c66) (w 0x295e52b82c898a3 0x314e24184810dc1 0x315624184810e31 0x2d9262bc42f0911)))))) (q (q (q (q (q (w 0x545c84b6587b2 0x129c45f4b9191f2 0xf7420e840098b3 0x31763ed862c98b7) (w 0x2e2a62fc4a71155 0x1652630c49f094a 0x14e42cd4c638aee 0x319e22284b698cb)) (q (w 0xa1c57081d51501 0x12da143c10b15f2 0xef425d4a81889e 0x89a634c44d15c3) (w 0x144a635c1250242 0x19b2636c4170b72 0x8ba336c44f0a72 0xc9c61b4c6f8512))) (q (q (w 0x443c34c37863e 0x1662638c8ed002a 0xc2c1a34c739402 0x181a63bc3d118eb) (w 0x253c1674c798bd6 0x103a4a7c26f0a82 0x12942064c7b864a 0xf2c1a24c7d863e)) (q (w 0x276c18c834298ff 0x49452483689903 0x552524c2f905ea 0x556289850d03a2) (w 0x31da347c68f0f9d 0x14cc26c47cf80a6 0xd14017833c89b3 0x320e18c833c98ef)))) (q (q (q (w 0xfca642c44f1511 0x8a2643c4b712de 0x7542c04895912a 0x2dae5b58a271913) (w 0x14c18583d1067d 0x3154387831c9917 0xf9417b4c8d8906 0x12dc4ae8626991f)) (q (w 0x189c257860692bb 0x222648c5e90a72 0x19c0414c9380d6 0x325e1d38586992b) (w 0x12da64cc6a1025d 0x25d425d4c9b92ea 0xb3264fc3b3193b 0x221a5f2c2a317ca))) (q (q (w 0x10cc3964ca1978e 0x3296253863c9947 0x1e2a5f7cbef0971 0x329e2a583050e0e) (w 0x25b42a282fd121d 0x313425d4545923e 0x2f9e0238be6921f 0x105a626c04502d1)) (q (w 0x52411c4ca9864e 0xc742804cab8546 0xe5c1c98500995b 0x1d925f7cbef195f) (w 0x22c046806700b2 0x22c01480889963 0x32ce0f182ce8053 0x4ba65ac49d0819))))) (q (q (q (q (w 0x2741fc4cb78332 0x157c2814cb98602 0x32f64fa85ce9977 0x32fe25b87578eae) (w 0x1822660c5c11819 0xf242664cc384da 0x24f2663c499198b 0x1ca664c5610bd2)) (q (w 0x123c07880ef03a6 0x1cb43e9407386c2 0x15842f48ad083a7 0x332e3228a0695a3) (w 0x2822666c0d70109 0x101a504c5390bd2 0x1e742c94ccf88d6 0x334e29c8c1499a3))) (q (q (w 0x2c5a59ac9111669 0x191c5034b178076 0x211428f884c940f 0x335e03580ec99ab) (w 0x166a66cc64d0bc1 0xf045444cdb8782 0x11fc4ce4a8983d2 0x1d5e3ab84ba99bb)) (q (w 0xc1266fc3b30681 0x1832381c65d0e06 0x147442649219242 0x154c30d4ce1908e) (w 0x33963d685ce99c7 0x104a673c4d709e1 0x28c3ae4ce987ba 0x9f44fb8a5c99d7)))) (q (q (q (w 0x33b626b8c0c84fb 0x159c3134cef8b86 0x108c192833c99e3 0x2b8c4de859299e7) (w 0xf741ff49bd8ac2 0x33de21185e299eb 0x2bc213ec27d15f1 0xadc17086390396)) (q (w 0x279a67cca5d020e 0x191c31b4cfb8b82 0x1ec63d8860699fb 0xffa67fc5e90b9e) (w 0x273a680c425061a 0x2b9431449cf8832 0x2cbe0548b2e9a07 0x3416269851909cd))) (q (q (w 0xb3a675c0a919d5 0x18a25eec26f17ba 0x42683c5e91296 0x342622e84690b0a) (w 0x342e217843307e5 0x343608d811d0471 0x223c28f8b351751 0x34464c983f09a1f)) (q (w 0xbac177809f1329 0x22ac2f488a69a27 0x345626486490c9e 0x174c68bc91d0f59) (w 0x346e10282189a33 0x34761ff80350801 0x20f268fc2411079 0x348e42b8d21847e))))))) (q (q (q (q (q (q (w 0xba2692c44f178d 0x296c3144d27811e 0x1f4c3e08a5b858e 0x9b439687a50dee) (w 0x17a417882ef040a 0x264c6924d29854a 0x1804687889e9327 0x1e943d685d29a57)) (q (w 0xbc41778d151a5b 0x2ac18784069a2b 0x22ac2e4896a9a5f 0x8ec41e4d318bd2) (w 0x23c05582e89a67 0x139269bcb7d1a6b 0x147c5f4c5d117d2 0x131a69cc2f105d6))) (q (q (w 0x14e469c4d3b87aa 0x15e4190850c9a7b 0x9445dc4d3f8b8e 0x26525dcc2f105de) (w 0xf3c0054d418132 0xf242634d43898e 0x172c6064d458922 0x5400582e89a8f)) (q (w 0x352e09c883c9a93 0x104a6a6c30d0805 0x69c0a14d4f8b96 0x354e148861c9aa3) (w 0x8ba4c0c5cb1301 0x355641e813b0476 0xa2c6abcd33045d 0x352e6a582e89ab3)))) (q (q (q (w 0x352c0498d330451 0x20f2049cd590516 0x24c4538d2b0276 0x24c1448d568127) (w 0x2e044ca88868127 0xbac17780930132 0x265619283428127 0x146c449841b1301)) (q (w 0x2ea444f4d4b87ba 0x14dc2f389071aaf 0x223c175891109ca 0xbc42e887af0e5a) (w 0xa446ab4d5985de 0x17443d789111ab2 0x81468988871a96 0x352e447809310ae))) (q (q (w 0x185a641cc771905 0xa3e2a985f5051e 0x355e1ee841b1a99 0x356668988871a6a) (w 0x24e04988571a96 0x22461ee83171121 0x42420f8d451a85 0x264c222888b092a)) (q (w 0xba444888871942 0x174c3d780bb12da 0x2a417448919132 0x215a448c891011e) (w 0x2fc69588911ab2 0x30cc2804891914e 0x172c449851d0ac2 0xf742128d1c9a57))))) (q (q (q (q (w 0x2dca6a1c2e908d6 0xb242f881df03ca 0x2cc396889f1356 0x22ac11682a50406) (w 0x2a441e89a70272 0x25b41fa829708e6 0x215c3dc87af0dfe 0x202c1778d130ba6)) (q (w 0x180417882eb112e 0x24c6a1886f110e 0x350e05d82e91122 0xc4411685bb09e5) (w 0x14dc69c888f0282 0x2642fa861b113e 0x328422282ef07ea 0x1ebc4b6829707d2))) (q (q (w 0x344c42b82eb0ba6 0x2ee40c98b729a97 0x26ac5dcc2c9171e 0x352c6acc8ab054a) (w 0x1eb437f86db1266 0x344c2e987b90f5e 0x3fc30088971016 0xf7469b4d4b90de)) (q (w 0x222c6a5888708f2 0x224405d82e91a86 0x11e468e40938126 0xba420e889187ba) (w 0x350e69088949a6f 0x1dc0244d5b852e 0x1ad4340809f1142 0x17c425d826b171e)))) (q (q (q (w 0x1e943aa82c9059a 0x25b437f86db1266 0xbbc1f8873f0e6a 0xbac00088971016) (w 0x610282a505e2 0x21bc6ad885701fe 0x1ab40ef889e8d03 0x122414e8749059a)) (q (w 0x12dc4f3826b04ca 0x19dc3aa8c5f1232 0xfc439f896d0dfe 0x18fc07f8d5b10ae) (w 0xd3434088ab0b82 0xbac44b880b05de 0x1e921a6c86f06a6 0xd4e17882ef0bce))) (q (q (w 0x51c0ed81691079 0x22ac1528a45059a 0x98c1a986190c7e 0x19dc05b8919008a) (w 0x4a437f86db0d26 0xfd44f0873f0e6a 0xbac17780ff013e 0x1643f34681840a)) (q (w 0x228607c810101ca 0x11146ad868110ad 0x34dc44382e9069a 0xd3604988a310de) (w 0x133c24c837f0015 0x27c4f7891893c3 0xa5c42b82eb05de 0x278426449ef84c6)))))) (q (q (q (q (q (w 0x11cc30e81090842 0x222c4f7864b1132 0x2fc69b8887069a 0xd3617480931146) (w 0xa5c690890b1079 0x24c451834d04be 0x297c41e434d85d2 0x33417382e1038e)) (q (w 0xa443268899101e 0xb840e388ac819b 0x203c066810714ba 0x347c148864d1132) (w 0x33604988a3069a 0x20f2173c6770ee5 0x17044b0434d92aa 0x2586210898892ab))) (q (q (w 0x17724f0c63f19f5 0x2ec06649ef8b86 0x10041c18402819b 0xba469a893894bf) (w 0x24c451842907ba 0x108c4984cfb8176 0x8a444a8d269a6b 0x215c131883d047e)) (q (w 0x225610182050c16 0x228c2e2842318f9 0x98c6a14d278126 0x1f2c102860b10ae) (w 0x349439a89ed0f4a 0x108c2074d378bd2 0x22aa6a1c4a3063e 0xf9417b8d431a6e)))) (q (q (q (w 0xbbc4078d270b7a 0x113c04988a305e2 0x229c67d88871116 0x22543d24d27819a) (w 0x229c17882ef0bd2 0x1cd64f687cb0e6a 0x1f3a04ac0951a69 0x22561e087e70846)) (q (w 0x1464449842318f5 0x22825d4c88f1752 0x155401981410536 0x13bc279886f0712) (w 0x10442ee85b90c8e 0x2ea421183150b8a 0x1dbc22788950976 0x34944b687550e76))) (q (q (w 0x222c05e889f114e 0x254174800b110e 0x113c39a88ab1132 0x221c453888b1a4a) (w 0x25439a8c5e812b 0x221c445844f1a4a 0xc944ed4095914e 0x2fc69380948537)) (q (w 0x33467d80931146 0xc562af8500812b 0x26822aacd29113d 0x22ac39ac5e903a6) (w 0xbc4177847f0936 0x17142f14895840a 0xbbc10285a89143 0x228a2d4c5e905e2))))) (q (q (q (q (w 0x108445080931a42 0x2ea604988a3012a 0x155443786510699 0x228c2108ba910ae) (w 0x25406688a70126 0x19142e085dc819b 0x25406688ab069b 0x25421080931146)) (q (w 0x1332049c0931146 0x16d44b54095821a 0xf742e289e2819b 0x156a4b5c41d0aab) (w 0x11140004ba9870a 0x21bc000c68101fe 0x108412088571116 0x17142ee85df13e2))) (q (q (w 0x192c000888a8bbf 0x62ef864d10de 0x215c2efc23f19ed 0x31ee2e280010d03) (w 0x18fc67dc4230bb9 0x31ee2e28c7b1156 0x20f255ac5c51569 0x31ee55a888718f6)) (q (w 0x21ba693c26d1231 0x2464455826d0c8e 0x1cfc4f686770b52 0xbac177809f07ea) (w 0x178c2ee8d230b53 0x31ec45384230b8a 0x317a63dcab5110e 0xbc417782050e6a)))) (q (q (q (w 0x1714340873588fe 0x2282340cc7b107a 0x1a0443784231a3e 0xa945a085008d03) (w 0x227c43788ab0ac2 0x177469ac64d0c7e 0x171417882ed0846 0xc3402783429a6f)) (q (w 0x44478887064e 0x227c12188ab0a32 0x17742f1864d0c7e 0x317a6a1c8570b8a) (w 0x1074443883d0002 0x215c23f8d371a86 0x108c69085e29a6f 0xbb469a4d438b8a))) (q (q (w 0x350c69b4d3585e2 0x24c63d8681114e 0x54c1d685868d03 0x420a9c5130a1a) (w 0x108c1a289db074a 0x226421f883d009e 0x108c2084c7b865e 0x20f269bc5c50b72)) (q (w 0x31ec69b851302a2 0xe941f1801098f7 0xd144ed8413081e 0x34de01d85c50846) (w 0x1a04449832f18f5 0xd12340c5c50126 0x4242644c7b992e 0x357624c84c49ab7))))))))) (q (q (q (q (q (q (q (q (w 0x357e3198c890c6d 0x358e6638d618b82 0x32826b2c30d09dd 0x337425b4d67888a) (w 0x106c1ee8401088a 0x2e1a6b5c0ff1ad3 0x29826b6c3dd0836 0x33744864d6f81fa)) (q (w 0x35c4119872c9ae3 0x446b688a70bd2 0x106c4ce843f094a 0x8ce17882ef1132) (w 0x441e0805d0fcd 0x226423f84a50972 0x250c58c818c9ae3 0x2a2a58cc899101e))) (q (q (w 0x35c458c81ad034a 0x41c05e80bf01ca 0x215c04c80b30522 0x344c1fa8445114e) (w 0x221c6508993113e 0x21bc17582ef0466 0x1eb449987af12da 0x2c662e987b70eb6)) (q (w 0x17244538993185d 0x2c644558c5f0c86 0x4ec1244b1990de 0x105c2de8229045a) (w 0x14dc69c8327111e 0x17242fa889f0c36 0x11140498b19057e 0xbbc1fa8099178e)))) (q (q (q (w 0x174c3d7896d052e 0x229c689885705d6 0x356434088a31326 0x1eb437f86db1266) (w 0x344c2e987b90f5e 0x3fc44b880b1326 0x24c34088a31632 0x1eb44998232978f)) (q (w 0x2f1c44385d30f5e 0x317e04986811146 0x317c45585c9185d 0x129c32c4bc7978e) (w 0x24c58c82bf178e 0x2c6625586811146 0xbc417782051a59 0x317e2da8618978f))) (q (q (w 0x1106220843d0801 0x8ec44c880f050d 0x12e41e0889e850f 0xa1c3f380fd12ea) (w 0x20c5e582e2850f 0x19c05e89f7009a 0x3e407e82890fce 0x20f24bac899101e)) (q (w 0x3442014287850e 0xecc25a40d187fe 0x186445383450c06 0x2641fe8219019e) (w 0x19dc5e385e7040a 0x174c3db875b0f72 0x215c1ee841b01a2 0x34b6252899c9797))))) (q (q (q (q (w 0xc1c5e584410022 0xc9c20d804f01a2 0xa1c41e83dd1132 0x2ddc11988aa81a3) (w 0x1eb44998d31114e 0x2f1c2e985e70f5e 0x106c207423388fe 0x2b44ba8d68850f)) (q (w 0x215c2e987b70eb6 0xb92068c0d10466 0x215c3d7896d1a66 0xbbc1488d130ba6) (w 0x221c4c988a705d6 0xb9668988568467 0x221a068c0d10465 0x172431b423385ca))) (q (q (w 0x17a416488ab053a 0x1cd45e3826d0bce 0xb962e987b90dfe 0x264c44380ad1ad5) (w 0x215c2e987b70eb6 0x34443780ff05ca 0x1a044518b190126 0x16ac65442e5914e)) (q (w 0x164444f44418b6a 0x1d6c16685d70972 0x1f543ec86ff13ea 0x110423f899f0fb6) (w 0x179c2fa88ab054a 0x228c068886f01fe 0x27444b68d6681a3 0x344c2e988570f5e)))) (q (q (q (w 0x33c5be4441910e 0x11041ee84790c32 0x228c58c809301a2 0x223a067c2e50d02) (w 0xb32068c5511a72 0xa9444b880b1772 0x24cc1fa80b305cb 0x1eb437f86db12da)) (q (w 0x344c2e987b90f5e 0x1042220c2eb05de 0x110444383dd1a56 0xbb432088ab113e) (w 0x1106300888b05e2 0x1cb2068c53701a1 0x12544ce4681840a 0x125420f899c8e6b))) (q (q (w 0x24c067888b1017 0x33e1e784c68127 0x101a44bc5611a0d 0xf842004975861a) (w 0x2dde0088d489633 0x2dda4d4c9a9059d 0x6b42ae4b779132 0x2d5a5dcc4f716fb)) (q (w 0x135c2794b578126 0x5041888bb8978f 0x1cd426382e90702 0x37c14b80dd092a) (w 0x4244b68ca1088a 0x24c5ab85d30f5e 0xbbc6a083e9083e 0x34241ff473585d6)))))) (q (q (q (q (q (w 0x2d5e44c8b8107ba 0x333c23485b91459 0xc345ab84071a9a 0x107c44c8735110e) (w 0x1ecc69e88a68e6b 0x2ee6447889f07ba 0x224a5e5c48b1405 0x2e145ea88ab1712)) (q (w 0x1dd45e580110922 0x34f42e888a70f5a 0x2d5c18383fd07f6 0x22641768bb91702) (w 0x223c28f841f0126 0x27f2176c89f0e6a 0x223c28f82eb05de 0xbb4443889f0e6a))) (q (q (w 0xa5c06f42ed8132 0x34f4453810908e6 0x24c39a888f05da 0x193c4e542ed913e) (w 0x1cd615282c687f7 0x3452119c2ed0465 0x272e2368205092a 0x12ac24a84410991)) (q (w 0x8cc4e5886f08da 0x11061768857083e 0x37c06e81a91229 0x131c04c83d5080e) (w 0x229c13688950432 0x174c3dc86770882 0x107c04989cb10de 0x11b41768857040a)))) (q (q (q (w 0x186a06ec1090466 0x1efc3d6826306a6 0x21ba0d4c2050ba2 0x22ac453889f1a52) (w 0x8ce322864b0ca2 0x131a176c26f14b1 0x110623883538212 0x157204ac49b0129)) (q (w 0xf8c20848958356 0x272e2308442922b 0x27f606e85dd1145 0x27f4119893f10ad) (w 0x171441e80dd1146 0x228c21580dd1146 0x108c2f040dd81ba 0x171467d42338b8a))) (q (q (w 0x27f63ce85968bc3 0x1b1a52cc26d042d 0x35341ff8099088a 0x16a444383dd061a) (w 0x374445826d01fe 0x347c43785e10846 0xe2424e8b768d8f 0xffc11284f70822)) (q (w 0xf741868b851a9a 0x113c4bb8d24844b 0x171407f8225110e 0x1b1c42b42258846) (w 0x195c437888b044a 0x180421188a11a3e 0x2452112c5e101ba 0xc1c5bb86c7893a))))) (q (q (q (q (w 0x2e14490844507fe 0x9b42d4888707ba 0x3fc29c86010cae 0x17142f08225111e) (w 0x347c43780dd1116 0x228469184231142 0x127461742258846 0xd1c5c2830716ee)) (q (w 0x90c443805707ba 0x1f9c1d985c50b52 0x228468f86570782 0x180444582250846) (w 0x350c42b85e101ba 0x16a636d8c5c844b 0x444383dd1301 0x22ac69088570486))) (q (q (w 0x108c2f0864d0c7e 0x89445385c519ee 0x55469b85128fcf 0x221a490c3250b8a) (w 0x8fc42b800119d2 0x20f42e284230bc6 0x229c2f0863f1156 0x146469a4977844a)) (q (w 0x110c186847f111e 0x2ddc2fb846307fe 0x35b41ee8977063e 0x8fc42b8001110e) (w 0x1f9c449883d0bc6 0x22ac2e280930846 0x178411288a70c7e 0x8964af862c8003)))) (q (q (q (w 0x227a3f3c4d71241 0x17404640018002 0x2dc50b84ba9127 0xba46968b7692ef) (w 0x294055847708ca 0xc341ee8d4d07fe 0x264c4438a178836 0x445180dd1116)) (q (w 0x2dde23c83fe96af 0x32841fa8445183d 0x21bc1488a17110e 0xbac17780f901fe) (w 0x25b45ab88a70126 0x37444585d30f5e 0x18a50bc0011146 0x186c0688553020a))) (q (q (w 0x352c17288ab0bea 0x38c06f8d5510de 0x111442b8099052e 0x221c6508d1307ea) (w 0x229c04982eb05de 0x1ee436d86ff16ae 0x1eb449987af12da 0x374445889f0ba6)) (q (w 0x24e50b80011146 0xffc04c844512ed 0x106c18683dd0806 0x1a4c3ad8a170126) (w 0x222c2e987b90f6e 0x24e00088a301ba 0x6a44438b7f10ad 0x14dc177809907ea))))))) (q (q (q (q (q (q (w 0x1ebc4b68d0f1a72 0x227c28f82eb0ba6 0x44518093111e 0x2a2a06ecbfd01a3) (w 0x221c6898857052e 0x34e429b80d101ba 0x244427481291a1e 0xbac17885d30f5e)) (q (w 0x24c447889f0a3e 0x3282068c0011146 0x25b4068844508f2 0x24c2e98d0f0f5e) (w 0x600088a3113e 0x33d2049c12909ed 0x127c20840d1861a 0x354427740dd87c6))) (q (q (w 0x15d2071c5b909e6 0x31413041a9837a 0xb9614b822c818b 0x1d8a447c26d0591) (w 0x22dc008800b002a 0x285e15c8b4e92ef 0x103c208832f191d 0x19c4d14a8b8b96)) (q (w 0x82c11349a3865e 0x7c44d94b4f8276 0x2d5e2e3850c9367 0x2e061bb842f06a9) (w 0x270a5dcc5cb1835 0x17725e5c2a90556 0xdc0a14c1b884e 0x2fa629c8be8983f)))) (q (q (q (w 0x311a59fc3cb167d 0x42617c18d050a 0x632623c3c9079e 0x186430a81ab04ae) (w 0x27c23c88b884af 0x23b40058c7098bb 0x24410f81ce98e3 0x11dc2328c70991f)) (q (w 0x1ea63d482189943 0x32d62e483e31969 0x14409a81f902d1 0xb8c54f89b2826b) (w 0x333e2dd85b3020e 0x183267ac4691319 0xebc2c04cfb8332 0x33ec10b41d783ae))) (q (q (w 0x33ee48f89dd04e2 0x2962684c23f0ffd 0x1ffa52cc119023a 0x2a43a64d0f8276) (w 0x332e2158cca9a27 0x2e8a68ac5610a05 0x26aa68fc539166a 0x30c42814d21853a)) (q (w 0x174c5f880b69863 0x4e4015816a97e3 0x158461885ce9a47 0x349668c8a189863) (w 0xa742e4849313cd 0x46c50c8d0d106a 0x24746724d2b823a 0x34c628f882899cb))))) (q (q (q (q (w 0x2c00880150e99 0x201c69288349a67 0x192c3278641105a 0x34aa692c11d0236) (w 0xb82695cd251a32 0x43c14e87ff0476 0x17543dc86db1a1a 0x34ac403828b1a4a)) (q (w 0x26cc0a781669a6b 0x8ec09d8b4f031a 0x20a428e87ff103e 0xa2c41181170aa6) (w 0x16cc68784f09a6f 0xa2c6928d370c2e 0x343e69a8d2b100e 0x34d46878d311035))) (q (q (w 0x34946848b469a1f 0x8ca687cd0f105a 0x1ffa692c7ff047e 0xa94695c8070476) (w 0x34c468c8d0c9a63 0x2da2698cd25105a 0x34645b4cd0d053a 0x34944168d31106a)) (q (w 0x34d62dc8a1e9a63 0x34e608e811b1431 0x343269ec5d31059 0x185c14e8d3719ca) (w 0x89c4d985b705be 0x208c08b813b169e 0xa2c692882d1a62 0xb7c4ea861699cb)))) (q (q (q (w 0x3434273829d0a6e 0x1ee43d786db1222 0x339440d851f0ba6 0x47c08c8823022e) (w 0x349441688291a62 0x20d24eac7ff0516 0x47408d8a1916d2 0x20b44ea88071a32)) (q (w 0x98c30d49d59a4a 0x1e9c222853716d3 0xf0408084bb0b36 0x4ec58f4ce583d2) (w 0x8a40998a34963f 0x28d64118117045e 0x1d340c6808f04c1 0x45c09c81330446))) (q (q (w 0x142c69142239046 0x16f410684170e9a 0x88e51a8223044e 0x88a4d1c04b1345) (w 0x207c2bd89a30506 0x129c31e855f0a06 0x208c08b811b0b92 0xa743d68775023e)) (q (w 0x1ee436d8d0d0ffe 0x1ed43ce8ce50fba 0x20b42e787b70eb6 0x190c40388290c7e) (w 0x343c40b89d50bea 0x16fc28484168447 0x14241f28d128a13 0xf943a6421f843e)))))) (q (q (q (q (q (w 0x142611685090272 0x1d340c6850b0269 0x16f4106820b082e 0x268c141821f0a12) (w 0x157c281881f0af6 0x88c2e484a70c7a 0xa743ff8ce50fba 0x1dd43ad879d1a1a)) (q (w 0x1eb43db87b50db6 0x20a441685cf0f72 0x190c2fa863f100e 0x47c41181170236) (w 0x4d64ea8d0f102e 0x1eb42eb8d091059 0x2864695421f923a 0x20d408d811d043e))) (q (q (w 0x30c4416421f826a 0x47c08d864d1052 0x140c2b088288447 0x46c50c86d70ef6) (w 0x88c403811f023a 0xa0e2e18cf68447 0x41c16e8b511365 0x1ffc1458823022e)) (q (w 0x34e44038d0d053a 0x20b42e787b90db6 0x87c111881f0506 0x4d64ea8135106a) (w 0x33da10fc10705b9 0x1ffc11f82238b8a 0x24743d68d3d0507 0x20d408e811b1432)))) (q (q (q (w 0x8ec69b8b1e8a13 0x20b428f87ff1036 0x2754145864d1052 0x144c0a8874c8fbb) (w 0x13cc188832516b2 0x206c2e384d70276 0x147428f87ff103e 0x142431f8829105a)) (q (w 0x275409a87dd100e 0x14265a08502826b 0x105a3eec6d50c51 0x28d631e89d58b6a) (w 0x11fc5714b418636 0x47c08d8d1496a3 0x14142af8b409863 0x46c414851d0a06))) (q (q (w 0x1724141882d023e 0x107c2074b41894e 0x207c684c4a7064a 0xc9420b4b419682) (w 0x4d432d86370b6a 0x2d0425385c9057e 0x34e441a8d0d053a 0x1eb43ba82830db6)) (q (w 0x32ec31c4d0f8f72 0x46c414865b0a3a 0xa0c4168135023e 0xa745a084a7057e) (w 0x1b6c69c88351a1a 0x2d063dc87ad0eea 0x174c5a08d0f103d 0x1d325a0c283105a))))) (q (q (q (q (w 0x147c68f4cbb8146 0x20b409a88311036 0x14e45d141358506 0x9ec5a742839036) (w 0x2c6c3a6427b8476 0x5bc01d822b1642 0x45c13d89b302ce 0x2d04403823b1046)) (q (w 0xac65d422b8276 0x5bc0b3803b0456 0x8ec09d827b1366 0x2d044038823022e) (w 0x4d4414422b8ffe 0x296440141358456 0x1194699422b826a 0xa0a3a6c82308ee))) (q (q (w 0x144a58dc81b0a3e 0x1772590c1510652 0x2d3e2e08b418c8e 0xd1a5d1c9dd0455) (w 0x26445544cbb86fe 0x344e09a88031a1f 0x4d440181191369 0xe340d6855a9a2b)) (q (w 0x347e2268b9e9a33 0x200a689cd131059 0x1b4a554c1351552 0x47408d8a1912e2) (w 0x25c609a88030232 0x2762691c991042d 0x9041194d258132 0x34c62538ba49a57)))) (q (q (q (w 0x344209831f0e99 0x1d3620e83dd0b8a 0x10741ee85c50825 0x206c28c881f064a) (w 0x25c269bc8290e9a 0x20c423c8c5b0132 0x46c52286d31746 0x90440381351006)) (q (w 0xa0a4b8c7ff126e 0x2964365876f0e9a 0x25c441a863f1062 0x249c49b8241100e) (w 0x1ffc41481351006 0x113c36442839a6e 0x20c440b826d0e9b 0x27c41a863f0c8a))) (q (q (w 0x200c08d85dd148a 0xa0c40985c5026a 0x46e21186c5123a 0x171440bc24119ed) (w 0x1ffc08d880712e3 0xa0c55488128237 0x208c699411b8236 0x14746198c308507)) (q (w 0x185252cc11b105a 0x343c4094aa988f6 0x46c41684791747 0x348a618c1351006) (w 0x20b408c811d04c6 0x33de09a88030236 0xa0c195857d0a19 0x18742a98551031a)))))))) (q (q (q (q (q (q (q (w 0x20d452c881f19ee 0x16cc2fa85f90bee 0x20a441181170b56 0x33dc30c42839862) (w 0x13aa141cc310506 0x24441ee840505f6 0x26404f87af1026 0x47c08c8d150ba6)) (q (w 0x4d4401811b105a 0x206c67b861d0a6e 0x20b208fcc310506 0x1eca141c11b1a2a) (w 0x20c2202c3dd0832 0x46c689411f823e 0x37c1c4855c89d7 0x7dc0b080bd09e2))) (q (q (w 0x333c17082e31366 0x98c686829d020e 0x8ac10b8b1b100e 0x1b6c33b89110ffe) (w 0x174c04c87b90f5e 0x208c08b811d1a2a 0x180409a88030232 0x46c416811f1052)) (q (w 0x46628e85d0822f 0x46c416841b1745 0x2b8a08ec1351006 0x4744c4411f95ca) (w 0x4d6275881307ba 0x4d43298d250505 0x45c275881307ba 0x207c2e5861f023a)))) (q (q (q (w 0x45e08d882914b2 0x20d408dc5c91a61 0x45e2758813022e 0x1c8208ec2f10e3d) (w 0xbc426a413585e2 0xa0e178872a8457 0xa3a178c38d16f9 0x106c068428f8c86)) (q (w 0xe2628d8b3a81a3 0x303226ac51b1661 0x108c14d44eb8b86 0x15f62e289608537) (w 0x2e0238fc5c119f9 0x14645c447218a4e 0x1ece28d8bea8e57 0x2d722a2c4530a89))) (q (q (w 0x17245b547ff8a4e 0x3362d780cc9007 0x2232403c51f17d1 0x7944a748138b56) (w 0x207e0828cb09037 0x144628885ad0a29 0x2f8228ac36f1849 0x114c61c482386de)) (q (w 0x213c02b87f89053 0x213c02788a4905b 0xe0c1c380e09063 0x111c2268354870f) (w 0x223668c80e4906b 0x22a43d7494f8c3a 0x4b410d49618baa 0x1c0e08b87029313))))) (q (q (q (q (w 0x87252cc641144d 0x1ca43c549df93be 0x2c6e1c2861c8f17 0xb9e10d82e709d1) (w 0x2cee126824f0471 0x6d451fca3f0a05 0x235460c4b5d836e 0x2df63218d5296d7)) (q (w 0x2e0608b8bd7016d 0x105a5c4c53b09c9 0xfc25d1c5c907c6 0x19ac38183550896) (w 0x29941f84be1822e 0x2fa648f896d08a6 0x2fae29c8b351a09 0x440058015002d))) (q (q (w 0x18fc5134c0d8fea 0x3096239861a9833 0x30c621884330969 0x30e60d981bd0b31) (w 0x2bca658c59f19e1 0x6543ff4af3856e 0x2b8a667c5930b32 0x10cc38d495f92be)) (q (w 0x284650885d299e3 0x103a659c0fb1965 0x12545454cf7807a 0x270a67ec013000e) (w 0x13a427383750a7a 0xc945754d0d822e 0xbfc1fa4aeb8b96 0x343e103891685ff)))) (q (q (q (w 0x344e25c836f096d 0x197257dc11715f5 0x45c001465d822e 0x198608b86608007) (w 0x19aa14ac1170529 0x45c331466b822e 0x19a608b86688cc7 0x1ada35ac1170d69)) (q (w 0x45c35846b7822e 0x199e08b86668d63 0x5ea356c1170d59 0x45c5f6417b822e) (w 0x270e08b89c297db 0x30225b9c11716e5 0x45c5eb4c09822e 0x1bc608b86f097af))) (q (q (w 0x2f2a515c1171455 0x45c3d44bcb822e 0x1ea6052875c822f 0x52a68ac30f0685) (w 0x1d12692c6690d52 0x78c4e14d318dbe 0x27c52841e397a6 0x12432e867a9a67)) (q (w 0x249269bc9890cf7 0x27c54b8d370036 0x34e62e08c189a6f 0x5400580110f25) (w 0x1f745204793918e 0x1f760a4856f0556 0x39258dc3831635 0x29b20d6c1ad0356)))))) (q (q (q (q (q (w 0x8c4924a6d8246 0xb8a69ec2170432 0x29020d5c1ab0342 0x2f2c4e18d07037a) (w 0x9c413484530896 0x350e1ca85929a83 0x1eb449985670c4e 0x2c826a4c7b50f3a)) (q (w 0x6dc2b94d4b8b96 0x14cc2988d469a9b 0x19dc4b687389aa3 0x185a39cc7b90f5e) (w 0x35926aac52f0a6a 0x10426acc5330a5e 0x235260ec8f9183a 0x2644dc4d659ab2))) (q (q (w 0xa7415b8c1c9acf 0x35a628e88ec983b 0x23b46b5c5e91251 0x23e46a888e1053a) (w 0x35526b8cb0f056e 0x23d2168c2d105aa 0x2822168c2d11ae2 0x35a41684a098ac2)) (q (w 0x8ca168cd5111c2 0xb4447882d505a6 0x13dc17d83f885a3 0x35ce2e486349ae3) (w 0x182c2f48d7591f2 0x98c2988535088a 0x270a6bbc8f505c2 0x170431a4d798a82)))) (q (q (q (w 0x19346aa4d7b8c8e 0x14e46aa88f49afb 0x27c6a083f89aff 0xbec45b88f51232) (w 0x235427b8a1f1aaa 0x2cdc4b283b91afe 0x1b6c33b896d0f3a 0x17443dc87af0f6a)) (q (w 0x14cc29785250ac2 0x23c46b48d751132 0x8ec16b824110ca 0x14d40ed82db02c2) (w 0x7f460682d10a62 0x23b41ae836706c6 0xa4430b42d79096 0x35fe6ac88b69aeb))) (q (q (w 0x35ce29a85311ae5 0x14d46c0c5c91949 0x11fc5df4d838a62 0x173c3db875b0972) (w 0x19243c983c101fa 0xd8c0fe8c0d1ae6 0x212c476835d06ce 0xb446bd88f11ad2)) (q (w 0x35526b9c5350a62 0x1d5a6bdc8f50522 0x11141e08d8581fa 0xb64327861b0f26) (w 0x303429785351af6 0xd741b3836303fa 0x212c4768d6911ea 0x23c41488d7c9af7))))) (q (q (q (q (w 0x132a6bdc8f51af6 0xf04463810f1aee 0x2b8c4b2847f0766 0x1ed448f89330f3a) (w 0x15842e787af0f5a 0x8cc47885e90c02 0x23e411988f11ad2 0x303447682d71ae6)) (q (w 0xd741b3836303fa 0x35ec0ed82d11096 0x147411188f08467 0x12ec22788b685a3) (w 0x16643d0875b126e 0x19443c983c101fa 0x15841b3836306ba 0x1d2424244cb85a2))) (q (q (w 0x35a668587a18dba 0x2c7c45b8865013e 0x14fc1dc88d51ab2 0x2b8c59b89650a72) (w 0x1ed44b689330f3a 0x173c25587af0f5a 0xb4426588f10ca6 0x158444c852f0a4a)) (q (w 0x23e447685e90c02 0xee629c8d6485a3 0x35ec11982d905a1 0x7f460682d71ae6) (w 0xd8c1ae81db1096 0x241c47a423386ce 0xb5e6a888e085a3 0x14d430a42338466)))) (q (q (q (w 0x2bbc6aa42d98a5e 0x13ba1aec8f50312 0x14bc0c184f1183e 0x47439643638a66) (w 0x132e222875686cf 0xbd258fc2630459 0x27fa01ac035011e 0x14c427588f103b6)) (q (w 0x27fe119887d0a66 0x23e42e38d210c79 0x23c40ed853513fe 0x21f4299853109d6) (w 0x8cc43e80ff0466 0x266c27849ff918e 0x14bc0c5818911aa 0x3fc4d54c0d8a66))) (q (q (w 0x24cc5518238983f 0x34863dc87ad0db6 0x3fc1664d738ba6 0x2a405186f29aef) (w 0xa741638263045e 0x14c429a85c70c7a 0x544119887d03b6 0x35ee425815902ba)) (q (w 0x28641318203044d 0x5646bd88f90e6a 0x212c0ed814702ba 0x1b6c37f823310fa) (w 0x172c28741598f72 0x566299853102b2 0x98c1368c2511e9 0x76c2978535058e))))))) (q (q (q (q (q (q (w 0x80e37f823310fa 0xa9447c85c70c79 0x35ee2988535053a 0x5643dc820310c9) (w 0x21f46bd89ff0ba6 0x57457a41598466 0x56447885c30a1e 0x27fc42585330a62)) (q (w 0x5762358d2e82b3 0x1442101c2a51ae5 0x80c47849ff8a62 0x14345ab85c311f2) (w 0x14cc29889ff028e 0x56423f823310fa 0x32ac4e14159864a 0x17bc1b8819b195e))) (q (q (w 0x166461685a10b3a 0x14742b08929166e 0x23840ed88990a4a 0x24cc3ba891d02b2) (w 0x23b4119887d054a 0x21f40ed87350407 0x1e743dc86ff0466 0x9b416849ff8f6a)) (q (w 0xb46297853504c6 0x27fc57ac5c911f1 0x28ba4ffc5d30f5a 0x14cc29784f10252) (w 0x111404f83f896af 0x22dc277861b05f6 0x98c13682d111ea 0x14cc297853516ae)))) (q (q (q (w 0x1ebc4b687b90cee 0x2d5e119887d0ba6 0x21f4168809f116d 0x2fbc14a4d738466) (w 0xbf46b983f301fe 0x25b444c85250602 0x1d6c3d687750f5e 0x134c28d85d30f6e)) (q (w 0xb4445b815911c2 0x3094463861b088a 0x98c297826d11ea 0x35ce119887d0a6a) (w 0x35cc274821507f1 0x14bc29a861b088a 0x174c3d7891112da 0x238446a84d30a36))) (q (q (w 0x9b447a826302b2 0x8cc43e82d1116e 0x329447c4b5796ae 0xa742988535054a) (w 0x14d4249863c994b 0x32941634d738a62 0x1bfc4ff81db16ae 0x8cc43e85d30f72)) (q (w 0x35ee011812e96af 0x35f60cb819b09cd 0x208c07f80fb0785 0x1ab4392891f16e6) (w 0x1ebc4888d7d0a4a 0x166c2b285630b9e 0x23b413385390b2a 0x3fc4638a5911ea))))) (q (q (q (q (w 0x21f40ed8531094e 0x1ed43ce84d30466 0x564470851b0b9e 0x76c65289ab11f2) (w 0x1eb4101823310fa 0x146c2e787b50f3a 0x3294163815911c2 0x1bfc119887d03b6)) (q (w 0x238428d85cf0f72 0x219460689ff02b2 0xa9457a420396ae 0x17245694725994a) (w 0x3062411c5310a6a 0x27fe2e08531094e 0x235417d851919a5 0x356402b8429068e))) (q (q (w 0xecc37b8911123e 0x23840ed84b9059e 0x25f4119887d02b2 0x8cc43e81db059e) (w 0x9b455d886495eb 0x21f42e089ff11ea 0x12b42cd4abb8466 0x359428c85390596)) (q (w 0x11fc3ce863d053a 0x2aec1678af50df6 0x76c298853501fe 0x21f42e0815911c2) (w 0x80447689ff11ea 0x60e0c181890466 0x170433885df10c9 0x22dc227823310fa)))) (q (q (q (w 0x23c44ff88f50306 0x191456941838406 0x14c429a8183118e 0x60e10188f10b82) (w 0xb2e132826b0d6d 0x177e101842311e1 0x28aa4bfc97f058d 0x9ac0a489dd1312)) (q (w 0x34cc4e086f704ca 0x76c44c8525059a 0x8cc43e815911c2 0x28224ffc09f040a) (w 0x192c47688f50a32 0x17744ff80ff118e 0x13c443288d50b8a 0x14bc4508161047e))) (q (q (w 0x8cc43e81db0a66 0x319a0acc15911c2 0x2444638c5b01fe 0x16fc2be847f039e) (w 0x1d6c2e283dd156a 0x219416882c70dfa 0x76c299818b0a6a 0x246119887d054a)) (q (w 0x22dc048823f126d 0x177c43e82a502b2 0x80c478818311f2 0x113c33840918466) (w 0x60e3318c5482b3 0x1ac2048c0911095 0x181a101c12f0d3a 0x2fcc119c5eb0896)))))) (q (q (q (q (q (w 0x15f62d8822685a3 0x1e522efc4950819 0x15944e149ff8d6e 0x2aee07f89a89413) (w 0x2b4e299852f09e1 0x182257ac2411095 0x2bd41114b578bd2 0x2fce0f289c295eb)) (q (w 0x3066111823f1095 0x176c0c58c8f13b1 0x14cc29a83dd0b7e 0x319e2f082230bb2) (w 0xb3405b81e91a6d 0x1cfc37f86930cee 0x11fc20883d707e6 0x9ac30d844516e2))) (q (q (w 0x27c1028a5104c6 0x14d41528c1910ca 0x23e447688990a5e 0x2bd443e80ff0c7e) (w 0x22dc11185db0bb2 0x178432588c718ce 0x2c1c1028d3c8bb7 0x19dc2f4826d05da)) (q (w 0x35ac3e9891f0fb6 0x51c5224c67854a 0x323e29985310a1e 0x2474652ccab1455) (w 0x17b437a812d0256 0x1c9452b82c9149e 0x3064432826d040a 0x23d444c85250a72)))) (q (q (q (w 0x14c466088e10bb6 0x231c07f88ed0a66 0x2bd443e85e10c8a 0x21940ac8d7e949f) (w 0x231c52788d51832 0x23d457a887d0c8a 0x2382527c5e10bb6 0x1b6c6478cc198ce)) (q (w 0x21941368b070f9a 0x2bd443e88991832 0x23e42f482230bb2 0x23b42ed88f5149e) (w 0x143c6604c8f8bc2 0x3064432836302b6 0x23b464788d515a6 0x88c2ec8a4f11f2))) (q (q (w 0x2bd443e85db11ea 0x226429985310bc2 0x1654160892886c7 0x247c3cb87d7160e) (w 0x14e43bb87750ef6 0x270a2ecc5e90ac2 0x141a2edc53d0a76 0x26c5154a4f98a2)) (q (w 0x13a465b84e495a7 0x306603386f295eb 0x189a628c207042d 0x131a647c4830ada) (w 0x32de23684950832 0x1e12660c44b1885 0x27c4b04cd38cce 0x35fe1508c2c92c3))))) (q (q (q (q (w 0x2b5a6c3c1bd0d6d 0xa5c6124ad7883e 0x131a6c4c52f0a6a 0x114c3034d8b883e) (w 0x16626c7c53f1b1b 0x21926c8c3950ace 0x1adc5004d939b12 0x21f414889069b2b)) (q (w 0x14bc29a80ff120f 0x35ce2e48d729b2f 0x36662f5842f0c0d 0x366e2f682690c11) (w 0x364a6cec3b51385 0x11ac16c4d9f84d6 0x98c08782e285b3 0x1ee433b8da19232))) (q (q (w 0xb6443288b70ba6 0x1c9443e864f06ba 0xd8c4788091053a 0x98c6124da391ea) (w 0x14d43dc86ff058e 0xd8c47885d30a5e 0x1114131861c984b 0xad455183f30432)) (q (w 0x1eb433b896d1266 0x27c2e987b90f5e 0xb6447c8865116e 0x21f4327882306ba) (w 0x23c42978da3184a 0x309647a88c706c6 0x34826d1c6411045 0x158435686a30296)))) (q (q (q (w 0x1eb4499862d1806 0xd8c47885250ba6 0x1c9447681df03ca 0x3682601cda311f2) (w 0xb6445b8091053a 0x64c4e14da18c9e 0x8642b383731b4b 0xfd41f985ef0be2)) (q (w 0xad43158aa30c5a 0x25b44998bc91b42 0x1ee43d787ad0cee 0x219445b809f0ba6) (w 0x21f4327835d05b2 0x30946d188f91806 0xd8c47888990a4a 0xd7647a88c711da))) (q (q (w 0x2f2a601c5e915c5 0x114c2258c258a82 0x22642928b0d0c12 0x36862f4836311e2) (w 0x1adc1ec853f06a9 0x350413883f30c0e 0xb7411d8865013e 0x22642928da104c6)) (q (w 0x1b6c14e884b0122 0x1ebc48f896d0f72 0xd8c47888ed0ba6 0x368615482ab0bd2) (w 0x369e2f48ae305ad 0x23b42e987ad1266 0x23e41b188f106ba 0x36a6463829d1ae6)))))))))) (q (q (w 0x24645838c0d10c9 0x36ae45b88ed1096 0x1bcc02a813902d1 0x24420f841502ae) (w 0x36b643281891096 0x266e46a899b09e9 0x9b44328b591b59 0x1ebc48f86771b56)) (w 0x1ee42498ab31aa2 0x21f41b188f10ba6 0x36ae2e488230c92 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,26911195140),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(20,7674638256168252850309),(26,7342691439533838475398),(31,113260906021007),(57,8302021209458958532742),(72,1925297),(73,129757741613093),(74,9445881507353825247377),(87,9408979024651333574776),(96,9224371956933029675155),(98,9224227824150620029075),(102,1153061707239284929),(103,8302034753247350726816),(104,15369732309),(110,16510574808),(113,8449559153044570308740),(139,6247244621162532862840330510303236),(140,206716307120231),(141,2089173),(142,218259904036963),(143,13245334269153927553118),(151,1315079681447600132),(152,1315106069726666756),(154,224307217989731),(161,810742502202318980),(162,1026919682631049348),(165,161635054764071),(169,76775866384068991396659335),(170,9076838540037124849798),(171,126455515504774),(172,563003285440045109),(174,1139534415280119941),(189,1806001728584532012),(193,38387305919409498479935492),(206,864788446912512165),(212,13503584177088541343783),(213,9445800424966601416864),(214,1067474069577007252),(221,170427658133519),(225,128452426897000134244352014),(231,102266662445202),(233,1724945734069534770),(235,16040902799),(241,152464114477142015958780054190553332850734),(257,32038674276312695781498884),(264,139654017630414),(271,869299194305118384),(273,2039992),(274,38387453493361538668937248),(277,213861857525859),(281,1711436585126027349),(298,130870721258093759498174490),(299,633901773896631326170330546338),(301,9371945894126522990734),(303,12081062043),(317,1031430430090764457),(318,9445786914167316562065),(321,216060880781411),(322,1139539361270186146),(323,14899912902),(327,1148557008569901229),(329,1053946228801650850),(330,32039670540121858879537156),(333,136904701485192),(344,9408893426020367302818),(346,1720444882952806462),(357,15089914069593136472110),(360,940932357460450251106844975108),(363,1925222),(364,1153060608600187093),(370,1139510223473770644),(371,257522057164172478927826354196),(372,80273342496835),(374,14020088513050473668653),(376,16913375373),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(383,12544168821175965876229),(385,1459212463857246212),(386,1459221259950268420),(394,13208945174268498165830),(396,1026937276964839556),(398,21878128711),(422,140204444491992),(425,1013431976714764496),(426,15053020595190753755202),(428,923326993851793540),(430,129200938549342),(431,932334193106534532),(433,2040043),(434,986377388634980484),(435,126045163959114853190877234),(436,119860593524899),(444,126941195970631135958433804),(451,923346238124064922),(452,13208413748962578186278),(476,1058463018809958509),(493,213861052088403),(509,9335178524913699397813),(514,139103322153108),(519,14899937478),(522,17114529927),(544,1013431976446263501),(613,8154005873315648503840),(618,13208413752811003355174),(620,15436906723),(629,136905171460322),(644,314470019275912684102266372134),(648,130857387475110),(650,15385052987366054699085),(674,1878069770868924493),(676,13429788193594314358828),(677,13429734148748914294828),(678,13429788193594314162220),(679,13429788191944442740780),(682,136903694917767),(684,138554371768492),(685,130307430383788),(686,138554371571884),(697,13503521126143398363182),(698,13503584177088541343790),(699,13503584176538181550126),(702,1112492474403037348),(704,131407076245678),(705,139654017630382),(706,1843407),(707,139654017433774),(724,1400689310483333182),(748,888879336213870784220666568769),(749,2292182188181463838263381710028846),(751,1108009217888501958),(752,2097401),(761,15053110685878018850874),(796,1153061708313116862),(797,131401304367238),(814,26105888772),(815,122058542678163),(816,26374324228),(817,26642759684),(818,1143983582974156901),(819,1751958533056086060),(820,27179630596),(821,27448066052),(822,1032479775865302696979031826500),(823,15385147558008749203476),(824,563000536660975669),(825,24764162152),(826,7084360464604760604757),(827,3547445),(828,1860056471401144358),(829,36284957532164),(831,3252489),(832,1878068121400131637),(833,3350793),(834,3318031),(835,3350799),(836,3547409),(839,1265547233580154912),(840,3514649),(841,3547417),(843,3350811),(844,3318049),(846,3252517),(848,3350821),(850,3252519),(851,3285287),(853,3350823),(854,1769972931565568044),(855,124826092160020613624643610),(856,1783483730447679532),(857,126035017979635242799349786),(858,1819512527466643500),(859,1842030525603495980),(860,14352044320389790793794),(865,3350833),(867,140204243116248),(868,4612100396326377136148),(871,115154169283443240294711316),(872,1878051627853185044),(874,3137847),(877,3547447),(878,14499618272979467206722),(879,14794766178158820032578),(880,14942340130748496445506),(882,3219773),(886,3350845),(888,38085074315869460290191404),(889,129202415255684),(895,3547457),(896,3187015),(897,450401748809957380),(898,3252549),(899,3318085),(901,3187055),(903,3252551),(904,3318087),(906,222657145110611),(907,218259098599507),(908,14610298737421724516418),(909,219908366041171),(910,224306412552275),(911,9408965514402811355326),(912,15053034108739421585474),(914,15771115583),(916,3318097),(917,13208440776058035019846),(918,1878068121400131634),(919,3219821),(920,3252585),(921,3318109),(922,1441221704109490224),(923,1878051627853299732),(924,13909259409475521249300),(926,122058542899360),(931,3318111),(934,4612122914324513988628),(935,80273342496875),(939,4464580493531446640672),(941,3514721),(942,92368775725188),(944,1026900988382969956),(945,954843394345042004),(946,864771401797632064),(947,1134987379439861884),(949,1724931989905834064),(950,3449189),(951,3481957),(954,3383655),(956,3449191),(957,3481959),(960,1143994578694602878),(963,80273342496880),(964,3285357),(965,2990417),(967,1035908187637710950),(969,1008926177124515936),(974,3481969),(975,810728206269186100),(976,32040076422541273222185026),(978,1860053722890649650),(979,4464580475937112850464),(980,959359089606967428),(981,1117012568181407864),(984,1697925787183579228),(985,544994935452770340),(989,9445872513899271258316),(990,4464580473187864035348),(991,544992733543440404),(993,1873533183275270176),(994,4464580475937247166496),(999,118761014304901),(1000,1035926878865449012),(1006,572024229797994543),(1007,36574175475913290428973073),(1011,1121524965579727016),(1012,1026919679208005684),(1023,307042076661112988414421516332),(1025,9445881522747927675086),(1027,4612231016111485501508),(1029,1843335),(1030,1144039658134380649),(1032,1135032458745421929),(1033,115461677079162465094197310),(1035,136905708019881),(1037,4612194975767178092576),(1039,62871226962398830050476096),(1041,140754603040993),(1043,1026937271394050132),(1044,14021056788617746849869),(1046,136348636741648),(1047,136354408792184),(1048,1116972981131706488),(1050,123314344747336099095494722),(1055,126451958227045),(1068,11400641839687277518884),(1080,19647258416744840498020384),(1092,923334691372802184),(1094,8744783632612264771732),(1095,11806479192865823432736),(1096,139102718173317),(1097,7674768869354546274440),(1098,138554371571901),(1099,4686036011203685048382),(1101,1747442840008957956),(1102,126035128867289459990429732),(1104,16711876792),(1106,1116972980930379896),(1108,15384967400829514850324),(1110,633901773306272447823716139170),(1155,9335178530962020147264),(1156,101167217877125),(1157,846777897163497605),(1158,1720444885033271358),(1159,1585320401323024416),(1160,3416421),(1161,13171484235866900856880),(1162,135254830178520),(1163,1387155418501259314),(1164,169330495422517),(1165,1148536666329833670),(1166,3383607),(1167,3416445),(1168,1121524965579702440),(1169,37783433354953239219109920),(1170,450396249573859332),(1171,17181909205),(1172,14093884496544566927422),(1173,1153061708313116883),(1174,1130524467246309524),(1175,1148557009912430812),(1176,140202632478930),(1177,3383679),(1178,3137917),(1179,16711852216),(1180,972894631594459269),(1181,3121521),(1182,309521886228302930912586989648),(1183,1121531561642467497),(1184,1157562001754161216),(1185,1053948428495978658),(1186,13208364209916567396422),(1187,977380083239649332),(1188,3137913),(1189,3137657),(1190,1148557007965921468),(1191,77380587534779238151618708),(1192,1157565308677881920),(1193,1157494381789249600),(1194,140204713124056),(1195,38085074455495893286748226),(1196,1153061709319733436),(1197,1148557007965921461),(1198,38387896273767753061204000),(1199,314473646385412920766806753312),(1200,4464580486932766097461),(1201,3449141),(1202,111225640025578959729721392),(1203,1445708813008764960),(1204,91268995678343),(1205,16711852167),(1206,3416405),(1207,2892117),(1208,16711688361),(1209,3448953),(1210,1031445275444158612),(1211,981901280825409620),(1212,1589840494832894014),(1213,135255434215590),(1214,2892097),(1215,1391648023146627120),(1216,15503917266),(1217,1720444885033402462),(1218,37783433354950489835978772),(1219,25692699239112873404039188),(1220,11363649242107861958661),(1221,2892085),(1222,990910679573217485),(1223,3407993),(1224,2531449),(1225,563016480385048643),(1226,127008090128520),(1227,1720444885033402430),(1228,1153061709319864508),(1229,4787230566591799118453244578570340),(1230,14899937415),(1231,1720444884831944769),(1232,1720444885033271361),(1233,127004935594119),(1234,3137857),(1235,1148557008301686972),(1236,544971293066657824),(1237,544971293200875552),(1238,38387453479834795660148768),(1239,4686035998006323879974),(1240,1112492474403037332),(1241,8633945523490613698722),(1242,66524010545172),(1243,990910679573176468),(1244,169328347742228),(1245,500954135271504611083693451522241779335200),(1246,314473646385435442613838397520),(1247,3023207),(1248,4685765756189017423904),(1249,262470492037476332793191841836),(1250,103366442524819),(1251,109412279795844),(1252,6936804533563641110676),(1253,9224385468831423414426),(1254,3088693),(1255,123709823819924),(1256,1153060609606779061),(1257,140754200207544),(1258,138005219885254),(1259,14093884491596093440062),(1260,1139529467276443796),(1261,118761014739080),(1262,3416373),(1263,1535760461839237140),(1264,1148557009912316094),(1265,135254427451527),(1266,118761551667347),(1267,9445881522749001416894),(1268,38388006967746293205270608),(1269,29319845709414273399390228),(1270,3514709),(1271,140754200355032),(1272,1153058410314768553),(1273,101166412488840),(1274,3449209),(1275,8633945523490613641361),(1276,21542936680),(1277,1720444883154198590),(1278,15680241429891399680048),(1279,1652879341253935148),(1280,123314603042287727034376258),(1281,9335052421375286984858),(1282,1531270607113969684),(1283,1148554808674230456),(1284,18777597050402363529304283675741339692),(1285,1126021967399051411),(1286,1720506457818644542),(1287,1715904446934171684),(1288,563017031751532604),(1289,1391681012522254396),(1290,1445688469291941908),(1291,1148555356550946997),(1292,1396185707835703334),(1293,9482747966750613733440),(1294,4686035995257544867872),(1295,125909249728676),(1296,1387154318989631508),(1297,13540387581146570522690),(1298,2271904730338006202848682145497134),(1299,9445881522749001547998),(1300,37783433305411993916112928),(1301,3911007013090755969028),(1302,9298212981371668365508),(1303,169328817643556),(1304,262473514794756239832709087236),(1305,2072795),(1306,9408947493956987961534),(1307,1139536614974398660),(1308,1441221704109391904),(1309,1139536614974398628),(1310,9335160511064274591891),(1311,108210298332288151586324518),(1312,170428463489062),(1313,1711437685778645084),(1314,1396185707835727910),(1315,1531278304836354068),(1316,5132058759699407531524040141357188),(1317,1711437685778513980),(1318,29319919527907518889558048),(1319,11474370266987869290534),(1320,19647332235247982129446932),(1321,140754200477909),(1322,1148555905367113890),(1323,37783433354935644885319712),(1324,9408979023553500029150),(1325,63478344906699133715569547204308222012),(1326,9445786914167316676770),(1327,972894631594926228),(1328,12987016787982039646225),(1329,567044848352607465658708041748),(1330,14020088513049064480837),(1331,1441249191900200992),(1332,1531305793096949828),(1333,238048428572710),(1334,8634116660276118233255),(1335,63474551769304308966083993069517905969),(1336,990895284665188492),(1337,169330495365156),(1338,1121502422503948340),(1339,1711498158918287452),(1340,125909249327173),(1341,114860497212369227316109332),(1342,15200680126069894455316),(1343,13134635782615975370820),(1344,12987070831177568526368),(1345,864795044452089920),(1346,15385147558010427047996),(1347,3023201),(1348,279807093712985204192258031633),(1349,1040453574210109572),(1350,140202498285778),(1351,17114562779),(1352,1139545960823087251),(1353,102770058244436240212721684),(1354,936845489248239752),(1355,1387155418031472676),(1356,945888953394666210917825888276),(1357,139654017376430),(1358,8707709976289488437393),(1359,1126004373065261234),(1360,1139536614974136484),(1361,1720444882952634419),(1362,7822234720708013883476),(1363,7121298997547969544253),(1364,1153060609606910157),(1365,1585389670891225120),(1366,7121298999747529801873),(1367,9445881522749001547966),(1368,972894631594008597),(1369,135255031529685),(1370,16711925973),(1371,106389641590200916993515552),(1372,136904701649080),(1373,544988885588344880),(1374,1261037034869424133),(1375,135254427451487),(1376,990895282853150867),(1377,7674638263316085088398),(1378,1148553160883421371),(1379,1445708812874547232),(1380,990912327162527892),(1381,999887088206897294),(1382,14020088513050473963612),(1383,14020088513050473570349),(1384,314474553079800153585719427120),(1385,32038969451243321323520021),(1386,140754200355041),(1387,123709823778976),(1388,125909249663140),(1389,140204243091666),(1390,1441240395807178812),(1391,13134568226422339821604),(1392,12986944727638081798161),(1393,14093884496544566927454),(1394,3137895),(1395,1121523316177813670),(1396,8117414164280642797713),(1397,127008694296792),(1398,135254427353235),(1399,869298644079460476),(1400,1053948428361777314),(1401,9445881521099733999809),(1402,881501563393400308432514744324),(1403,828761847171096613),(1404,77379886400860857776226449),(1405,314470321470415540720478142508),(1406,13208422760010325221446),(1407,9445746396616225038496),(1408,1153045214162190496),(1409,9445746394416664912032),(1410,1153045214363582624),(1411,14020088513050473963580),(1412,136904701575352),(1413,1720444884026663003),(1414,4686036011203080978492),(1415,25703686248),(1416,972891882009985093),(1417,4686036011203080994878),(1418,1035944471051493460),(1419,1108012517093875847),(1420,990910679572709523),(1421,1153060606586691772),(1422,1022420481855627428),(1423,815249400095998013),(1424,1108012517094137991),(1425,1071983720075411622),(1426,123709756735686),(1427,140202833805510),(1428,15503999142),(1429,25569468520),(1430,936845490254913671),(1431,1031425481885761669),(1432,13208364209916567396390),(1433,1040450275138142343),(1434,23958855784),(1435,111225861386506744800010288),(1436,9408965512753543889007),(1437,170428396429350),(1438,520012606274994458467547663709656362762320),(1439,1071978770998018193),(1440,1148554810687684801),(1441,9335106449725394895010),(1442,9076838540037124833391),(1443,140754200305848),(1444,633902378211967181993612247202),(1445,111225344864159682825683021),(1446,138005219836102),(1447,140204444418241),(1448,14094316844858177626215),(1449,1657386792460812336),(1450,97866870849683),(1451,1711437685778645052),(1452,1482899),(1453,9150454357554480742416),(1454,108210298305266000442286118),(1455,38388006895683750760792096),(1456,4685909893919564873760),(1457,123314529255310332684501058),(1458,1531277205727518788),(1459,12987079838376621940768),(1460,1139548160517701693),(1461,1026940575633997924),(1462,12544200348019940556805),(1463,130307430523052),(1464,314466089898014508338383159316),(1465,37480611392548597437677612),(1466,999903581619495047),(1467,1139529467276443844),(1468,17114833089),(1469,105563921317904),(1470,1148557009039884481),(1471,14765695157),(1472,10330555025432120655880),(1473,9445872513899875115196),(1474,140202229776591),(1475,1139529467276443853),(1476,107598567378292548068548676),(1477,981897982156210240),(1478,7674638256168252801157),(1479,1720545490481061935),(1480,1144034165945630846),(1481,936845490254913669),(1482,13577871053491706593360),(1483,1153061705292939440),(1484,70730204146703035830247557),(1485,6494033124651959435400),(1486,6494033124651959386247),(1487,12987016787981905797152),(1488,1657386792460812368),(1489,140202632503494),(1490,16510599381),(1491,3137817),(1492,130307430326444),(1493,12987070831176964505632),(1494,208924121587772),(1495,14020097521898996146236),(1496,14314961665113761153068),(1497,1032479775865302696979031826468),(1498,990910679573217301),(1499,208915598762076),(1500,1892565),(1501,14497210566),(1502,1711436584052031547),(1503,1148555359906676926),(1504,9150521906049252991096),(1505,9408965512754617893057),(1506,1720444884831576111),(1507,127008962543780),(1508,1720444882952527919),(1509,314468809833471633322033012780),(1510,74960485212607560323203220),(1511,307042983687519092713074475052),(1512,307042983687532610109160570929),(1513,277330608654923736974124138512),(1514,15503966421),(1515,46184589205525),(1516,1603340298196131876),(1517,1139542110049312935),(1518,114859759342597481028755488),(1519,1711436584052072507),(1520,56494725384532895667521608062429839364),(1521,122608432431168),(1522,886461786031288140784654999584),(1523,1261054627055542277),(1524,15385147574503101579341),(1525,37783396483986938831609892),(1526,841831266974935055394060533764),(1527,886471457437845056170932953120),(1528,66522601127944),(1529,18777495598732707710884520403124232238),(1530,138553431408764),(1531,13134568226422474448964),(1532,1513271053555212304),(1533,13134550210374026240036),(1534,14765695124),(1535,77380587498732848476881044),(1536,210015244607582),(1537,14093884498193834369118),(1538,8117382613242311696448),(1539,1157494381789184064),(1540,51132391530517),(1541,18858582120),(1542,129204764352612),(1543,120960574849172),(1544,115465402853049207104331808),(1545,11806488233050628382752),(1546,940942028867007175288410374204),(1547,108312969494662),(1548,1058426186512851076),(1549,1153058410315129045),(1550,4990054659606517814020899683115112),(1551,544988885588361264),(1552,14497136735),(1553,13134824933800324931652),(1554,21104030014093391959346481739516624959),(1555,14496292935),(1556,14093884496543492988990),(1557,1603340298196131908),(1558,1720444884026376251),(1559,76473266007791356970631330),(1560,1585320401255948368),(1561,24093073512),(1562,66800826171964430826479758),(1563,8634058123378378948740),(1564,13577312602188096593959),(1565,15053047628335000698926),(1566,12064648055249806393410),(1567,1837537923575791694),(1568,135254830129350),(1569,1531274456948449348),(1570,1139547059999326328),(1571,1053966022494265479),(1572,1117011468535513208),(1573,127008090226824),(1574,792726454291169289),(1575,77380661402830224773333190),(1576,1387141674538803236),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,1576329145188327502),(1580,122609774608468),(1581,136903963353236),(1582,1139532209276231701),(1583,1153060607593439420),(1584,122609238278208),(1585,61151911480016112704235382378468868142),(1586,111225787599528250737033264),(1587,38388006967746290856239157),(1588,12986944723789791100945),(1589,103366442524835),(1590,1108012516825940134),(1591,869295895300309140),(1592,119860593524848),(1593,67798091991572551582523688412303081520),(1594,972891882479747205),(1595,118761216065669),(1596,1711436585126035547),(1597,9372022468515938549896),(1598,135254427451599),(1599,972891332254245000),(1600,8412688191692588777604),(1601,8412688191693260423366),(1602,2535581007550171788193751384850464),(1603,29319919527918515347783700),(1604,131407076245695),(1605,972890232742617221),(1606,38387305919409498479976514),(1607,14093884496543895789647),(1608,7748821341412801958706914821677089),(1609,7674638264415596716172),(1610,6493974569610130817159),(1611,139654017458350),(1612,1842000837849948164),(1613,544988887534764064),(1614,544988887400448032),(1615,941318849084227616),(1616,121510330744944),(1617,15385134050510751096882),(1618,6287809451552621450102222394589188),(1619,33853944789819434383802372),(1620,135254830104711),(1621,1396172513696170031),(1622,108210888628098510292271182),(1623,13208337187768711651407),(1624,14093884491595489370191),(1625,1441187618913361937),(1626,140202431152326),(1627,123709354016928),(1628,1531279404817883141),(1629,1067471872701530248),(1630,28253823080),(1631,4464580493531580956704),(1632,1531292598890307652),(1633,14020088513050138124341),(1634,9445746397715736682656),(1635,1153045214162182304),(1636,314474553079800153585719410768),(1637,140204444491960),(1638,66800826099900788803485832),(1639,500916249433740747871160036878566971506754),(1640,15680241429891399876688),(1641,1643872141999194156),(1642,125355600846953),(1643,855780147206504593),(1644,9335174032858675683512),(1645,111225344855152483302244369),(1646,14496620639),(1647,108864805601361),(1648,126455112474729),(1649,9335178527112722612397),(1650,61151627840759837748313717404443615249),(1651,129757876101284),(1652,135254427476166),(1653,99517077823622),(1654,135255904018661),(1655,136905171460325),(1656,219908701585491),(1657,136904701509828),(1658,1013428677710069965),(1659,122060287320199),(1660,77380661348778230601416866),(1661,15385147558008279416877),(1662,127008694272147),(1663,4686036011203349512284),(1664,1031448024491663570),(1665,1616862093402554430),(1666,13134590746619634556964),(1667,572025880273862718),(1668,17114652897),(1669,1531276106215890964),(1670,3969686470582679748221268326546125840978395172),(1671,1387155418501308469),(1672,544986138151632964),(1673,1585320401457225760),(1674,972894630789054597),(1675,3088695),(1676,15906668685),(1677,169328817643540),(1678,990910679573217413),(1679,12987016787981436035104),(1680,1697926884815781926),(1681,544968543817842724),(1682,459403448962834436),(1683,1387177410411634741),(1684,4686036006802551218229),(1685,140754200043689),(1686,14497210503),(1687,120960776315013),(1688,12876304794493026664514),(1689,25692072022796618007199776),(1690,125908377297060),(1691,762596756308669996208478093321),(1692,1148557009912447198),(1693,8302034753247350358161),(1694,93090977756411752675164204),(1695,140203236540623),(1696,421971239011997594219998423206643347464245),(1697,111225344864161882050388047),(1698,1013430876934627488),(1699,15973802210),(1700,113945944521174806136946767),(1701,127008760995975),(1702,13503521126143398363185),(1703,127008090243270),(1704,1925351),(1705,1153060608667254977),(1706,140754468823228),(1707,15369674900),(1708,15772459221),(1709,1153045214564942040),(1710,9445746396616225063119),(1711,77380661420849021262217422),(1712,77380661420850670529659086),(1713,5192928283521914412885349911691424),(1714,15772328036),(1715,169334790332452),(1716,6896281737547621379734303440125972),(1717,14093884498193834369086),(1718,16980287693),(1719,1585329197751713809),(1720,102767402561860751554420756),(1721,140203504967870),(1722,1153060609606910145),(1723,1441205211435089968),(1724,20771479616327491572077834781940203566),(1725,1315079681447600149),(1726,13134550210374361653293),(1727,1720444884026400827),(1728,140204511707326),(1729,17114685630),(1730,4464580493531446640657),(1731,15089936610131060293671),(1732,139103993340085),(1733,1013431976714698912),(1734,14020088513050138288205),(1735,14020088513050473832525),(1736,111225861386504545172578352),(1737,139103993339956),(1738,2292174757820739162940200808988716),(1739,1139539912635981857),(1740,1711436585126060123),(1741,1711436585125765173),(1742,18777495616067495222851165422361100332),(1743,9335110970908885884973),(1744,4766844150075025527000738059370559),(1745,140204713009377),(1746,2150158270771006118243477641109550),(1747,14094370888053907398750),(1748,129199059484735),(1749,1148547112696258682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720617,get4 s2720617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36b613781e5058d 0x2354432813b09e9 0xbec013830114e6 0x32ac515809d07ea) (w 0x14942d0859f0bda 0x212c44c85330a5e 0x25b43dc86770db6 0xd8c47885d30f5e)) (q (w 0x23846d68dab9b56 0x21f455988b71aa2 0x208c24985c90c92 0x1bfc499890d11f2) (w 0x231c2e987b90f5a 0xd8c47888ed06ba 0x6542c9435d9b52 0x26d26d7c5991b53))) (q (q (w 0x219445b8129013e 0x23546068d5909e2 0x14cc2978c0d8a3e 0xd8c47888ed1096) (w 0x167411b85029ab3 0x24cc3ba856115c6 0xd8c47885d70f5a 0x35646a888e111da)) (q (w 0x172432186349b63 0x186a6d9c5310a6a 0x36c447c4db58522 0xa74392887d1b66) (w 0x11145b44db191ea 0x14d407f84b70592 0x36c447a835d0a5e 0x1edc3ad87b90dfe)))) (q (q (q (w 0x24cc4eb82d696d3 0x23c447685d70f5a 0xadc6d94db786c6 0x21f46db8db391f2) (w 0xd8c47885d716d2 0x2da66ac8db111ea 0x2da2447c0ff111d 0x175c3d689331b4e)) (q (w 0x369e1b188f111da 0xa746d38d8111f1 0x21f26c0c5310a6a 0x21f26d3c0ff056e) (w 0x2dfc432888f183a 0x22dc22283dd0836 0x360c6d38a81096e 0x360458988f90b92))) (q (q (w 0x1ee43db86ff0eb6 0x23c45b4835d0bae 0x364a1aecd5906c6 0x1d1422b4b69813e) (w 0x25823a2c3730dbe 0xddc1b9859b058a 0x173c3da879d06de 0x7940ef86b4983b)) (q (w 0x1ae42b38d91185a 0x307422b87410e66 0x24cc47688990a4a 0x342c3da879d0f5a) (w 0xd742e787af12da 0x21941b188f116d2 0x1d0646388f51b12 0x367c2b38bed1249))))) (q (q (q (q (w 0x2a5c3de8629004e 0x36242d3859f10ca 0xa943a083f307f2 0x2da447688990a4a) (w 0x1ebc4b687b90cee 0x23e42e787ad1266 0x23c446388f51b46 0x193c6ba474186c6)) (q (w 0x14d43a08c1d90fa 0x1d0646388f50a5e 0x362443282051a6d 0xa9416487df1b3e) (w 0x19dc37f88ed1132 0x1ee43498b69016e 0xd8c47888f90b9e 0x14bc29a8741183a))) (q (q (w 0x1d0646388f51b46 0x294379804b1929 0x3e407d87f501aa 0x238206ac84b0122) (w 0x16fc4fa85cb0232 0x219416482210df2 0x26406a87bf054a 0x574200826310fa)) (q (w 0x10641ee861b0c9e 0x1d0445b846b05b2 0x14bc29a8da311f2 0x23b41b188f10a66) (w 0x270a06ac8c711ea 0x2e4c60c415d83be 0x15c5ac81050116 0x186c22284bb0766)))) (q (q (q (w 0x14bc29a8ce50fea 0x1edc3ad884b0122 0xb2413187b50f3a 0x175c3dc86ff0e4a) (w 0x3fc476836311e2 0x81469b80b68443 0x8843ef8865013e 0x3fc39282cd03ca)) (q (w 0x19dc34986ff1132 0x23c447685d70f72 0x34c077422186c6 0x1bcc033804b0106) (w 0x8ec5ac861b1216 0x212c048852f0a6a 0xb66148835d08fe 0xd7444c85250305))) (q (q (w 0x14cc29784f488d7 0x164c1ce89568de7 0x235417e84e308d6 0x4a417d80270de6) (w 0x27c4da8d0b07f2 0x12bc3fa82d910ca 0x149407c80fd0962 0x1ebc4b6835d1132)) (q (w 0x23b42eb87b50f3a 0x88443e836311e2 0x1fd2379c8f501aa 0x12ec1e0810705b2) (w 0x14d4577861b088a 0x23b447a852f0312 0x6c2358db285b3 0x219404f89b5016e)))))) (q (q (q (q (q (w 0x21f43798d1f05b2 0x1ee434988f50442 0x3542eb87b70eb6 0x886476836311e2) (w 0x196416cc5c91749 0x1c9416482631aaa 0x12ac1ae847f057e 0x22dc48383631b2e)) (q (w 0x175c3dc86ff0442 0x23c4297853501aa 0x14bc60688f506c6 0x23b41b188f10a66) (w 0xbec4cd40d59096 0x10bc6cc8c430a72 0x14cc297818b0312 0x23b406a835d1096))) (q (q (w 0x62e35686a28313 0x14fc303836f0b25 0x1ed43ce87af123e 0x8845678bca8443) (w 0x36ac45b446b8c4a 0x35ac47c85c91566 0x24cc6d68d5111c2 0x17443dc87ad0dfe)) (q (w 0x3541ae847f0e4a 0x231c1b188f111da 0x1d246c786dc8de7 0xa743148567090a) (w 0x14940c4828905ba 0x23b41ae80911132 0x3542f4884b0476 0x111406888d48df3)))) (q (q (q (w 0xb741318b0d160e 0x23c44768091053a 0x1ebc48f80f906c6 0x23823a0c0d50bd2) (w 0x1fd66b58ab30b96 0x11fc37c88b70e82 0x212c11d80f906ba 0x24cc3d7891f12da)) (q (w 0x1bcc43e85d10f5a 0x23c447680d5118e 0x1924411474186c6 0x1bcc43e874111f2) (w 0x36344e146f3918e 0x6244d581df0b1a 0x23c417688990a4a 0x1d0606a88ed06c6))) (q (q (w 0x172c3a08ab3116d 0x18a46b5856711c2 0xd7423f8c130e4a 0x1d0606a85e911da) (w 0x1be6463810f0df1 0xb741318b071ac9 0x23b4048829d021e 0x1ebc48f80d50bd2)) (q (w 0x22dc3fa884b0476 0x24cc3a0887d0df2 0x1eb437f896d123e 0x11fc2e887b90f5e) (w 0x23c447680d506ba 0x1be637988c706c6 0x22dc3a88189090d 0x2acc13381df0d6e))))) (q (q (q (q (w 0x247c16482cd1b5a 0x1ee43d786ff12da 0x192414e887d0ba2 0x23e42e488231ae6) (w 0x11fc29286f30df2 0x23c447680d506ba 0x13220c4c8c706c6 0x292c2228487883e)) (q (w 0x11fc15f826d0caa 0x2194463860106ba 0x1ebc48f861f0312 0xd8c47880d50ba2) (w 0x18145b681308de7 0x199c6a4869b0a72 0x23b429282ab1b42 0x1ebc4b680d50bd2))) (q (q (w 0x62e0c5814a8df3 0x29043148d6b0ad2 0x27c13882690df2 0x17a4292891914e6) (w 0x24cc3dc86770db6 0x23b406a85d10f5a 0x86237cc36311e2 0x1d0606a860b1562)) (q (w 0x1bca1dcc3b90b25 0x1be2379c8c70212 0x231c379887d022a 0xee2379c18910ca) (w 0x23b406a835d0c4a 0x45426387f50766 0x1d04136887d08da 0x22dc20c83dd040a)))) (q (q (q (w 0x247c499879d0de6 0x1ebc3d687b50cee 0x11fc2f485d10f72 0x23c447680d506ba) (w 0x62443288c706c6 0xd8c4fc88f08773 0xb2405987be8de7 0xa7443e826d0de6)) (q (w 0x23e44118d730c92 0x231c0c488650772 0x6261b188f101aa 0x21f411d828905bd) (w 0x212c048829d0e4a 0x354300861f0ca6 0xb5a048c3630956 0x24cc04882d79ad6))) (q (q (w 0x3540c485d70f5a 0x2461b188f111da 0x18cc31e82b70cb5 0x14d404888f90b92) (w 0x18041ae847f0a62 0xd8c06a81890956 0xa9c15086b48123 0x1204241846a8543)) (q (w 0xd7444c85250bd2 0x1ebc48f88ed01aa 0xee45df88f88773 0x11fc2988535053a) (w 0x23c40c485d706ba 0xee6048886506c6 0xee43d6893305ad 0x23c447680d50bae))))))) (q (q (q (q (q (q (w 0x17245e142d786c6 0x223c43e82d711f2 0x1bfc04888650772 0x14d40c485d70f72) (w 0x3541ae847f0a62 0x14bc606836311e2 0x23c4476884b0a66 0x2bf4494409186c6)) (q (w 0x6262f8892881ab 0xb5e32784731aa5 0x2b8c1aec59d0a05 0x114457043638ac2) (w 0x11ae68f89c28773 0x14960dc81c10a05 0x1662297c3b3067d 0x1f7a298c39d072a))) (q (q (w 0x19044f3453381f6 0x1bce1cd89828a6b 0x1d5a37cc6830091 0x1bbc15645158a2a) (w 0x186c2f38626855b 0x1c962f686088ddf 0x18a23a0c59311d5 0x113c60247df854a)) (q (w 0x1c0a3fac445106a 0x2f4076482386e6 0x212e302821c81db 0x9d4432c17b0dd1) (w 0x226607f875690fb 0x22de135812b0439 0x1442463c3cf18e1 0x99c39248d5941a)))) (q (q (q (w 0x23b612887a491c3 0x23c6296852b0f49 0xe6e1c9839b0b25 0x10a47ac5690c59) (w 0x93431548f980ce 0x9a462849078be2 0xfcc41183f49337 0x6fe0df80649047)) (q (w 0x13ba4fcc5a10c0d 0x154c0a14a0d8b66 0xac604882b08287 0x250a0c6c0910319) (w 0x24452e49438122 0xa16048828494bb 0x28b2149c0910525 0x2445784a2d8122))) (q (q (w 0x2ace0488af89563 0x2d22570c0911685 0x2440054af18122 0x22b604888ac8017) (w 0x424fbc09113ed 0x24400a40118122 0x2be60488b98802b 0x9f25a1c091186d)) (q (w 0x24467c427d8122 0x95e04882569693 0x26ca490c0911241 0x2443f349b38122) (w 0x2da60488c468fcf 0x29b25b6c091185d 0x82447640918122 0x29b65db88f291db))))) (q (q (q (q (w 0x94518c0011461 0x2f0e005879e9733 0x1832602c2a30d69 0x199c5d84af795ee) (w 0xe340d6855a9763 0x1d9a0d6c0e50c36 0x17d40d6438d802a 0x443c741ad852e)) (q (w 0x21fa606c00b002a 0x41c5bd4c19820e 0x307632488c896f7 0x2f0e00a80111785) (w 0x30be4a189b305b9 0x1d7261bc1db12c9 0xd0a623c00b002a 0xaec0c64c5180ae))) (q (q (w 0x34de02c803899f3 0x85a6a8c26d0c19 0x441c64d538b42 0x9ac35a438d8016) (w 0x27c4354d5584ca 0x359604f885c9ab3 0x219a6b9c4d309d1 0x1742ad4d75813e)) (q (w 0x3606072861b00b6 0x1f126c1c0bb0f01 0xc041fa4d8984c6 0x363e13387c49b1b) (w 0x6326c8c06b0105 0x37c02d8d93817a 0x14ba6cbc28501ca 0x14be05b84b9008a)))) (q (q (q (w 0x2e2a319c3a90c65 0x1bc0214d9f88ce 0x68c30e4da1829a 0x368e09484e68347) (w 0x311a6d3c37f0681 0x9ac4924c478022 0x77c4d54dab804e 0x2f46174dad8546)) (q (w 0x18a6d8c0df185f 0x36c16e838b03fa 0x18e61789431b62 0x5ba130c2610319) (w 0x9ee09d827b1366 0x19aa1c5c1f71285 0x15a43144c2f813a 0x18a46a682c69b63))) (q (q (w 0x36de5e282c69b67 0x4c26dcc5690b29 0x36f610c8dbb832e 0x143a5a9cb5311d5) (w 0xbec1a04dbf9536 0x13dc17880389b83 0x370e543859885e3 0x2ce26e2c19b1761)) (q (w 0x75c0794b3988fe 0x256631f89589b8f 0x2c1a6e4c1371541 0x2724031493b9276) (w 0x1eaa031c2891216 0x295450b490b88c2 0x11c33149c9831a 0x31e0638072942f)))))) (q (q (q (q (q (w 0x2a126e5c08b0ff1 0x12c5ce4a8585f6 0x2bf62b08afc973b 0x2b326e6c5530319) (w 0xa4c4e44a7f94fe 0x373e1c2855c9393 0x16526e8c6ff0f45 0x74c6164dd38322)) (q (w 0x2e726eac5f10412 0x191c4744b9d83f2 0x5242814dd790f2 0x14fc6bc4dd98aca) (w 0x118423880149af3 0x377622283529bb7 0x215238fc2b70e3d 0x6f43144ddf8522))) (q (q (w 0x166c1cb85949bc3 0x17e02f80389bc7 0x18f26f2c01d07e9 0x11146ad4de78afe) (w 0x37ae2398d5a9bd3 0x15f2485c4711215 0xa9c6db4ded8276 0x37be10982449b6f)) (q (w 0x330a6dcc1df1b71 0x1f3431482c70b1a 0x277433b89330dee 0x18f26f8c2190d8a) (w 0x13da6f9c0f503ae 0x1eaa6fac13d0622 0x258c3cd4df7879e 0x258e2d684f28f37)))) (q (q (q (w 0x2cc2544c1011511 0x7140ab4d039a06 0x37e62b389c2838b 0x37ee229844b1385) (w 0x12ea6fec4df07e9 0x1cf26ffc0fd0782 0x25bc25a473d8572 0x126c6ad496f87e6)) (q (w 0x42424d8d629c03 0x48c0b3449b8856 0x9045a34d638242 0x2b9657289d6968f) (w 0xfd2701c3c10b31 0x25b410d8823004e 0x7a41664e0593ba 0x1b40454e078202))) (q (q (w 0x86c13581309c13 0x7cc0c64e0b8432 0x259c7034e0d83f2 0xfca4b3c3c10202) (w 0x2a5a3a2c3f50e8a 0x36ae04f82191b56 0x219613a82ab10c9 0x7a466d4e0f832e)) (q (w 0x301614f8c049c23 0xc12709c26301c9 0x283430a4e158e0a 0x21f2506c5510612) (w 0x38661268e17832e 0x25a39bc7370da5 0x2a1c25c4e1b8b62 0x11ec6cf4a878b26))))) (q (q (q (q (w 0x29741c582e09b3f 0x11341f9438b820e 0xa3e14782b09c3b 0x279a158c2911299) (w 0x18d62fa8635075a 0xb8a4a6cc2f1069 0x1bc0c649e79286 0x13bc0a184f29c3f)) (q (w 0x232428f88c08287 0xc4409e8bc69c43 0x1dd449983629c47 0x208e000882286c7) (w 0x36ee5398dbb1231 0x14744684e258d36 0xc2451b4e2791ae 0x2a8e4d28aa2946f))) (q (q (w 0x144267cc2b919f1 0x11cc4d34e29828e 0x38ae1e58084934f 0x3412557c581155d) (w 0xed425c49139226 0x35761e48d5c9c5b 0x23404281c903fd 0x7fe1db84b88393)) (q (w 0x37e2717c6691aa9 0x17e46e64df98ad2 0x2aa62a88aa89b9b 0x270a718c3710ffd) (w 0xdfc3dd4e33840e 0x18646e6861c9c6b 0x18d45574dcd850a 0x185671a8614955f)))) (q (q (q (w 0x68e2a981a31541 0x3552550c6250b31 0x11cc6e64e3583be 0x28262b18a089c6f) (w 0x11ec1e8805d071d 0x294271cc5510612 0x25fc10c4aa39546 0x2baa4bfc205054a)) (q (w 0x12745d14aeb883e 0x33b62e58cec9747 0x2bca604c3731811 0x42465b4af38c92) (w 0xa561778294996f 0x1c0a59bc51d166d 0x14642ec470385d6 0x31b62e58c6c8bb3))) (q (q (w 0x31a13dc23b04f5 0x8ec031400d801a 0x31e2938d7880c7 0x28222edc5270bb5) (w 0x5245ae4a098a52 0x35e61548dd496bb 0x3432489c5191225 0xa545f04bd997b2)) (q (w 0x271614b89c497c3 0x18a5cec1051739 0x191424d4063820e 0x2b563258ad48937) (w 0x14243ed85a514d5 0x1662284c56113ae 0x16cc30d4a6b9c62 0x37560cd85949a1b)))))))) (q (q (q (q (q (q (q (w 0x38c61e783c90015 0x2cfa4cccb831331 0x3c25c1c4a90af2 0x2a8c1644e3b817e) (w 0x38f618883429547 0x4041e08ac71c0d 0x12a415d8de6958f 0x38ae0368e2a9bcf)) (q (w 0x15a44d64e3f80b6 0x2e0e1908b829c83 0xa942b785a91955 0x14ac0e986288b53) (w 0x1ada0e9c52d0a52 0x18b2721c1e503be 0x146c4744e45854a 0x2c17c4e4791ba))) (q (q (w 0x389a724c011002a 0x16cc30c4e27907e 0x219c28e88609c97 0x230c28e88c89c9b) (w 0x1ee433b89b89c9f 0x394e2468c709ca3 0x39061508e410d69 0x22dc10e812d022d)) (q (w 0x118c23a8c46822f 0x370e6e184b89cab 0x276605283e113b1 0x22b272bc033080d) (w 0x2da72cc2e303ea 0x27dc0444c0b9816 0xb2471a82cc9cb7 0x39272ec2a11c6b)))) (q (q (q (w 0x3d272fc0590156 0x398e24c8e6180da 0xb3c05b81db1899 0x39960f282a0989b) (w 0x95a733cce50fd5 0x204a734c5b3024e 0x45a6dfc5b31b7e 0x399416741179aaa)) (q (w 0x742744e658592 0x39940b88d549cd7 0x7746bb4e5d9cba 0x39be02588f89cdb) (w 0xd1a738c2070431 0x39d61868e7387aa 0x2b0273bc0a50f3d 0x6441674ac1814a))) (q (q (w 0x3ca73cc26b043a 0x7944bf4e7b9b26 0x10944ba497f84d6 0x4400a82f292eb) (w 0xc4e18b831306d2 0x250a18bc0ff0f89 0xb4e08882d31586 0x6326c4c29d1b11)) (q (w 0x2f0a73eca9f0aae 0x21223ac46308ea 0x365a018c031005e 0x7a43f04d97820a) (w 0x3a0603380849cff 0x213261dc6b71875 0xae40e74e838476 0xa2c11d8226839f))))) (q (q (q (q (w 0x37b215cc121024a 0xc0a6f6c28b0476 0xf3c26243038e12 0x3a161b482f68e13) (w 0x1ad2020c04101e9 0x11c3354e878552 0x6ae0d5855a9d13 0x20126efc2971bbd)) (q (w 0x7946024e8b98d6 0x1d72746c2cf0592 0x2cb60828b93165a 0x15ca22ccd3108b1) (w 0x167c15a86270382 0x34c60e58b3e8ae7 0x3a3e1e883cb188d 0x3a461e883cb1721))) (q (q (w 0x1d0629385290e81 0x3a4e3708d551d19 0x382274ac09b0cd5 0x1543c34e098796) (w 0x4b47354e97809e 0x742764e6b957a 0x147443f4e998036 0xdec2774e9b90f2)) (q (w 0x49c50f4e9d86fe 0x147c43b4e9f8242 0xa943e24ea190fe 0x3a96087883a9d47) (w 0x2cda753c191166d 0x44c69d4ea983ca 0x34d669a8d009a77 0x36e2729c4971ca5)))) (q (q (q (w 0x5c60b881df14d6 0x2dca535c1fd1559 0x16bc5904aad9afa 0xe1430d4b218b72) (w 0x3ab633386ba9d57 0xa944294eaf83de 0x17c4154862a9d63 0x124c20f840c9d67)) (q (w 0x3ade210834c9d6b 0x1f1a38dc71b0e59 0x330c43d497392e6 0x28841f94eb990c6) (w 0x17a41028df09443 0x2b3c0958a0e9be3 0x5246814a0f84e2 0x16c454f4d038556))) (q (q (w 0x16b45164ebb8b56 0x200e32088029d7b 0x2fda6adc45f1ab5 0x17245794ebf966a) (w 0xaf60ea82bc95e7 0x3b0609281270b7d 0x124420f831f0819 0x3b1620f8cc69d87)) (q (w 0x2902763c5b90a2d 0x16e42064d179a2e 0x29624b1c4f312c6 0x122c6ad4a598b92) (w 0x3ad62e48eb49d93 0x107c765c4951bd5 0x16ac5a64ecd8c9e 0x120c2b3862c969b)))))) (q (q (q (q (q (w 0x2dc00e83f89d9f 0x25b43af8693013a 0x2f7c3584ed18eaa 0x124c29a4ed397ba) (w 0x32e45f645358b92 0x186c2fa86589dab 0xbc0b44ed78c3a 0x312017c13d09e6)) (q (w 0xa52062c5f904fe 0x2dc1fc83f3003a 0x7740ef8bd284ff 0x273e05689ce9db3) (w 0x10324a5c94b171d 0x103276dc5b10b7a 0x1e0276ec2f505ee 0x3b7e14e82a50a6a))) (q (q (w 0x32f43e38b351829 0x30561848cd4966b 0x32f635b878d0a9d 0x164a5a5c3bb1695) (w 0x11fc4c14ee19412 0x348e1368d229dc7 0x3b9609181270a25 0x3ba62e58ee7864a)) (q (w 0x3bae251849d1785 0x64418e870f0d61 0x3bb66828b370736 0x2c8e09381231645) (w 0x13cc27889551b9d 0x373e093812102fe 0x2abe2e0863f155d 0x3c00480130eb9)))) (q (q (q (w 0x3bc61ee8ec09ddf 0x18a2220c3d30881 0x3bc2779c5e9161e 0x124c52c4ef58bea) (w 0x2c8e1928b2294b3 0x24009831f1491 0x12941b44ef7801e 0x3bd62e48ef49df3)) (q (w 0x3bee09381211475 0xc7c77b83e306d1 0xc7c5dd4ef79df6 0x33e23880ce9dfb) (w 0x11ec30d85511119 0xeac1d78a34911b 0x28d607a83ab8b92 0x3be277fc6ed04e9))) (q (q (w 0xf241b44ef9893e 0x1324266845d08d2 0xda42348afe9e03 0x19247808497091a) (w 0x20141458e8a892f 0x3c06587898295ff 0x3c0e131826d1d15 0x1574093812115b1)) (q (w 0x8fc3ae4ad989e2 0x3c1600780090026 0x49c090817f15b1 0x3c1e35e81ea95b3) (w 0xaa46164f098d5a 0x3c3615580c69e17 0xc7c77ccef9081d 0x1e7a787c41b1ada))))) (q (q (q (q (w 0x186c1318aef0f7e 0x147404c855b0cb2 0x1e3c5fe80d10f76 0xda459184630bee) (w 0x35b477a8f0f0b0e 0x1804255818502fe 0x3c0098009114a 0x20944078c8c95df)) (q (w 0x323607e81ea9647 0x2fbc35e859901fe 0x14f42ed86ad076a 0x2444412880f1dda) (w 0x1e743db875b0f5e 0x14942f885ef0f6a 0x189c2ce850113ae 0x1eb42b087751266))) (q (q (w 0x3872292c51d0b9e 0x1c3c3898719185e 0x3bec1b48391063a 0x17bc2808525103a) (w 0x203c313859d0b3e 0x1dd43d7896d104a 0x14742e787ad1266 0x333a292ca330ac2)) (q (w 0x5c1e080fd1a3e 0x3bec1b4831f167e 0x3c0048013103a 0x2c8a70ec601101e) (w 0x120c70e872b1696 0x28cc292847f0902 0x61441b85830ac2 0x1d6c3d6877509f2)))) (q (q (q (w 0x173c3da879d0f6e 0x30bc68545258a3a 0xc7438687130dba 0x203c4a28b4b0732) (w 0xb944024b23904a 0x4840928099013e 0x12b42268cce85cb 0xe4417283f31a16)) (q (w 0x3b041eb83e306d2 0x203c591881d1df6 0x29e41fa4b238c02 0x49c0908ec107ae) (w 0x14742e787af12da 0x29e629285f50b92 0x202261ecc3d0639 0x3c3e07f8e1d96f2))) (q (q (w 0x134c40e82e514f1 0x203c38c870f195a 0x12e41da8d1f104a 0x2c8c3db875b1e1e) (w 0x1e7429285c90bea 0x25b43d687750f6a 0x111c28e85cf0f5e 0x1ebc4b68b23096e)) (q (w 0x1edc3ad87ad0eea 0x14742e787b50f3a 0x149478785f50b92 0xfd400e804894f3) (w 0x3b043b283d719ca 0x17243da879d12b6 0x1a0c60584450bea 0x1ee4349827f106a))))))) (q (q (q (q (q (q (w 0x347c17287af12da 0x4c00485251e1e 0x173c3db875b001e 0x158c40788250a3a) (w 0x343c504495b94f2 0x1b842b28e791aaa 0x3874412880f0ac6 0x9fc223895b0f3e)) (q (w 0x347c53c856305ca 0x25b43ad85251e1e 0x1edc37f86930cee 0x14742e787b90f5e) (w 0x3c0098009104a 0x159677488208a4b 0x229457788150a4a 0x149600780130012))) (q (q (w 0x484400823b18dd 0x1adc181495b8132 0x1834392844f08a2 0x7943d78025123e) (w 0x1e9c2eb8b35036a 0x256c3b280ff062e 0x24452851f104a 0x20cc29c800f0026)) (q (w 0x3fc6d643038a4a 0x201458f83028e4b 0xc0e04c8121024a 0x13b422282fb181d) (w 0x4c0048763113a 0x1832276c911001e 0x13b410a8b351812 0x27c2eb87af123e)))) (q (q (q (w 0x20cc28f85390606 0x4c00488a50a4a 0x31e2181c099001e 0x2b6440e44ed8892) (w 0xc0e2928303113b 0x180e2d086030f79 0x1ebc4b6891f14f5 0x25b46b8495b8ba6)) (q (w 0x256c29b81210f5e 0x207474f8815089e 0x4c00488a50606 0x174c2928833001e) (w 0x3c0098009114a 0x3a64708867a94f3 0x1a4c488879d016e 0x175c3dc87af0f6a))) (q (q (w 0x147c29c880f01fe 0x1494419830314f2 0x3c0098009114a 0x2bbe0fe816894f7) (w 0x240918121002e 0x2024777800f0026 0x2d8a58fc04514f6 0x37fc25c85930892)) (q (w 0x19ac58f83c10772 0x1d6c412880f016a 0x175c3da879d0f6e 0x147c29288330a72) (w 0x4c00488a514f2 0x15c57740b5801e 0x2d405b80fd002e 0x4842eb87b90d26))))) (q (q (q (q (w 0xc0c53c851f0246 0x3c0098009114a 0x2d653d88091dde 0x1e7c577c2051311) (w 0x15c0fe81650476 0x3a6405b80fd002e 0x1ebc34986771222 0x20242eb80b50f72)) (q (w 0x147c29c8eef14f6 0x1494419830314f2 0x3c0048013114a 0x1f205ac1230242) (w 0x1a4c34480b7003e 0xf0407e859b0f46 0x11402b81db002e 0x4c120816b1ac6))) (q (q (w 0x48c090800f0012 0x24009875d016a 0x15c100407d801e 0x8fc100c16b1ac6) (w 0x4840bf83039002 0x149605a81850246 0x1b3c10e88590c11 0x1e7c04d826d025a)) (q (w 0x1d8403e87650a4a 0x24009860115b2 0x3a6405b4525801e 0x1b2c366876f0d22) (w 0x1b3e04d812d043a 0x1bdc3468c4d1001 0x13cc40a82fb1152 0x484367881d143e)))) (q (q (q (w 0x1b3e04d81270246 0x1e743aa817108d5 0xda439d896d0722 0x2d841eb83e307ea) (w 0x183c15285611d82 0x1e3c6e785dd106e 0xbec77484230b8a 0x287c27884f3102a)) (q (w 0x24009881d1df6 0x203c0938121001e 0x5c605a8833104a 0x3a643b9867715dd) (w 0x2b7c4c4446b8136 0x183e09689dd1222 0x183c346846b016d 0x1b3c132826b02e2))) (q (q (w 0x24009876501fe 0x1f404d8525001e 0x171449f880080fb 0x1f40b8c8050846) (w 0x8f457f407d816a 0x484278446b8426 0x11ac1814525824e 0x614091812102fe)) (q (w 0x14e44194303816a 0x4c29287610606 0x1f429b800f0012 0x2b6429c87608607) (w 0x3c00480131066 0x4840bf820088d7 0x1592100c1850246 0x1dbc3488e6b09a6)))))) (q (q (q (q (q (w 0x8144c486cb0d9a 0x24009876501fe 0x34aa307c09b001e 0x1d7430786cf8c9a) (w 0x1e7c23585250ec2 0x4c03e85370606 0x1f605a800f0012 0x2400986cf0eb9)) (q (w 0x321440a4303801e 0x5c49b83c101fa 0x5ac6b1805703b6 0x20cc2358eef0482) (w 0x3c00480130606 0x149605a81230242 0x283c151829f1455 0x814412880f14ae))) (q (q (w 0x5a402b80168c1f 0x2400981db03d2 0x1b3e0918121001e 0x17a441b85c11de1) (w 0x5643b1860f0bce 0x2004100823f0f3e 0x1d84235883300fa 0x1d9407f80b515b2)) (q (w 0x4c00780090a4a 0x11ac136817088d7 0x14943b280b51066 0x5c600780090026) (w 0xa741528aaf106d 0x1b3c400446b830a 0x27ec2b08c728c1f 0x3582367c825101e)))) (q (q (q (w 0x18fc2fa84a71dfa 0x19ac21186cf106e 0x1bd437d89330f3a 0x2d4407846b1aee) (w 0x3ba43c7860f00fa 0x4c292876502e2 0x159203ec00f0012 0x1f474f87610a32)) (q (w 0x5c60098009001e 0x207477d8ef71df1 0x108c2e2878f0a32 0x20540ac8ee91066) (w 0x80411f879f02e2 0x1f400780090026 0x4c3ae80b5057e 0x2b620b8c00f0012))) (q (q (w 0xce450342018606 0x90428989f31536 0x208440085c309d6 0x202410087610a32) (w 0x4c05a807d02e2 0x49c091800f0012 0x19445a3407d830a 0x3c00480130eba)) (q (w 0x2c0205ac07d1032 0x2a6c7724171821e 0x1f440c81850c8a 0x111470042018b86) (w 0x205404f826d0d92 0x144c60d879f1536 0x2d43b28eef13e2 0x1f440c82010b86))))) (q (q (q (q (w 0x4c0918127030a 0x20ca100c00f0012 0x1f440c820115aa 0x143c03e88190856) (w 0x80609381230b86 0x15842f4893b0b29 0x2062181c5390a32 0x59c40043399996)) (q (w 0xce441b830303b6 0x48c0908f051e06 0x1e3c05a876500fa 0x3c00480130402) (w 0x203c63343039066 0x2d43b282010f1e 0xce600780090026 0x1f3466185e70935))) (q (q (w 0x11ae13689190cee 0x14e42358c1b0ec5 0x20dc32285c10402 0x1d9403e88190672) (w 0x4c0078009016a 0x4c41983030f3e 0x2d644e800f0012 0x2d4100c64b0bc1)) (q (w 0x1d7205ac07d1032 0xce674583038476 0x4246a280cf06d1 0x124c20f8ec107c6) (w 0x17a422288370b92 0x14e4583860d0bce 0x1ebc48f807d1032 0x2405a88a50bae)))) (q (q (q (w 0x121a1b4c00f0026 0x292c22284950212 0xafc30088370caa 0x7a407d82ce88d7) (w 0x111454284f4890f 0xf5406784c70aba 0x121c00b8113083e 0xda440e846b0926)) (q (w 0x1ee43d786ff123e 0x49c090817f0bae 0x180440a807d1032 0x4c00480b5114a) (w 0xa2419c417f801e 0x24109817f1012 0x2b620bfc00f0026 0x3a6451543398c02))) (q (q (w 0x209440780b71b5a 0x1ebc48887b90d26 0x2405a88a50bae 0x2b5a1b4c00f0026) (w 0x3e4162859b0766 0x1e7403e881906d2 0x9bc13385d70f6a 0x229429c895b088a)) (q (w 0x3c0098009016a 0x3c00480130eca 0xb1404c822c858b 0x1d841318121024a) (w 0x48600780090026 0x484181826318d5 0xce400780090026 0x1d72090c81502fe))))))))) (q (q (q (q (q (q (q (q (w 0x3c00480130572 0x24a46df8820824b 0x20dc0c281230bce 0x131c2058b1082ff) (w 0x107c1ea805707ea 0x20540bf8ec107ae 0x44c41989a708e6 0x1d120bfc07d1032)) (q (w 0x164c2cf8435072a 0x14dc2b0892913ae 0x16ac2e5861b0f1e 0x3b7c299801702fe) (w 0x11cc412880f0492 0x24cc3d7896d05ca 0x174c3da879d0f5a 0x206441989a7106e))) (q (q (w 0x2d4452881500fa 0x3c00480130eca 0x20cc14b8e8b024a 0x2082090c2130242) (w 0x49c091851d1652 0x4c00480b5114a 0x11b44e74123801e 0x1f440c81230242)) (q (w 0x17a41528a5a8243 0x43c2128496824b 0x5fe2e48ee6824f 0xadc31c85850b01) (w 0x20643248493030a 0x20ca0bfc17f00fa 0x346c131826d134e 0x27c2eb87b90cee)))) (q (q (q (w 0x229440a817f0eca 0x48c090879f016a 0x206400780130012 0x11b469d417f80fa) (w 0x1ee437f8487002e 0x106424981230bae 0x2d4452807d1032 0x3bd4419876504da)) (q (w 0x3c090879f02fe 0x5fa0c2c0130012 0x1f440c8185024e 0x5fe6a48d40824f) (w 0x20944078539159a 0x229409181210f3e 0x3c0098009016a 0x1ebc48f87b90db6))) (q (q (w 0x61609388370bd2 0x2094407860502fd 0x229409181210f3e 0x3c0098009016a) (w 0x20dc2f487b90db6 0x9c492417f824e 0x27c0c2817f07f2 0x19dc407891914e6)) (q (w 0x17a4567896d0f72 0x20dc2e887af123e 0x49c09181210f3e 0x4c00480b5114a) (w 0xf746804121801e 0x5fe03e881908da 0x164c2b08bd51041 0x1e740bf87610a72))))) (q (q (q (q (w 0x32dc1d984950f6a 0x1f440c81210ec6 0x229409188370ba2 0x3c0098009016a) (w 0x3b344194121824e 0x5fe03e88190242 0x4340c2c47315ad 0x14cc00b82b987aa)) (q (w 0x48c3b2807d1032 0x2405a88a502fe 0x484419800f0026 0x2d61ea818480fb) (w 0x5fc3b282a500f9 0x240078127106e 0xf5456b40098026 0x1714210840c801f))) (q (q (w 0x51c28b878e8027 0xbdc17a841680fb 0x5a091c0090243 0x2d607c80fb016a) (w 0x1e02093c5cb0f1d 0x172c2e4878f112e 0x4c452841f081a 0x1d9c00482f705ea)) (q (w 0x1e4a009c495016a 0xd7c1b2801301fe 0x1e02009c00906b2 0x105a009c013054a) (w 0x3ad43c940b5894e 0xbd41b2801301fe 0x2417b835906be 0xbdc17a8eb48027)))) (q (q (q (w 0x108c4aa417f8012 0xb162e988a4830b 0x2d2172c4231db9 0x242e482f705ea) (w 0x275c2af807c816b 0xbd417c89ad0cf2 0xb3437a89330012 0x11fc172407d854a)) (q (w 0x3142172c5c50012 0x1f40f480170846 0xbcc2e2875d05ca 0x1e04009800905ea) (w 0xb16162807d816a 0x1e4a172cc2113ad 0x11fc24a862d156e 0x1c441cc831c8673))) (q (q (w 0x30b42ce86b50a02 0x14742b089d71252 0xce420b85cb0f1e 0x1d6c16681e503be) (w 0x1edc37f87751266 0xa9416287b90f5a 0xd7c17a83650e9e 0x4c00482f706b2)) (q (w 0x1f445280b50f02 0x1f658789d68027 0xdd465685a307e1 0x1ad45e58711016b) (w 0xaa42c98965032a 0xb162b0851d0556 0x1e7c0c682891d75 0x9fc4e1809f031e)))))) (q (q (q (q (q (w 0x1ac16283bb0962 0x37fc00b810b01ea 0xd7c5c582e90e9e 0xa74004835906ca) (w 0x25b43dc869308fe 0x1d6c3d687750f5e 0x175c3da879d0f6e 0x120c240878f0a3a)) (q (w 0xaa4155841b0ec6 0x171445280130b96 0x25940ca89c28673 0xce4256844d0b26) (w 0x1204241841b0ec6 0xaac15482e90e9e 0x175c3da879d0ac2 0x22942e5878f0a3a))) (q (q (w 0x27433443398b8a 0xce420f879286d3 0x241ac836506be 0xbd417983428673) (w 0x2417a840e8817 0x3c1a19cc33908fe 0x2fbc356896501fa 0x1d842ed853d076a)) (q (w 0x1d3c17c853709de 0x147400482f305d2 0xe6c1dd8c3c8833 0x14043c984190b26) (w 0x17bc3ad879d1d9a 0x1edc3da87670b3a 0x24cc08c8c0315c6 0x4c5c582e90e9e)))) (q (q (q (w 0x229428e82ab0552 0x172c3c785610b8a 0xd641af83650672 0x175c3d687750012) (w 0x22942e5878f0a3a 0x7442c343398b8a 0xce4235c5130a1a 0x2417a835f0c3e)) (q (w 0x24cc771449785f2 0x107c3d68767081a 0x2f2a24dc5d71d9a 0x10bc1bb8483032a) (w 0x37fc530859312ca 0x1edc3da875b0f3a 0x3f42b0851d0bae 0x12045e5450f8782))) (q (q (w 0x15963878cac8a4b 0xbd424d45818e32 0xd7c0098b8b05ee 0xce4004835906ca) (w 0x125c3c7851d0ac2 0x2419c81208937 0x106466f85928243 0x143c00b875d00ae)) (q (w 0x6e42ce82530bde 0x48423f836315c6 0x1d6c3ce849b0f26 0x1edc3da87751266) (w 0x1d3c28e85d10f5a 0xbd4179836505d2 0x4c004835906be 0x5e24b878f0ac2))))) (q (q (q (q (w 0xce400988171715 0xd941af80170f56 0x5e3ae800906b2 0x171417b82f50825) (w 0x2e2a090c4230012 0xd941af80130512 0x2daa0dcc00906b2 0x48a19cc51f145a)) (q (w 0x24cc6b5878f0b96 0x2c4c23f85cf0f5a 0xbcc1af83590672 0x48445282f906ca) (w 0xce600480170ece 0xd7c0098ecd1715 0xce4004835906ca 0x1e3c2e5850c86c7))) (q (q (w 0xbe4314855f0ac2 0x125e004801705ea 0x1d8409485db1a09 0x1d7411d8ded0afa) (w 0x172c11c878f0292 0x2e2c174847f0246 0x3b3c19c81b90026 0x17c42d0801713f6)) (q (w 0x1ebc48887b90db6 0xd8c3c984970ba6 0x241b2835f06b2 0x3482091c121114a) (w 0x157c2e58517028e 0x48c4eb862d0f1e 0x5c17a82f90ba6 0x48e0048121114a)))) (q (q (q (w 0xbe428e846b0f1d 0x49c004835f05ea 0x484452861f0a3a 0x11fc17a8286824f) (w 0x175c3d6893313ae 0x172c3c78009024e 0x6e609088a5002e 0x27c70284191dd9)) (q (w 0x244400982e90e9e 0x1e743db875b0f5e 0x17bc2cf8c2d0f6a 0x1dd42ce85011bb2) (w 0x18a42d081230f3e 0x15842eb87ad1266 0x5c2e5878f024e 0x6e43b18121114a))) (q (q (w 0x6e476687928373 0x1e3c2b08ef30ece 0xd7c0098b8b0b96 0x5c004835906ca) (w 0x6e60938121114a 0x275c3168b450f1d 0x29040a3841708fe 0x1b6c49981230f3e)) (q (w 0xbe42e887b90f5a 0x5c00482f705ea 0x6e40938121114a 0x48e32389d2802f) (w 0x1e02093c4a70e3d 0x28b20dcc017094e 0x2e2c5bc82f305f2 0xd641b2835f0026))))))) (q (q (q (q (q (q (w 0xba600b87810012 0x5fe00b817f0f01 0x98c3cf8303045d 0x183409482150132) (w 0x1d8c2278bb312b6 0x2de43b385390836 0x4c5c5817f0f26 0x10341ac836506be)) (q (w 0x2417b82f50372 0x247c00b87810b92 0xba43b0851f0f5e 0x22942e98121114a) (w 0x10a41ff40178242 0x6e62ae84f482ff 0xd02174c6411ab5 0x159c4c1430387a2))) (q (q (w 0x23d435a43398a62 0x16cc1c18eaa86c7 0x10663228e0086cb 0x125e638800b002d) (w 0x126e1e78b69002a 0x320a27ac04d1d01 0xf4c5c8450f8642 0x113c48243d3879a)) (q (w 0x1f24332860c8abb 0x183e26984e90ede 0x2414307851911fd 0x98c222861305f6) (w 0x16bc4d884010806 0x2c2447485e30bca 0x4a405688dd047e 0x21b445f84290276)))) (q (q (q (w 0x395a214c8531206 0x19dc5174037806e 0x221412089368b5f 0x5122f2c90310a6) (w 0x51646784271cea 0x179c3c083df0181 0x19c26084bd07a6 0x2374041808d160e)) (q (w 0x4340a28137034a 0x1bdc3e684870ffa 0x58451789dd0cee 0x23fc109812902c6) (w 0x233c325890504da 0x1f346a840c1924e 0x237422286770a72 0x30409e8037145e))) (q (q (w 0x23fc482826d126e 0x4a446784270c96 0x278c3c040c1924e 0xf742e2803713b2) (w 0xafc32b8479083a 0x179406084ab124e 0x10a445f890310a6 0xffc2528312806f)) (q (w 0x10741ee8ab51466 0x174c01b40c188f2 0x359c056886c828b 0x4a40a287b90cee) (w 0x103a0a2c8bf1aae 0x2a0b0c3a9075a 0x17520d2c47708ca 0x24443d789811c8e))))) (q (q (q (q (w 0x23a472384d309d2 0x23741ee81291302 0x22fc0a2841b05f6 0xcc20143a9806e) (w 0x2bb43c0403387ba 0x172c1928343009e 0x23fc5f5890487a7 0xcc1e988e916ee)) (q (w 0x203446e83dd0252 0xdc0a288530752 0xce45f841b117e 0xde0cd81951351) (w 0x3ab20a2c37517ad 0x348a1bac1ef053e 0x122c48a43a9840a 0xc4e24f831287a7))) (q (q (w 0x109e22788291939 0x10a65a1831f0015 0x25ec3cf8a910121 0x388c6a585cb1b92) (w 0x1fa441c8e4d09ae 0x135c0b0846a8123 0xc9421185c519de 0xd5c1d3850e897b)) (q (w 0x2602260c50d08d6 0x12f4260850f8b72 0x108c2e285e5864a 0x16444d6460f90d2) (w 0x10a44b14591844a 0xbdc51b8311027a 0x26742dc83e307ca 0xa942c8847f0822)))) (q (q (q (w 0x146441c885f01fe 0x215430788610fa2 0x192c326886d10ba 0x171421185dd12aa) (w 0x183e402809110d2 0x10dc1d2837d1785 0x19962b38dfa8c27 0x21aa33cc5d90e55)) (q (w 0x29d466c46c9830a 0x31542f78ae28d9f 0x1c7e386870f0dba 0x347c6168ecf02b9) (w 0x1f5c16682c91afa 0x1dec37f89110eb6 0x1cac3bf87770efa 0x2dca0aecb6109a6))) (q (q (w 0x30b439dc1e503be 0x1bfc3eb82cd0592 0xa94431877f0ef6 0x28dc06e84288e8b) (w 0x57442f850109a2 0x218c42b88050636 0x4820aec3e90c1e 0xbc2098e6f07ca)) (q (w 0xb3470381db0fc6 0x51c31487db0dfe 0x1404283859d09a2 0x1b2443682a50b8a) (w 0x18a436a8a18805f 0xa942d2859d09fe 0x347c5f785808243 0x15962b286b089ff)))))) (q (q (q (q (q (w 0xb346168ecf03ca 0x1d7c3a986ff1266 0xa945b08dd909fe 0x484017885e8b03) (w 0x1d140ae858109a6 0x218c42b88610fa2 0xa9421188670c1e 0x171441c86c910da)) (q (w 0x1b242f2886b07d2 0x3fc1f484230b8a 0xbc3678854805f 0xbe43584230b8a) (w 0x2174090c64b0bb9 0x21ac2e28423005e 0x127c2148412805f 0x20141ee8d6d174a))) (q (q (w 0x251c42d886b0b8a 0x3362017c5cd005e 0x2cec39d415d8482 0x1bfc36d8d770592) (w 0x17961eb8abe8b03 0x183e36d8779147d 0xf7467a8ec31785 0x177a364c5c50856)) (q (w 0x10ac26d84c10b72 0x2bac36483250b8a 0x53c0af8c7a8bbf 0x217c1118ae719da) (w 0x177e192842b0bbe 0x177455c86510485 0x177e2e2842b0bbe 0x3412364cd5d1785)))) (q (q (q (w 0x1b3e29e8b370322 0x2fda36accf705ed 0x1d1629c873b8a32 0xc6c192872b10c1) (w 0x1e0653a88688ee7 0x2036491859f190d 0x203e1da83bb12ad 0x2ec240bc3b512ad)) (q (w 0x1f5240cc2a90556 0x183e31487db0c1e 0x1e063c088a110d1 0x24cc412c71f1959) (w 0x108c43448298eea 0x157c4c147818f02 0xc94309833c906f 0xc340688e4d17aa))) (q (q (w 0x24c242cc41b0fd2 0x3f4265489d9dd6 0xf2c42e80910fc6 0x2f0a265c3b30792) (w 0x132e1be84cb08ce 0x229642e8445193d 0x290c683858910cd 0x3c414e82b710da)) (q (w 0x21542e987af123e 0x10f445280f901fe 0x1114309837d08fa 0x162642e84cb10d6) (w 0x22961e484611785 0x28422c4c58906fa 0x2bac5e149238bd2 0xf245e149258792))))) (q (q (q (q (w 0xc3426b8a2c926f 0xdf42c48e4d0fd2 0x36143f145898996 0x2f0c1e483cb10ba) (w 0x16241be84450766 0x10e420b493b88ca 0x11f42e58613064a 0xdf449d89250996)) (q (w 0x226644c88548873 0xb166b584830589 0xadc49dcdc70c79 0xb14436493f8b92) (w 0x10f4232885b127e 0xf2c5e1842d0876 0x22646ff80f90fc6 0x218c42b8757096a))) (q (q (w 0xdf430984450766 0x24cc3ba87af12da 0x1e743db875b0f5a 0x162443385cf0f6a) (w 0x10e443084cb10d6 0xb14452885c858b 0x24ac48d42c586fa 0x10ee15288188873)) (q (w 0xdf449b846110b9 0xe8c21c44cb90ba 0x7c05b4439874e 0x103200fc04700f2) (w 0x1e62e2841d07ba 0xdf41b083a308fa 0x1714211891488fb 0x132c255847d1786)))) (q (q (q (w 0xb14434802f0c02 0x352265c37d0c26 0x3562b087751266 0x2f3c2a6857119a5) (w 0x3b3c2b485da8a9b 0x139427481990a9a 0x16262cf87de8a9b 0x184e24f84a51785)) (q (w 0x1804017809110d1 0x28c400e8c0a8123 0x377c30d481987de 0x246e26585f7114b) (w 0x24ae66787d110d9 0x111c3da879d16fa 0x3f43ab85cf089a 0xf2467687e310ba))) (q (q (w 0x2f0c1c883a70796 0x219c26d809110ae 0x132c068885b0766 0x24de300802f10d2) (w 0x24dc51b85b31149 0x229626588551236 0x1ed43ce82b11255 0x1d5c2e7844d088e)) (q (w 0x33b43f1885d01fa 0xe441d383cb0792 0x136c04888571786 0x34442d83b310ce) (w 0x180401788690996 0x157c67687d09237 0xdfc519891a9257 0x1b22452c855114a)))))))) (q (q (q (q (q (q (w 0x107c3278ec9141a 0x172414786348d93 0x18d64028942851f 0x18d40be8e690345) (w 0x18d66ef861c8347 0x44472c491b972a 0x246c1e087e31bbe 0x1ed43ce88050346)) (q (w 0x1b2442e88670b9e 0x21a449588550122 0xa3c4368601005e 0x333a0d1c855100a) (w 0xf0407e8d1f16ce 0x219c26d809110ae 0x275248dc6011256 0x3d249bc61b0b56))) (q (q (w 0x24dc49fc5531286 0x184c085806d0522 0x21b448d87e3100a 0x1e741c881a30c86) (w 0x173c3db875b0f6a 0x2154364885d0122 0xbc43480d110b6 0x20145e184290c02)) (q (w 0x28dc2d98db48347 0x28cc0d146c98aa2 0x11aa0d1c8550d92 0x1b262e5832509ae) (w 0xcf249bc4670345 0x106c6b6830d0852 0x2b2c2dd8096928f 0x5c07181430176)))) (q (q (q (w 0xcec0298057009a 0x16c4a180f281c7 0x1b4071808501a6 0x246c3f1840f0222) (w 0x11ec5e184290722 0x1ed43ce87b70eb6 0x251c048885b0b9e 0xbc4348867100a)) (q (w 0x2e641f941438c02 0x167c2f7833b87e2 0x12d431383bb076a 0x24cc3ad814308fe) (w 0x1ebc3d687b712da 0x244431892b0b9e 0x216c433844509b6 0xbc4348805128e))) (q (q (w 0x2de443641438c02 0x215449b8143128f 0x5c20a1c1a3114a 0x50c42e841f0c9e) (w 0xa3a0a1c855114a 0x12b419d41a38c86 0x347c27f8ccf0b46 0x13fc2ce8c110c4e)) (q (w 0x37041f8428f96ce 0x3734082844501c6 0xebc48d85890fc6 0x7441c884a5074e) (w 0x33b426b851308d6 0xa3c43085cb064a 0x218c42b861f0cb2 0x25b415f84db100a))))) (q (q (q (q (w 0x1eb449987750f5e 0x1edc3ad87b50f3a 0x50c07f80910bae 0x217420d885b10ce) (w 0x18040178869083e 0x28dc5d18bc281c7 0xc9467684d70af2 0xa740828df2851f)) (q (w 0x51c28185a50472 0x1eb43ba87b90db6 0x17d467287e30b92 0x1edc3ad841f10ba) (w 0x2442eb87b50f3a 0xa3c43088670286 0xbc4348a371dd6 0xcee071886d0c02))) (q (q (w 0x20d440c8c2f07e9 0x347c3d7896d088e 0x16262eb87b70eb6 0x9fc1f880250e05) (w 0x25b43dc86930b12 0x1edc3ad8d1f0f5e 0x41439e45898bae 0x20e402b816d1c1a)) (q (w 0x17d467287e3100a 0x1edc3ad841f10ba 0x2442eb87b50f3a 0x21b451b8eeb10ce) (w 0xafc122833b01c6 0x180401788690286 0x2fbc1ec8588848b 0x218c42b84d109fe)))) (q (q (q (w 0x3fc20d885b09b6 0x1eb43ba841f10ba 0x2442eb87b70eb6 0xa3c43088670286) (w 0xbc43480e310da 0x255a071c2450c02 0x226425c8245888e 0x18f414e8c1f0b1e)) (q (w 0x33943f18e391dd6 0x21842e485f50ac6 0x157c4958ced10da 0x1d6c3ce8d1f01c6) (w 0x3fc2eb87b70f6a 0x107c20d885d10b6 0xafc048886310ae 0xbc43488670286))) (q (q (w 0x347c12240e38c02 0x163c42d84b90eae 0xa7430889ab01a2 0x1544775863d144e) (w 0x158c2e4886310ae 0x1edc3ad8a5910ba 0x173c495886d0bea 0x2442af8ced10c2)) (q (w 0xbc43488670286 0x362430d42458c02 0x1d5c23f84450c7a 0x1edc3ad85f50972) (w 0x1114555428f8b9e 0x98c14e8ed70c7a 0xa3c2c782cf1356 0x17d42e482bf048a)))))) (q (q (q (q (q (w 0x24ac4368a5910ba 0x1edc3ad87b90dfe 0x50c048855f0b9e 0x1804017886910ce) (w 0x21b452c885d01fe 0x9160a1855f1256 0xf740688b8508e9 0x38e45e1428f81c6)) (q (w 0x1d6c67287e308ce 0x1ed43ce85f50f6e 0x24443381430ba2 0x18040178869170a) (w 0x38e43f1433b81c6 0xcfc02986d488eb 0xbec23a8eeb0852 0xcec1eb83e507e2))) (q (q (w 0x201422282c508ce 0x1ebc4b6885b01c6 0x1edc3ad8ce50fc6 0x17443da879d0bea) (w 0x21a44338143051e 0xa3e0488601005e 0x168c206831b0a01 0x2a3c21442c587ae)) (q (w 0x3bac207828f100a 0x33943f18e3901c6 0x1e743db875b0bea 0x219c0a185d10f6a) (w 0x244300802f10d2 0x19040ea8e36851f 0xa3c42e8a590a6a 0x744289428f900a)))) (q (q (q (w 0x161c2e5832509ae 0xa9406a42118422 0x103c18d832510c2 0x1eb44998e4508fe) (w 0x914147886d0b9e 0x21a4433814301c6 0x38e0488601005e 0x3c2c6d68bf3183d)) (q (w 0x24cc3ad8d1f054a 0x1edc240848301fe 0x173c42e885b0f5a 0x215c207841f0836) (w 0xbc434809110c6 0x1dca0a1c47f0c02 0x2440a182459866 0xbc43480e310be))) (q (q (w 0x24412241438c02 0x18b2122c0e310be 0x50c15285d11292 0x180401788690122) (w 0x157c7148d208287 0xa940a187d1064a 0xbc43480910ba2 0x51c2c0428f8c02)) (q (w 0x16e442e851701fe 0x218c2078417083e 0x1f4419285cb0abe 0x17443dc82a50286) (w 0x180401788690122 0x2520a1c28f08fe 0x217420f864107aa 0x25607f80fb0fc6))))) (q (q (w 0x134c2af8d4710c1 0x14f46be859509a2 0xcee4318b72851f 0x15e476b847b1785) (w 0x165425385370c7a 0xc945d1833b0382 0xa3c131824d0b92 0xb3c166829d0a6a)) (q (w 0x24443da879d0dfe 0xafc2eb87b90f5e 0x217c0a1886d0bea 0xbc434809101c6) (w 0x33b8c02 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,26911195140),(4,1335409),(5,119860593524869),(6,1013430323420225680),(7,123709823385745),(8,119860593524871),(9,657599221734449217),(10,119860593524883),(11,80273342496881),(15,84634842762105703742160901),(20,7674638256168252850309),(23,136901278269492),(24,7674732831760427630725),(25,139649050722388),(26,7342691439533838475398),(27,544995482657988640),(31,113260906021007),(32,999908531435208839),(47,7231902889799566033029),(49,869294245227544724),(57,8302021209458958532742),(60,136904097571014),(62,38387859393794253418905662),(72,139100301369396),(73,129757741613093),(74,9408978987258005061665),(87,9408979024651333574776),(90,487340848232942649150304162696957176430669),(96,139104932896981),(98,9334921800491271078035),(99,309519165997544756919495245870),(102,1153061707239284929),(103,1013431976446238880),(104,15369732309),(106,124826276857169123924820030),(110,16510574808),(113,139103590318132),(118,104466155307150),(139,8194856082979735404887902930714644),(140,206716307120231),(141,2089173),(142,218259904036963),(143,13245334269153927553118),(144,1139547611433017560),(145,1148554808472903864),(146,945901049773382152848377651260),(147,140204511797441),(151,1315079681447600132),(152,1315106069726666756),(154,224307217989731),(161,9334863219056532004916),(162,59929021423637),(165,161635054764071),(169,76775866384068991396659335),(170,9076838540037124849798),(171,126455515504774),(172,563003285440045109),(174,9335174032858675683497),(176,16040788175),(184,1153045214162190529),(189,1806001728584532012),(191,1121517267790217412),(193,38387305919409498479935492),(194,17114833145),(196,14093884491596093177915),(197,3911169142677341306919),(198,102266259734690),(206,864788446912512165),(209,9408979014205570556066),(210,121510330744965),(212,13503584177088541343783),(213,77379997238960083688734880),(214,77078356079875580388180116),(220,76170776262433076107640996),(221,170427658133519),(223,148439304757263),(225,128452426897000134244352014),(226,126455716831366),(228,515041091128496350622567727240),(231,1148522920420991122),(233,572015982051573810),(235,16040902799),(241,152464114477142015958780054190553332850734),(255,12986944728737727643665),(256,16980582625),(257,32038674276312695781498884),(264,139654017622222),(271,869299194305118384),(272,113945870734198511432958029),(273,2039992),(274,38387453493361538668937248),(277,213861857525859),(281,1711436585126027349),(290,76471900705484391737860148),(298,130870721258093759498174490),(299,77380587633858430155210914),(301,9371945894126522990734),(303,12081062043),(304,619027450555899340452879679642),(317,8449478080004202184840),(318,1153027619828285585),(319,6896712543703496560642099014533140),(321,216060880781411),(322,139100905914530),(323,14899912902),(327,61151708789617600282764726664769699885),(329,103915996954786),(330,3911092595229719101444),(333,136904701485192),(336,14905541226988472623148),(342,14462814842529937571886),(344,140204712886465),(346,1720444882952806462),(348,16980385937),(350,1144045709878091962),(354,886439425257565783248690012243),(357,15089914069593136472110),(360,940932357460450251106844975108),(361,62871263923462413497802894),(363,139104060448961),(364,17114579157),(370,115460385658419481502605374),(371,257522057164172478927826354196),(372,9408979012007554146520),(374,14020088513050473668653),(376,76170776127303093832450181),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(383,12544168821175965876229),(385,923346788416626824),(386,1459221259950268420),(393,1031446924510216389),(394,13208945174268498165830),(395,4464580493529634553916),(396,1026937276964839556),(398,21878128711),(412,945897415875471082712038236208),(413,626467481985821972964745543712),(422,140204444491992),(425,1013431976714764496),(426,15053020595190753755202),(428,923326993851793540),(430,13208422760010325221414),(431,932334193106534532),(433,8195039304452853096163088815046700),(434,1139535514053419196),(435,126045163959114853190877234),(436,222656809418773),(442,277330607732505452550421839888),(444,126941195970631135958433804),(451,923346238124064922),(452,13208413748962578186278),(453,9445602263833815359650),(454,1135026966690889852),(461,13577312604388730724423),(468,563016478237302820),(469,1148539964663251087),(476,12987070831176427241489),(489,135255031505112),(493,213861052088403),(509,9335178524913699397813),(514,139103322153108),(517,7969723103255637049476),(519,14899937478),(522,17114529927),(524,1148554809278431448),(531,940937193163787259717503000608),(532,119860459266210),(540,9445881505704557813967),(541,4685950410921437724716),(544,1013431976446238865),(556,307041169708493863709275947074),(565,9372054001961546662086),(574,76171514123198722517639375),(579,1441214007528095761),(587,981897982155833478),(589,123709689569486),(606,139654688727269),(608,628947897418302186371164045510),(613,121510062096436),(618,13208413752811003355174),(620,15436906723),(629,136905171460322),(630,1711436585126076507),(634,936836693155217543),(639,32705024220259803067879527145844846432048187457568),(644,38387564205356127059689510),(647,15504007384),(648,130857387475110),(650,8458064417648051617995524340817952),(658,2576128492272047002810898635546668),(663,7140101492196687854785399965876244),(664,13577312602189103489072),(665,4464621029774571585553),(674,1878069770868924493),(676,13429788193594314358828),(677,13429734148748914294828),(678,19185005272035899781346076138418545231066882830580224339984442),(679,13429788191944442740780),(682,136903694917767),(684,138554371768492),(685,130307430383788),(686,9372080965826292457557),(690,59485184138906111196473273614839693356),(697,945896811412502722554310058062),(698,13503584177088541343790),(699,13503584176538181550126),(702,1112492474403037348),(705,139654017630382),(706,1843407),(707,139654017433774),(712,2576145827361974932342054689685536),(724,4685936917165254262831),(727,238048294379556),(748,108505778346419773397311553),(749,279807395833728110513388732462),(751,9372067512760361451572),(752,2097401),(754,135254426509395),(761,15053110685878018850874),(769,37783470306992030017298452),(775,38387896273771601955635238),(777,122609238179892),(778,9445872513899271258321),(793,77380661420849020725223623),(794,9445872506202151714868),(796,1153061708313116862),(797,131401304367238),(814,26105888772),(815,122058542678163),(816,26374324228),(817,26642759684),(818,172884213875458018691234231915361341915180),(819,1751958533056086060),(820,27179630596),(821,27448066052),(822,1032479775865302696979031826500),(823,15385147558008749203476),(824,563000536660975669),(825,24764162152),(826,7084360464604760604757),(827,3547445),(828,38388006967746293205090369),(829,36284957532164),(831,3252489),(832,1878068121400131637),(833,3350793),(834,3318031),(835,3350799),(836,3547409),(839,1265547233580154912),(840,3514649),(841,3547417),(843,3350811),(844,3318049),(846,3252517),(848,3350821),(850,3252519),(851,3285287),(853,3350823),(854,1769972931565568044),(855,124826092160020613624643610),(856,1783483730447679532),(857,126035017979635242799349786),(858,1819512527466643500),(859,1842030525603495980),(860,14352044320389790793794),(865,3350833),(867,140204243116248),(868,139653480751310),(871,911231467998003576728762228781),(872,1878051627853185044),(877,3547447),(878,14499618272979467206722),(879,14794766178158820032578),(880,14942340130748496445506),(882,3219773),(886,3350845),(887,945862663279975253389777682526),(888,38085074315869460290191404),(889,14093884498192559104071),(892,224851201695748),(895,3547457),(896,3187015),(897,54980682227716),(898,3252549),(899,3318085),(900,9445746397716005191885),(901,3187055),(903,3252551),(904,3318087),(906,222657145110611),(907,218259098599507),(908,14610298737421724516418),(909,126045274639577095753859122),(910,224306412552275),(911,63477269461141053071449788697713147970),(912,15053034108739421585474),(914,544997683828891695),(916,3318097),(917,13208440776058035019846),(918,1878068121400131634),(919,3219821),(920,3252585),(921,3318109),(922,1441221704109490224),(923,1400670067352027156),(924,13909259409475521249300),(925,13134590746619634556996),(926,140202632241312),(928,202317321011280),(930,13134644792563942072388),(931,3318111),(934,4612122914324513988628),(935,80273342496875),(939,4464580493531446640672),(941,3514721),(942,92368775725188),(944,1026900988382969956),(945,954843394345042004),(946,864771401797632064),(947,1134987379439861884),(949,1724931989905834064),(950,3449189),(951,3481957),(953,108206203470368407036928052),(954,3383655),(956,3449191),(957,3481959),(960,106114952658996),(963,80273342496880),(964,3285357),(965,2990417),(967,1035908187637710950),(969,1008926177124515936),(973,3023157),(974,3481969),(975,810728206269186100),(976,32040076422541273222185026),(978,1860053722890649650),(979,4464580475937112850464),(980,959359089606967428),(981,1117012568181407864),(984,1697925787183579228),(985,544994935452770340),(989,9445872513899271258316),(990,4464580473187864035348),(991,544992733543440404),(993,1873533183275270176),(994,4464580475937247166496),(999,118761014304901),(1000,1035926878865449012),(1006,572024229797994543),(1007,1720444884832075841),(1011,136904701681832),(1012,1026919679208005684),(1018,8275671290668845245722610488590400),(1023,307042076661112988414421516332),(1025,9408979014756534567118),(1027,4612231016111485501508),(1029,1843335),(1030,309517654397566402960363356180),(1031,311995045965466587571887415362),(1032,1135032458745421929),(1033,115461677079162465094197310),(1035,2555863416549102285388901706727490),(1037,4612194975767178092576),(1039,62871226962398830050476096),(1041,12544236376819979419652),(1042,34897343597548064126260042776655155919173668405314),(1043,1026937271394050132),(1044,4605276765716546283459627806396654829693403202),(1046,136348636741648),(1047,136354408792184),(1048,1116972981131706488),(1050,123314344747336099095494722),(1051,1720506457818898526),(1055,126451958227045),(1061,93091900287288364071419924),(1068,959365684797448244),(1074,314474250589892651970080489516),(1080,19647258416744840498020384),(1086,37480611406061045989883948),(1092,923334691372802184),(1094,9335178513916435366036),(1095,11806479210458210877493),(1096,139102718173317),(1097,7674768869354546274440),(1098,138554371571901),(1099,4686036011203685048382),(1100,475423381212049177405572120628),(1101,1747442840008957956),(1102,9408812370573795950644),(1104,16711876792),(1108,15384967400829514850324),(1110,77380587498732848208527522),(1115,11363649248705133256724),(1123,1013429776953229424),(1130,115460939060763134205345854),(1136,1711436585125814331),(1142,1860040527677202491),(1144,227056332455986),(1146,14093884491595489198127),(1148,891803995416363143),(1155,1720444882952626235),(1156,101167217877125),(1157,1117016417478754424),(1158,1720444885033271358),(1159,1585320401323024416),(1160,3416421),(1161,34156213174254881670037540),(1162,135254830178520),(1163,1387155418501259314),(1164,169330495422517),(1166,3383607),(1167,3416445),(1168,136904701657256),(1169,572025880273715260),(1170,8523409186882627993652),(1171,17181909205),(1172,14093884496544566927422),(1173,1031423279238078516),(1174,1130524467246309524),(1175,1148557009912430812),(1176,140202632478930),(1177,3383679),(1178,3137917),(1180,972894631594459269),(1181,631424986976103888759909777562),(1182,309521886228302930912586989648),(1183,626469297182823276867554115726),(1184,1157562001754161216),(1185,106115691282594),(1186,13208364209916567396422),(1187,1139516820677443636),(1189,1396185711593791535),(1190,32040113307019472607395861),(1191,77380587534779238151618708),(1192,1157565308677881920),(1193,1157494381789249600),(1194,140204713124056),(1195,38085074455495893286748226),(1196,1148557009912299708),(1197,4612231013362102345748),(1198,38387896273767753061204000),(1199,314473646385412920766806753312),(1200,4464580486932766097461),(1201,8449608703636795850916),(1202,111225640025578959729721392),(1203,4169401061503622692881),(1204,91268995678343),(1205,16711852167),(1206,3416405),(1207,29319919527918515348176916),(1208,16711688361),(1209,3121273),(1210,1031448024491663508),(1211,981901280825409620),(1212,1589840494832894014),(1213,135255434215590),(1214,2892097),(1215,4685981937217804017684),(1216,15503917266),(1217,1720444885033402462),(1218,37783433354950489835978772),(1219,25692699239112873404039188),(1220,11363649242107861958661),(1221,2892085),(1222,990910679573217485),(1223,3407993),(1224,2531449),(1225,563016480385048643),(1226,127008090128520),(1227,1720444885033402430),(1228,9445881522749269713084),(1229,1387177408666705956),(1230,14899937415),(1231,1720444884831944769),(1232,1720444885033271361),(1233,127004935594119),(1234,3137857),(1236,544971293066657824),(1237,544971293200875552),(1238,38387453479834795660148768),(1239,4686035998006323879974),(1241,869296994543542434),(1242,66524010545172),(1243,990910679573176468),(1244,169328347742228),(1245,500954135271504611083693451522241779335200),(1246,314473646385435442613838397520),(1247,3023207),(1248,4685765756189017423904),(1249,262470492037476332793191841836),(1250,139100570427539),(1251,109412279795844),(1252,1148517422460141730),(1253,9224385468831423414426),(1254,3088693),(1256,1153060609606779061),(1259,14093884491596093440062),(1260,139102718173331),(1261,118761014739080),(1262,3416373),(1263,1535760461839237140),(1264,1148557009912316094),(1265,135254427451527),(1266,118761551667347),(1267,77378373745322217581068448),(1268,38388006967746293205270608),(1269,29319845709414273399390228),(1270,3514709),(1271,140754200355032),(1274,3449209),(1275,869296994543485073),(1276,1711436585126035507),(1277,1720444883154198590),(1278,15680241429891399680048),(1279,1652879341253935148),(1280,123314603042287727034376258),(1281,9335052421375286984858),(1282,1531270607113969684),(1284,279808000370424893023302664236),(1285,1126021967399051411),(1288,563017031751532604),(1289,1391681012522254396),(1290,1445688469291941908),(1291,218257487437833),(1292,1396185707835703334),(1293,9482747966750613733440),(1294,4686035995257544867872),(1296,102770058275970783923052564),(1297,13540387581146570522690),(1298,2271904730338006202848682145497134),(1299,9445881522749001547998),(1300,37783433305411993916112928),(1301,3911007013090755969028),(1303,169328817643556),(1304,32040223973969267557703684),(1305,2072795),(1306,1148539964663251104),(1307,139103590695117),(1308,1441221704109391904),(1309,1139536614974398628),(1310,9335160511064274591891),(1312,170428463489062),(1313,1711437685778645084),(1314,1396185707835727910),(1315,1531278304836354068),(1316,5132058759699407531524040141357188),(1317,1711437685778513980),(1318,29319919527907518889558048),(1319,11474370266987869290534),(1320,19647332235247982129446932),(1321,140754200477909),(1322,1148555905367113890),(1324,140204713033953),(1326,1153027619828400290),(1327,972894631594926228),(1328,12987016787982039646225),(1329,567044848352607465658708041748),(1330,14020088513049064480837),(1331,1441249191900200992),(1332,1531305793096949828),(1333,7121298999747529744529),(1334,208924121587804),(1335,63474551769304308966083993069517905969),(1336,990895284665188492),(1337,169330495365156),(1339,1711498158918287452),(1342,15200680126069894455316),(1343,7708197100478707265419444872773700),(1344,12987070831177568526368),(1345,864795044452089920),(1347,279807698323500492044639010848),(1348,34156139369260889183625233),(1349,1040453574210109572),(1350,140202498285778),(1353,102770058244436240212721684),(1354,936845489248239752),(1355,1387155418031472676),(1356,945888953394666210917825888276),(1358,8707709976289488437393),(1359,1126004373065261234),(1360,911162256478245234053829091376),(1361,314465182133603519358027694100),(1362,7822234720708013883476),(1363,7121298997547969544253),(1364,1153060609606852813),(1366,59153161093694333277846271470600618030),(1368,106115557081250),(1369,9445602263833815302289),(1370,16711925973),(1373,544988885588344880),(1374,1261037034869424133),(1375,135254427451487),(1376,990909028627644563),(1377,7674638263316085088398),(1378,1148553160883421371),(1379,4169401060404111065105),(1380,990912327162527892),(1382,14020088513050473963612),(1383,14020088513050473570349),(1384,314474553079800153585719427120),(1385,32038969451243321323520021),(1387,123709823778976),(1389,140204243091666),(1390,1441240395807178812),(1392,1139516821281816738),(1393,14093884496544566927454),(1394,13245334264205454065726),(1395,1121523316177813670),(1396,8117414164280642797713),(1397,15503991003),(1400,77380661402821424854696098),(1401,140204511600833),(1402,881501563393400308432514744324),(1403,940890047122979238019804659749),(1404,8043699247229109936261),(1405,314470321470415540720478142508),(1406,108203546882508916916019270),(1408,1153045214162190496),(1409,9445746394416664912032),(1410,1153045214363582624),(1411,14020088513050473963580),(1412,136904701575352),(1413,1720444884026663003),(1414,4686036011203080978492),(1417,4686036011203080994878),(1418,1035944471051493460),(1419,1108012517093875847),(1420,990910679572709523),(1421,1153060606586691772),(1422,1022420481855627428),(1424,127007754363015),(1426,123709756735686),(1427,140202833805510),(1428,15503999142),(1429,25569468520),(1430,936845490791792785),(1431,1031425481885761669),(1432,13208364209916567396390),(1433,1040450275138142343),(1435,111225861422538290866479152),(1436,9408965512751395758175),(1437,170428396429350),(1438,520012606274994458467547663709656362762320),(1439,1071978770998018193),(1440,1148554810687684801),(1444,9445881505703014105250),(1445,111225344864159682825822285),(1446,16846094534),(1447,140204444418241),(1448,14094316844858177626215),(1449,202317321011248),(1450,97866870849683),(1451,1711437685778645052),(1452,1482899),(1453,9150454357554480742416),(1454,13209264929842041069615),(1455,38388006895683750760792096),(1456,4685909893919564873760),(1458,1531277205727518788),(1459,12987079838376621940768),(1460,123709689569415),(1461,1026940575633997924),(1462,9335115471767049961634),(1463,130307430523052),(1464,314466089898014508338383159316),(1465,37480611392548597437677612),(1466,999903581619495047),(1468,17114833089),(1469,10805051408),(1471,14765695157),(1472,10330555025432120655880),(1473,140203236384913),(1474,140202229776591),(1475,1139529467276443853),(1476,107598567378292548068548676),(1478,7674638256168252801157),(1479,1720545490481061935),(1481,936845490254913669),(1482,13577871053491706593360),(1483,1153061705292939440),(1484,32040223973969267557703701),(1485,6494033124651959435400),(1486,95119098388615),(1487,12987016787981905797152),(1488,1657386792460812368),(1489,17114554566),(1490,16510599381),(1491,3137817),(1492,130307430326444),(1493,12987070831176964505632),(1494,208924121587772),(1495,14020097521898996146236),(1496,32038895677780574549164076),(1497,1032479775865302696979031826468),(1498,990910679573217301),(1499,208915598762076),(1500,1892565),(1501,14497210566),(1502,1711436584052031547),(1503,1148555359906676926),(1504,9150521906049252991096),(1505,981897982156111924),(1506,1720444884831576111),(1507,127008962543780),(1508,1720444882952527919),(1509,314468809833471633322033012780),(1510,74960485212607560323203220),(1512,307042983687532610109160570929),(1513,277330608654923736974124138512),(1514,15503966421),(1516,484580867950477526198262923972349360717860),(1517,1139542110049312935),(1518,114859759342597481028755488),(1519,1711436584052072507),(1520,6896328782291613240662059639128068),(1521,122608432431168),(1522,886461786031288140784654999584),(1523,1261054627055542277),(1524,15385147574503101579341),(1526,841831266974935055394060533764),(1527,886471457437845056170932953120),(1528,66522601127944),(1530,138553431408764),(1531,13134568226422474448964),(1532,1513271053555212304),(1533,13134550210374026240036),(1534,14765695124),(1535,77380587498732848476881044),(1536,210015244607582),(1537,14093884498193834369118),(1538,1819512527936544812),(1539,1157494381789184064),(1541,544992731664121864),(1542,1035947774888738918),(1543,120960574849172),(1544,115465402853049207104331808),(1545,11806488233050628382752),(1546,923346236781568105),(1547,108312969494662),(1548,10805444672),(1550,1157565304919687264),(1551,544988885588361264),(1553,13134824933800324931652),(1554,21104030014093391959346481739516624959),(1555,14496292935),(1556,14093884496543492988990),(1557,1603340298196131908),(1558,1720444884026376251),(1559,224855832674325),(1560,1585320401255948368),(1562,66800826171964430826479758),(1563,111227706096945661955858512),(1564,13577312602188096593959),(1565,277332120402588641210264829996),(1567,1837537923575791694),(1568,135254830129350),(1569,1531274456948449348),(1570,1139547059999326328),(1571,119860593524904),(1572,1117011468535513208),(1573,127008090226824),(1575,77380661402830224773333190),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,1576329145188327502),(1580,122609774608468),(1581,136903963353236),(1582,1139532209276231701),(1583,1153060607593439420),(1584,122609238278208),(1585,61151911480016112704235382378468868142),(1586,111225787599528250737033264),(1587,38388006967746290856239157),(1588,12986944723789791100945),(1590,127008492798118),(1592,119860593524848),(1594,972891882479747205),(1595,118761216065669),(1598,135254427451599),(1599,972891332254245000),(1600,8412688191692588777604),(1601,8412688191693260423366),(1603,29319919527918515347783700),(1604,131407076245695),(1605,972890232742617221),(1606,91881941247319434204643361),(1607,14093884496543895789647),(1608,7748821341412801958706914821677089),(1609,7674638264415596716172),(1610,6493974569610130817159),(1611,139654017458350),(1612,1842000837849948164),(1613,544988887534764064),(1616,121510330744944),(1617,15385134050510751096882),(1618,6287809451552621450102222394589188),(1619,33853944789819434383802372),(1620,135254830104711),(1621,1396172513696170031),(1622,108210888628098510292271182),(1623,13208337187768711651407),(1624,14093884491595489370191),(1625,1441187618913361937),(1626,140202431152326),(1628,1531279404817883141),(1629,1067471872701530248),(1630,307042076882518952194490089516),(1631,4464580493531580956704),(1632,1531292598890307652),(1633,14020088513050138124341),(1634,9445746397715736682656),(1635,1153045214162182304),(1636,314474553079800153585719410768),(1638,66800826099900788803485832),(1639,500916249433740747871160036878566971506754),(1640,15680241429891399876688),(1642,125355600846953),(1643,855780147206504593),(1645,111225344855152483302244369),(1646,14496620639),(1648,126455112474729),(1649,9335178527112722612397),(1650,61151627840759837748313717404443615249),(1651,129757876101284),(1652,135254427476166),(1653,99517077823622),(1654,15973802213),(1655,136905171460325),(1656,219908701585491),(1657,136904701509828),(1659,122060287320199),(1660,140200551743650),(1661,15385147558008279416877),(1662,127008694272147),(1663,4686036011203349512284),(1665,38387896273771601955954735),(1666,13134590746619634556964),(1667,572025880273862718),(1668,17114652897),(1669,1531276106215890964),(1670,1139540463332327612),(1671,1387155418501308469),(1672,544986138151632964),(1673,1585320401457225760),(1674,972894630789054597),(1675,207262103019558),(1676,15906668685),(1677,169328817643540),(1678,990910679573217413),(1679,12987016787981436035104),(1680,1697926884815781926),(1682,459403448962834436),(1683,1387177410411634741),(1684,4686036006802551218229),(1685,140754200043689),(1686,14497210503),(1687,120960776315013),(1688,8191286722713437462673),(1689,25692072022796618007199776),(1690,1031448024491663524),(1691,7231862348606625349765),(1692,1148557009912447198),(1693,1013431976714764433),(1694,93090977756411752675164204),(1695,140203236540623),(1696,421971239011997594219998423206643347464245),(1697,111225344864161882050388047),(1698,1013430876934627488),(1699,15973802210),(1700,113945944521174806136946767),(1701,127008760995975),(1702,13503521126143398363185),(1703,127008090243270),(1704,14020088505352482988085),(1705,1387176309222187044),(1706,14905446628856040955950),(1707,15369674900),(1708,1135006070466060309),(1710,1153045214430691535),(1711,77380661420849021262217422),(1714,1008905279020638229),(1715,169334790332452),(1716,6896281737547621379734303440125972),(1717,14093884498193834369086),(1718,16980287693),(1719,1585329197751713809),(1721,13134550211474074664996),(1722,98963563388949),(1723,1441205211435089968),(1724,572017632392921147),(1725,1315079681447600149),(1726,13134550210374361653293),(1727,1720444884026400827),(1728,626473226154834526316784681105),(1729,1143999526496927870),(1731,15089936610131060293671),(1733,1013431976714698912),(1734,12544240880419606790149),(1735,37783396443433098956726304),(1736,6494042131851214160008),(1737,95669055668379),(1738,2292174757820739162940200808988716),(1739,9335043388883439091857),(1740,1711436585126060123),(1741,1711436585125765173),(1742,18777495616067495222851165422361100332),(1743,1139532215585603648),(1744,891808944829300871),(1745,13134824933800324931682),(1746,2150158270771006118243477641109550),(1747,1067465824917815432),(1748,111225344864159681416142893),(1749,762601290481541892260386742322),(1750,544997681681260576),(1751,13577312605488242360365),(1752,14093884496544566591535),(1753,520012275326686678888104799910442517905468),(1754,1139548160517701825),(1755,115464222261428487545389103),(1756,111225861386506744799698991),(1757,11364509455477562056708),(1758,762659319474213650280048918532),(1760,114362497957957),(1761,279807698175895012607363776544),(1762,32947139582506186584784942),(1765,614081130122143145027645145104),(1766,9445872502353861918882),(1768,3023169),(1769,111225344864161882049978405),(1770,111225344864159680141066285),(1771,9482747976646218530880),(1772,13208377720715449483311),(1773,123709890871443),(1774,1013431976446263389),(1775,139100905013300),(1776,14093884496541143916583),(1777,13577312604388730724400),(1778,12544168821172140580869),(1779,1148555360443424943),(1780,1153045214564909149),(1781,1153060607929073880),(1783,136352328261685),(1784,314474553079606475709112295444),(1785,77078245480481431733387424),(1786,129757741392005),(1787,9150598490336890830968),(1788,2576145827664243249198766473297964),(1789,2535563671855448907461402672087084),(1790,102762421355449467036540948),(1791,1585329197751697425),(1793,111225344864159682556985361),(1794,1032472219045813338982746308628),(1795,11806425167262682431505),(1796,932341890627543176),(1797,762659319474267695125717221380),(1799,314474250589892651970080489509),(1800,111225344855152483302383633),(1801,990879888884990013),(1802,1787984032748314628),(1803,37480611406061045989883941),(1804,37480611406062145702838309),(1805,1112504567017406611),(1807,837764099563708551),(1808,1026943868463816800),(1810,14316060564865128243204),(1811,126459139006569),(1813,932333093527847048),(1814,12987016787982040031264),(1815,32038969482772917231403012),(1816,123709689569413),(1817,2150158270771006118239079124811820),(1818,1000352269977598010409617891360),(1820,139103590523025),(1821,122060489080992),(1822,1031443075212312709),(1823,932340241360101512),(1824,67128589932964404224782479367636090912),(1825,15089945617330784911409),(1828,124809201172684),(1829,1153060608063275196),(1830,1035926878462746676),(1831,1035951067718557792),(1832,207261498900500),(1833,1148541615004549232),(1834,1139532216055480488),(1837,515041393876433066745964642444),(1838,1000352270494138392211066626080),(1839,8117526762517664243845),(1840,999912929481719953),(1841,1013423728363831441),(1842,1000352270494138392211066683424),(1843,4103816276144165833428108442931840525166870593),(1845,881497936615941464543983828997),(1846,11806353092076257009681),(1847,891805646093164679),(1848,1387141674538803220),(1849,1013428676568686728),(1851,7859123705255805616180),(1852,96725429056282854917668884),(1853,67102393535080832861208718),(1854,5132068671379934140420398895186082),(1855,756683909819277361),(1857,106115288703088),(1858,65894242622850078675615876),(1859,14905541226988338266156),(1860,224854557204489),(1862,122113314206249757130063904),(1863,119860794556561),(1864,1144034166146474110),(1865,435580207154399965940830382033066099327008),(1866,224854557499413),(1867,92918531563632),(1868,13134568226422339477509),(1869,1035933475532513344),(1870,125909249695949),(1872,1026926276277772352),(1873,4686017987456105152544),(1874,123706333732928),(1875,911162256773433678778197188645),(1876,911162256773433678778197352493),(1879,33853833920188962826453008),(1880,139649251549247),(1881,210015244501051),(1883,17114800353),(1884,114855037223830736656498795),(1886,1135042911152996548),(1887,4464598511778985189444),(1889,135255031431375),(1890,140752589545632),(1891,9076870067984168173734),(1893,140754468741336),(1894,16980385985),(1895,14093884491595690663998),(1896,1589821251701178373),(1897,8032775134194596109512938606673952),(1898,102762605831901251879157780),(1899,76473708738658527365038268),(1900,2150158271677774314969489882882095),(1901,122060287819955),(1904,500914421643819640010504582637496452988972),(1906,135255433986211),(1909,1148540514217656372),(1913,4686036011203483729982),(1919,15089995133836673368108),(1920,4686036011203483730014),(1924,32038895664264827462058000),(1925,210015244632123),(1926,2576175538829759688598220408610874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720617 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec4308be516e5 0xb34167824d051e 0x1ee437f885f10c6 0x1eb43ba87af1222) (w 0x38c2eb87b50f3a 0x180401788690122 0x106c6b6889c851f 0x368c0b4433b87ba)) (q (w 0x14144a281470b1a 0xc6c192886109a6 0x217c0488eeb082e 0x50c43685c901c6) (w 0x1f8c41c805703b6 0x16345fb447583d2 0xf6414a84ff0602 0x2dcc128824f0e5a))) (q (q (w 0x218c42b84d317de 0x244419d885b10be 0x1d6c3d687750f5e 0x50c43685d70f6e) (w 0xbc434809101c6 0xa3c0ef81e50c02 0x2c6c3178d46849f 0xc941a0841706ca)) (q (w 0x124c40145058b92 0x1606127885d0a6b 0xdac1e8850510c2 0x1ebc488847506ae) (w 0x21b42eb87ad0eea 0xbc43480910286 0x1f8c41c80570c02 0x1416131828f03d2)))) (q (q (q (w 0x50c43684f90b01 0xbda2c0c36b06ae 0xc9459083410616 0x20141e8858110c2) (w 0x7a43f1883900ae 0x160628283e5051e 0x347c1278d3f10c1 0x16045e1858510ba)) (q (w 0x216c28285b907c6 0x175c3db875b0676 0x21a4048814310da 0x982127c601005e) (w 0x22c142805b0196 0xf2c1d5857f010e 0x18f42de83e31786 0x17244028eeb08ea))) (q (q (w 0x1dd43d789110bea 0x20e402b81db0f5a 0x50c43681e90fc6 0x15c02e8a94810f) (w 0x1f1414e808707a2 0x7a43f18839049e 0x2442eb828f03b6 0x21e300802f10d2)) (q (w 0x21b2065c4cb0c29 0x254043424f894e 0xbda043c14310da 0x1741e88c8b09ea) (w 0x1dd43b9840f0c26 0x2de443685cf0f5a 0x24440280fd0fc6 0x21c42a80e310be))))) (q (q (q (q (w 0x1804017886907ca 0x27dc5c9409581f2 0x3846c080bd0162 0x50e02e847b07a2) (w 0x2f44a189f71585 0xf2c03680ef01ea 0x1f8c6ef81431786 0x201404a840901fa)) (q (w 0x16d4043885501c6 0x3e41ee83e307ca 0x218c42b8182812b 0x21b432180cc84c3) (w 0x32e425b847f04c2 0x25b442a87570776 0x173c3db875b0f5e 0x217c0488087012a))) (q (q (w 0x21a41ee885b01c6 0x1aba066c601005e 0x6dc31086b50412 0x12b44dd85930172) (w 0x16d4222861b0a6e 0x984759836284c3 0x2f2c34b86ed04f2 0xe440c788350dc2)) (q (w 0x218c42b8bc30ab6 0x1e743d6893307c6 0x1edc3ad8d1f0f6a 0x111c07180910b9e) (w 0x16d430d83dd10b6 0x1114158886d0522 0x21c42a8095019a 0x986300802f10d2)))) (q (q (q (w 0x29843f181070285 0xa441f285b5100a 0x2442e787b70eb6 0x21a404a83dd01c6) (w 0x21c42a8601005e 0x351c3e8409584c2 0x25425685930abe 0x173c3da879d0b72)) (q (w 0x14dc158886d0122 0x16d406684450c36 0x180401788690522 0x5c204ac08710aa) (w 0x217420f864f0196 0x215407185b5012a 0x3b3442a4095810e 0x2d9c27f40cb810e))) (q (q (w 0x32fc5a58524819b 0x1f4422282e50d9e 0x16ac2e587bb10c2 0x2444499879d18fa) (w 0x17543d787ad0f6a 0x217c048886310ae 0x10a4065885d01c6 0x2e144368391100a)) (q (w 0xbc43480951786 0x58459f41438c02 0xb4c0d5861684c3 0x31f41e5806d0b56) (w 0x3f46ef87e304fa 0x254043885501c6 0x20145e180cb10ba 0x50e519814301f2)))))) (q (q (q (q (q (w 0x12d429b84450c69 0x20941da84830736 0x2de4436872b0fa2 0x218c42b886109a6) (w 0x1dd41b5808710aa 0x1edc3ad87ad1266 0x2442e787b50f3a 0x21740a180e310be)) (q (w 0x180401788690196 0x21b20a1c0951302 0x21540a18643048a 0x18040178869010e) (w 0xa4423d8b3c8357 0xdac2698825076a 0x11fc30988610fa2 0x218c42b840f1302))) (q (q (w 0x24cc3ba81ab012a 0x173c3da879d0f5a 0x217c04880cb10ba 0x50c321886d01c6) (w 0xbc434808710aa 0x17c478441438c02 0x323c07e85991872 0x2d2c41280cd076a)) (q (w 0x21b43e886cf0a06 0x2154431885716f2 0x134c20d885b010e 0x24cc3ba87af1222) (w 0x1e743db875b0f5a 0x217443085cf0f6a 0x38c42f80910196 0x50c300802f10d2)))) (q (q (q (w 0x3a405e8e5a81c7 0x377c23d805d01c2 0x35bc3f1810b07a2 0x1d6c402847f0c26) (w 0x21c42a85cf0f6e 0x21a404880cb10ba 0x25420b8601005e 0x38c19280e30b96)) (q (w 0x3fc3d3408790ce 0x2560288b8c8123 0x32e26684cb0991 0x38e04e829507e1) (w 0x1f8c25382b716e9 0x353a074c0f901fa 0x3fc7514143865e 0xc1c23b83fe8357))) (q (q (w 0x106c193840f0c26 0x26fc2c9424587ba 0x80e6be820284f3 0x251213ec08710d5) (w 0x39da147c5d90a32 0xb4e12282b18156 0x11dc30942e59aae 0xcec4db86128677)) (q (w 0x104421e8e1a8677 0xc3c3cf840f0852 0xcec1ee8805048a 0xf7420183dd0802) (w 0x110a19dc3dd14be 0x2f0a01ac3ff006a 0xcea1b1c48b0922 0x364c07742d385a6))))) (q (q (q (q (w 0x4140338b9d1b42 0xeae0c982cc8677 0x29c2044c0670111 0x10260fa89f71562) (w 0x357a169c41b05a5 0xac4200443d8bf6 0x11141ee841b048a 0x95c0ea8a26848b)) (q (w 0x1c8a0eac5f50c6e 0x7a41e1831d0e02 0xa3c4de8ad10726 0x14e42f485610a32) (w 0x144c19a8bc684af 0x170c26b815f02c6 0x26c00d89b4851f 0xf4427a42b1957a))) (q (q (w 0x27dc15780ec866b 0x1e142a440ed820a 0x168c17343938cce 0x116c1a5845488eb) (w 0x116e00b878688ab 0xe2004c0091055 0x2a422d44f58152 0x10bc51244ff8146)) (q (w 0x18a40db858d073a 0x1ee437f82c70c56 0x18045d687ad1266 0x292c2f48cc306ee) (w 0x6de3d7891f04da 0x288a282c24d1b89 0x2c343048db306ee 0x17a4305842f0bd2)))) (q (q (q (w 0x1ebc48f87b90dfe 0xe742e887ad1266 0x5a1bbcef31626 0x8bc0a08229041a) (w 0xe240d489448a4b 0x152605982c88353 0x18f2071c0e307f1 0xc562f3859d062a)) (q (w 0x27fa2adc3e50f3d 0x18222c0cd4d1296 0x162613782c7032a 0x3ca308c9df07e9) (w 0x12341744613817a 0x12360868e6285d3 0x143230ac41f1ab9 0xabc062450d8b86))) (q (q (w 0x3e086800e818b 0x319a086c4a30871 0x12a451a44399a52 0x18d62938cbc8953) (w 0x11f2357c3cf1249 0x149c1c943a5874a 0x11f629385048727 0x2232282c5291875)) (q (w 0x44420446d58bea 0x1c8e0bb8ed88813 0x78a3c2c2eb1b55 0x2edc76941e38e46) (w 0x13062e184c08e47 0x18a3c3c0a5136d 0x147447348038012 0x2edc5cc481991fa))))))) (q (q (q (q (q (q (w 0x3ae2415c3f107e6 0x9bc659488d8a4e 0x2fc05d8496913b 0x2d5c0cc8a2e914b) (w 0x247c3dc867704e2 0x38c4545491b8f5e 0x2bac20f8171092a 0x249661780b682e3)) (q (w 0x2b3249bc19109cd 0xc4427949498bd2 0x172c26b897a934f 0xcd602e833492f7) (w 0x2c624d8c05b01c1 0x8fc58449bb814a 0x273e31a8592937f 0x28cc26383c91819))) (q (q (w 0x30324e9c4730212 0x274e4e984910916 0x274c24a8109019d 0xe6437949d3883e) (w 0xe5c1ca89828de7 0x246e48d85d2872f 0xd124eac23b14d5 0x3741c649df82be)) (q (w 0x171424a8109019e 0x26741af438d8842 0x3b0c1e48c7707ca 0x1714419838d063e) (w 0x28e21c6c4950842 0x320a419c0fb03d2 0x34ba1c1c33d0706 0x197434d49f188da)))) (q (q (q (w 0x35cc0118af513e7 0x10a24ffc91109a6 0x2fc4e54a07819e 0x283607e87fa9397) (w 0x24ea181c3090605 0x105a49dc5fb017e 0x283e1f185cb093e 0x287e1848da709dd)) (q (w 0x38ba511c0f90f4d 0x3492512c0010562 0x3b1c20b4a278002 0x289c00c8767065e) (w 0x35fc0a3847f0abe 0x2dcc5ac8b3b1d66 0x239c2e588f30326 0x6ac4798a2510d6))) (q (q (w 0x28e436d894b0d26 0x24cc07f87b90dfe 0x29223b3c5d70f5a 0x204c19080150022) (w 0x18642d585b50bee 0x280432c8757088a 0x1b743ca836b1a9a 0x52c00c86a30d56)) (q (w 0x35fc61481471a4a 0x1d9c5b982511676 0x187c15f85cd0956 0x1eb449989fb04c6) (w 0x252c0008a250326 0xa9436d86ff1472 0x6ac2eb87b90d26 0x181a409c4f901fe))))) (q (q (q (q (w 0x16044e180c708a2 0x17a477982671852 0x427c8813018f 0x1b6c4a587af123e) (w 0xa943d6893313f6 0x1ee437f8a390326 0x16060d580ff0bae 0x1ebc48f8001018d)) (q (w 0x27ec3dc86db1296 0xa942eb87ad1266 0x39bc3f840c78326 0x353460681e9065a) (w 0x1e3c36e879506d6 0x52c00c86a30d56 0x35fc61481471a4a 0x2dcc51982511676))) (q (q (w 0x211c5ac80c70ece 0x1eb449989fb10c2 0x252c0008a250326 0xa9436d86ff1472) (w 0x6ac2eb87b90d26 0xd12063c58101fe 0x146c75f432d8646 0x1d9e14f82c88b03)) (q (w 0x24442a38d7d16ad 0x361c3ca4547923e 0x12d459c85988f1f 0x1ed43ce87b70eb6) (w 0x1ae635c889a9027 0xb4244dc0ff1755 0xdb435a89c30e0e 0x14e42768a0085a3)))) (q (q (q (w 0x32e08480ca8e0f 0x32a512c1091605 0x1ad2065c421092a 0xf942084a2786d2) (w 0xc240098363145b 0x1dcc193885f0622 0xf5402b8345068e 0x1bfc3bc88330fc6)) (q (w 0x20e43ef87db0faa 0x21b42f485df0fa2 0x108443380cb0c8a 0x1e0442a802f0b8a) (w 0x1541a340cb8b9a 0x245421443638622 0x177432b8eeb100a 0x32c01786010b8a))) (q (q (w 0x3bac20785cd0f02 0xbc30085dd0cae 0x17343c080cb0b8a 0x58c1bf84f68bbf) (w 0x58e18489db067a 0x1dce6fa837f06c5 0x1dcc00983e515b5 0x195c2ef8163064e)) (q (w 0xbc30082230bba 0x32c2e6878110aa 0x28b400945df8b8a 0x1dce02a8c748027) (w 0xc9c33c824f0025 0x1e0442a802f0636 0x1772009c5c50b9a 0x103c253824f8cae)))))) (q (q (q (q (q (w 0x4c43049db8b8a 0x1dcc009c9db064a 0xbc30085cd0f02 0x1dce2ef885f0196) (w 0x18042e687810025 0x217c009c0cb005e 0x9bc74649db8bbe 0x14042b18a090dc2)) (q (w 0x247c3ba84ed11c2 0x1e8c3cc87970dfe 0xc6c269851919b6 0x15414d834310c2) (w 0x1f8c08081e913b6 0xdac3b983d106f6 0x32c42e885710c6 0x14e42e6878110aa))) (q (q (w 0x40601785df10be 0x132c221825f0b7d 0x21b42fd83e30b8a 0x215401788610cf2) (w 0xc5212fc5cd0f02 0x1f242df8607039e 0x1da43b7844f0eea 0xbec1878bf710b6)) (q (w 0x3bac2fd825f068e 0xf8c28c867910da 0xc94214886109b2 0x32c42e88050636) (w 0x17142e6878110aa 0xbc2ef885f0a72 0x73e02a80070202 0x2fdc3b8875b1135)))) (q (q (q (w 0x2154065885d0a32 0xbc29c85cd0f02 0x1034775865684bf 0x17343c085b90bba) (w 0x1714065802f0c02 0x15e465a800a805f 0x218401784eb0982 0xc3c1d9885b04be)) (q (w 0x73c1a1834505f6 0x4042ef885f00aa 0x219c2ef885f0026 0x152c11940139072) (w 0x4a017c78d06aa 0x11f430540138846 0x18f2065c5e91486 0x196a080c4170a16))) (q (q (w 0x113c13e41cf8bea 0xdc4303425f896e 0x102218ac451096a 0x201404180850996) (w 0x11f60128304810b 0x167c41544d99a16 0x32a275c2330c0e 0x1ebc48f82a50556)) (q (w 0x4c434844f0ba6 0x2524495885e8b7f 0x219c2eec08710d6 0x16fc3d78d07123e) (w 0xb4c42d844f0ba6 0x4c434808710d6 0x197c3cf45bf90ba 0x19e62df89468bbf))))) (q (q (q (q (w 0xadc0fe80950bbd 0x3f407483b30fc6 0x2a0425384b501f2 0x1d6c33c886b089e) (w 0xb4c42d85d30f6e 0x16fc436883910ba 0x97a3b7c01310d2 0x21a42e987b70eb6)) (q (w 0x32fa12fc0ff0026 0x97c42d8859048a 0x21743b7885501fe 0x1c1a12fc01310d2) (w 0xb946d6885f0d6e 0x21ac5ef8bdd10ce 0x1ebc37f891f010e 0x9142eb88990f72))) (q (q (w 0x215c431885b10b2 0x215407f801310d2 0x3854391424590ba 0x1bfc07f8dad0a72) (w 0x174c3d7891f0f72 0x2741198c4310ce 0x226c1ca827f12ae 0x215c431844f084e)) (q (w 0x1a4c07f825f0b7e 0x1ebc48f896d0f72 0x9142e987b70eb6 0x4c434885d10aa) (w 0x14e45f0424584fa 0xe5413f809d10ae 0x97c3db875b1756 0x25b42138863089e)))) (q (q (q (w 0x1ebc48f867910d6 0x21a42e987b90d26 0x914169885b0026 0x35f464c42e590ba) (w 0x167428f8bb30e0e 0xb94303860d09d6 0x2eac1ca827f013a 0x97c42b8863084e)) (q (w 0x216c33c886b089e 0x24444b687b90d26 0x1edc3ad87af123e 0x217412282d30ba6) (w 0x256a172c01310d2 0x19e4435844f0166 0x21a412282d310b6 0x13ae42e82e50026))) (q (q (w 0x97e12f847f0bbd 0x2ac40d78d9301c1 0x164265808500d6 0x97c028813d012a) (w 0x13ac29b853910be 0xb9407c80e9056e 0x20146ff87e303fa 0x113c2df886d1072)) (q (w 0x1d6c42d867910d6 0x91416985d30f6e 0x219c009886910ba 0x2562fd8af2810b) (w 0x212074c3610879 0x107c50342458212 0xb965038b2684bf 0x2014122841f122a)))))))) (q (q (q (q (q (q (q (w 0x21b42e480850926 0x16640ca8f08848b 0x37742ee443d8b26 0x1ebc48f841f0d5e) (w 0x21a443380850ba2 0x1fa2265c2450026 0x91400988691256 0x13ac24a84ca89d7)) (q (w 0x156c76144cb810a 0x107c357846b06c6 0x1fa426b85cb1a96 0x21400988691072) (w 0x2a2a1b1c2450c3e 0x201420f86af18ee 0x112c06544eb810a 0x260c23f84ea8ab7))) (q (q (w 0xd8c2e887ad1266 0x21a4265827d048a 0xb4c42d44eb8026 0x914155855a85a7) (w 0x1bcc11b85068ab7 0x260c169855b0f42 0x1eb448f87751266 0x174477982210f5e)) (q (w 0x13ac43087d11c9a 0x214255885710c6 0x17a4009886910ce 0x3bca169c24504fa) (w 0x4c43487d11c9a 0x91416982a504fa 0xd8c2658ef289d7 0x9f416982a509d6)))) (q (q (q (w 0x9f60098869048a 0xf4c21442d3864a 0x107c1e783311d7a 0x1dd4395885f010e) (w 0x21440285d70f5a 0x218413e831b10ce 0x21a41698e4d048a 0x111406543318026)) (q (w 0xcc40438ad710d6 0x141c0a487af123e 0x1f7c42a8085021e 0x1dd4280859d0c52) (w 0x1f4413e831b1266 0x39342eb87ad10c2 0x914009886905a6 0x21668b85d48027))) (q (q (w 0x4a043c3990a01 0xdcc53242458516 0x82415486b284fb 0x264448c428b8be2) (w 0x2ac42048d9085a7 0x129424f8b6a8663 0xf404083b086c7 0x20602e8362807b)) (q (w 0x250c040810501e9 0x2a7a265c81d00b6 0x2ac43b085ff041e 0x1ac0338b6b031a) (w 0x20744a184cb00da 0x132e02c805d00b6 0x282c10780d9153d 0x2dac0c687610bfe))))) (q (q (q (q (w 0x2074036806b00ce 0x20402c805d00b6 0x366040810501ea 0xf404583a30085) (w 0x63415e81cd038e 0x96a01ec81d19f2 0x207467c803d030e 0x2dac05f80ee807b)) (q (w 0x20402e8105007a 0xf602d80d90996 0xf43b080bb01dd 0xf60408059020a) (w 0x96404b80d70885 0x6343b083e704ba 0x1ac03380e716d6 0x20406c803d00da))) (q (q (w 0x207402d805d00b2 0x2061598ab0807b 0x25e15a8cb11795 0x27dc0fd89430c25) (w 0x36657e8ae281af 0x31c2073c7110639 0x11c42308e53198a 0x133c24588c681df)) (q (w 0x3a20c3cec50992 0x113c1f941c7893a 0x2ac052845a839b 0x96e055893884b3) (w 0x1d3212ec9711099 0x202c22d42b3813e 0x11dc75e8c7c857b 0xf74068830d1942)))) (q (q (q (w 0xe7c03d43a38836 0x2bec08183971306 0xf64229844f1a82 0x6c0108e0507f2) (w 0x36ec0f680270562 0x1ab434e86990d7a 0x246413486b10d6a 0x1f7448d809f14e6)) (q (w 0x25b434486930bd2 0x1b6c3d689330f5e 0x8142e987b90cee 0xf9c1d188b887cf) (w 0x227c4758e27107e 0x359a1d1c8fd11c6 0x132e69a89750252 0x13ae4c482691455))) (q (q (w 0x81444f88eb0f7a 0x16fe24789ca8ab7 0x1cb41eb8bb50ab5 0x11b426588d709a6) (w 0x2f2a265c205084a 0x17a448d8b13062a 0x1edc3ad87af123e 0x16c45aa43158ba6)) (q (w 0x156e05280bb174a 0x26742ad825b08b5 0x2fe22adc41b07ba 0x1ca425a84b701fa) (w 0x3acc18a86b50892 0x2324647855b08fe 0x246c44f88eb0996 0x24cc2f487dd0f5e)))))) (q (q (q (q (q (w 0x19dc3db875b0f5a 0xf9a265c5d30f72 0x22e404f891909d6 0x1f7433b83a30996) (w 0x174c48d85e90f72 0x81444f88eb11fa 0x37aa1d1c8ff11c6 0x302a1f3c41f0c9e)) (q (w 0x1143fb88c901fa 0x51c0b4805707ce 0x241c59d89b308fe 0xafc3ee887d0496) (w 0x24cc30088eb0012 0x4a404f86db0f5a 0x19dc48c8a73032e 0x70a125c5d50f72))) (q (q (w 0x6ec2b7814916ba 0x2ff445c43e78556 0x29cc265c09918ba 0x132c10c44eb9372) (w 0x2c52265c2051232 0x3c2c125847f0ab6 0xafc70b8251120e 0xf9c499860111d6)) (q (w 0x1ed436d87ad0eea 0x132c275820511c6 0x92e2ea87b90cee 0x23ea2d8c2b10cc5) (w 0x70a125c84d0496 0x15bc0a481c3971e 0x3c2a2eec2ab0376 0x177470b8b3b09f6)))) (q (q (q (w 0x19dc49984eb0996 0x1ee43d687b50db6 0x180410288eb0ba6 0xafc47f83a30496) (w 0x92e12e88e311f6 0x34bc3c3841508b5 0x106c1ee8b851942 0x177e50589c68747)) (q (w 0x32d42ffc5fb093a 0x328469783a318e2 0x2420d83dd170a 0x138c27b88d68747) (w 0x14dc4b683f905f6 0x26d44ad87af0252 0x23f422786798ba6 0x45407781868d5f))) (q (q (w 0x1abc4648c1d083e 0x2de41d188b9013e 0x61e1348d1a81df 0x97447d80ef0495) (w 0x22e404f86ae81df 0x105c1eb81cc8497 0x2ee445c84a7013e 0x174c3d7896d064a)) (q (w 0x23ec5bc85c711fa 0x5c21d1c0ef04ba 0x232460e81718012 0x35021d1c0ef0746) (w 0x33c1f98c710722 0x1ebc08a86db12da 0x27c16985d30f72 0x10345ea83d71172))))) (q (q (q (q (w 0x23ac2e5832515d6 0x125447e841f113e 0x5c647f81710c9e 0x1b9c62a8eb304e9) (w 0xfcc1b980270cc6 0xdce0cb821507ea 0x11fc7598e0f0569 0x22e41b983d7082e)) (q (w 0x132c2e583251772 0x227c475860109d6 0x1ebc4b687b90cee 0xdce2e987ad1266) (w 0x23241b98bb90495 0x3bc1d188ff02e2 0x3be12e88fb057e 0xfe401384e3194d))) (q (q (w 0x1ebc4b689b512b6 0x172436341718ba6 0xdce23489b68497 0x8b460b802d067d) (w 0x10a46388edb0792 0x2b221d1c45b0012 0x13fc06783a308c2 0x4c5ac84950512)) (q (w 0x107c087880b01de 0xe1407e852e8747 0x186c349875b0fee 0x11ec3dc87b7066a) (w 0x127c32985d318e2 0x10545a6847f094a 0x13fc1c58327133a 0x26446488fb0012)))) (q (q (q (w 0x4c144884d1006 0x3a0c12e83a301de 0xafc60c80ef0026 0x13ae4878ed48997) (w 0xedc00883350fed 0x3a2441a452f8722 0x227c475852f17a6 0x1fda297c44d088e)) (q (w 0x315419d8663008e 0x28cc29784b908fe 0x113c22688fd180e 0x23ac00480b709d6) (w 0x250a19dc327113e 0x3f43fb89d5173a 0x3a5c13d88d70676 0x18c1c5809909fe))) (q (q (w 0x1a4c14480090476 0x1d6c3d7896d0f72 0xafc60c85d30f6e 0x132c20d88b916b2) (w 0x97447d83a31192 0x3d2031c0ef0026 0xf2c4a18011093e 0x3b4041808b00b6)) (q (w 0x3b60268067066a 0xc440a080531a6d 0x2d6400480ed08b6 0x18e031884c81df) (w 0x1ce212ecb2b16ad 0xbec049427b813e 0x10941b9433b8a6e 0xe2e0cc821c86e7))))))) (q (q (q (q (q (q (w 0x152a1d1c27116ae 0xf161b883c50f16 0xd7a265c429082d 0x27c459402b8056) (w 0x161c1d78ac286bf 0x343a0bec17d192e 0x56445c452f84ca 0x108c4ca454b91fa)) (q (w 0x1ace2508e3a8d5f 0x5a363c38d1199 0x397239cce5f1582 0x26ec00b474d98a6) (w 0xa4c11447619a5e 0x1dc623c8c5a8edf 0x1dce21183250981 0x1e0619584a5082d))) (q (q (w 0x25da3b7c0990edd 0x2a923c5c46708f6 0x143c3b9479f8152 0x22fa3b9c42307d2) (w 0x11944dd47bd9772 0x1f8e1208b088fa3 0x14e4488891f14fd 0x5fe1ee817e8fd3)) (q (w 0x3a32401c26d1a35 0x2ac00b480584c6 0x50c00bc77113b2 0x20e61528df0903b) (w 0x104a42ac26b1bf1 0x215e2e183250846 0x2166522814718d9 0x2eca42dcb171665)))) (q (q (q (w 0x113c29c891f15ee 0x108c287892090bb 0x12e4217845890bf 0x218631f81d488b3) (w 0x218e03582bb01e5 0x1d963e783350ec9 0x218c06d805b1391 0x1f3c19a835890cf)) (q (w 0x21a67188c7686b3 0x21ae00989bf10bd 0x3a1231dc63b01e9 0x2417a486d8016) (w 0x125e008849685eb 0x22662388ddb08c2 0x89224bc015092d 0x17bc3d048c78ace))) (q (q (w 0x21ae211886a921f 0x18a2436c01110d9 0x1f2c3ec86071e1a 0x12da48ac5e90002) (w 0x41c07a492b92f2 0x251e5c7818a9273 0x25c6233847b092d 0x215a23ac475130d)) (q (w 0xc944aa84c10b72 0xbca42bc42309b6 0xf740bf8d1d0286 0x108c4ec84230012) (w 0x108c4f7414388f2 0x108c32689ee92eb 0x25e61328a5092ef 0xa94528809b1a49))))) (q (q (q (q (w 0x215a4c3c2050002 0x207446b41438286 0x1aba40ec3dd0846 0x108c584830d051e) (w 0x25dc40e8b090486 0x2076211886b0426 0x108c67789550421 0x215e0a1881d1162)) (q (w 0xcac1d389df15cd 0x19341218cef10ae 0x20744588b0913de 0x108c43582130286) (w 0x108c4aa84bc8287 0x50c4ba863f0ee6 0x325c65a84968287 0xa3c0a78345074e))) (q (q (w 0x1f9c676897b02c6 0xc620b1cb09064a 0x5400381630fa2 0x2ca40af86ae851f) (w 0xcae43582130486 0xcac25ec7e31241 0xa3e2e185e3051e 0x2c32b83251969)) (q (w 0x58c0a1832b0632 0x170c2f184bd13de 0x2c1ef825a8657 0xcac147832905ea) (w 0x57c68a840a8017 0x2c772851302a2 0xa3c25e82430656 0x170c2f1886b0426)))) (q (q (q (w 0xa3e42d81548017 0x195c28687e3074e 0x27bc0058d3f0642 0x1e4a005c1430b86) (w 0x170c63e4143893e 0xbd424f8e4885eb 0x16e42e18325081a 0x110c04782f28643)) (q (w 0x2a179c3ff1a3a 0xdf4679400b8642 0xa6a190c30702fe 0x2c5848b2902be) (w 0x125a005c85f0a1e 0x2bac19083dd05ea 0x33f417c415f8016 0xd3412184c1009e))) (q (q (w 0x21ac10985c30bc6 0x21a40b1815f1902 0x57e192800b15d6 0x2c0af865113dd) (w 0x159c5e5400b8846 0x1f7c4d2888e82bf 0x261a0b1c5e9054a 0x9b40b189af037a)) (q (w 0x18cc6af416381fe 0x14d40b08a588487 0x8fe11f801282c3 0xa6e6018935175d) (w 0x366c1cd812d05a1 0x341468189bd0e76 0x158400085390e56 0x1e743ea87791222)))))) (q (q (q (q (q (w 0x247c2f48acf0fae 0xb4628c8c030fa6 0x282217ac39b1289 0xbe62ca859b06de) (w 0xa82190cb870f75 0x34142ca87110322 0x1db43ce8cad1ad6 0x1f1c3e48caf1266)) (q (w 0x134c4a4893d0f82 0x146429c85610bb2 0x11b44dd432b8bd2 0x33c6a28496869b) (w 0x9b404f883886df 0x12f663b845a8817 0x130610282a514a1 0xcb624b8b690659))) (q (q (w 0x24f43e083bb1051 0x158429c8519159a 0x2092286c5e909a6 0x143422884ad04f2) (w 0x14642698c03191e 0x9e62b085390bd2 0x15842d48d950449 0x4ac489450d854a)) (q (w 0x982287c1e50a7a 0x98624b8429094a 0x13241e7848b188d 0x122e762841f099e) (w 0x100229ac5c901d1 0xd62fb8463006a 0x1322231c2890025 0x43c2158cc71132)))) (q (q (q (w 0xf3c51245c38ca2 0x331c2e1848f188e 0xf3e328810f0856 0x36ea2e1c76b1805) (w 0x27da2ecc6690d3e 0x191c5cb81270bfa 0x1f2450089fc824f 0x113c4c2860707b2)) (q (w 0x25b41ec81cc8bfb 0x300c2e187d31402 0x7ac2fe853f18a6 0x1adc35a86ad0d7a) (w 0x214c2b085e90fba 0x2004424883d024e 0x113c0058847057e 0x9c4131809f0fc2))) (q (q (w 0x210c42682b304d2 0xabc54f4127879e 0x2282144c2890416 0x3f40938013047a) (w 0x49e1e788430846 0x270c48a875b1a3d 0x25743ee84830902 0xabe22785610bd2)) (q (w 0x9a41578b4110a5 0x4c15985c504e2 0x20f40938223047a 0x108c00588471092) (w 0x49e42683cf1086 0x2d3a11ec6db1481 0x35c61a42af8846 0x3f442140d781e6))))) (q (q (q (q (w 0x1b462340f3879e 0x17f623b84651586 0x18ce09389271081 0x3cc3f083a50bf9) (w 0xb5423b8465188e 0xf3c30088011286 0x18cc07c81271082 0xe9425280d685ab)) (q (w 0x3cc62387e100da 0xf3c400847708ca 0x3e409388410c02 0x200407640d785aa) (w 0x1d7407c80fd0fc2 0x35c62d89bb0156 0x21041e788430846 0x10a403c40d7824e))) (q (q (w 0x11dc232895d08fe 0x15844218801088a 0x214c2f4800b108e 0x49c42082af01ae) (w 0x1d7206bc84d079e 0x26ec62d80ab0aaa 0x108c093884101ae 0x9e449a894881af)) (q (w 0xc0409682e681e7 0x160c0e58028824f 0x2cfc03683e505ee 0x311c21484a518fa) (w 0x1782014ce8f1002 0x35c42882798c9a 0xb9e2cf895c85ab 0xe3a1d2c5d3109d)))) (q (q (q (w 0x11dc18380d10ab2 0x27dc253873c879f 0x1f84088805d011a 0x213440083b30782) (w 0x142c4bd455590a6 0x338460a8ac50682 0x12d4409847f19aa 0x29541e78841089e)) (q (w 0x7d40fd89f7056e 0x44402e808d03b6 0x213c2e488511002 0x7d63db875b05aa) (w 0x2104183841b068d 0x7d43f08dff089e 0x7d63db875b10a2 0x12e4420847f1749))) (q (q (w 0x1f846ff80fd089e 0x17242aa81f507a2 0x174c3db875b109a 0x213c4298b7910a2) (w 0xc1c60741f585aa 0x113c05b88410132 0x7ee6ff80fd088a 0xf3e23b841b0f0d)) (q (w 0x142e15b84a70cbd 0x44402680530eba 0x7d402281fb0fc2 0x1d6c3dc8693109a) (w 0x2de442885d30f6e 0x7d616a884f10a6 0x12a20fdc1070a15 0x142e62382b7020e))))))))) (q (q (q (q (q (q (q (q (w 0x142c15b81070d65 0x2cb20fac85303ea 0x107c266450b8766 0x7d442186490926) (w 0x254623455590a6 0x192425f837d021a 0x214c0fa88430aaa 0x7d442186490916)) (q (w 0x210c15f8ea510a6 0x524513409583ea 0x7d627183f8821b 0x17dc24f899d05e5) (w 0x106c6b68bfd188e 0x20044288e5507ba 0x2b412342f39082 0x98c4228ab31aae))) (q (q (w 0x37fc50889490fc2 0x12ac32985e91002 0x1ebc48f861f0c02 0x21342e987b70eb6) (w 0x91e16a884f012a 0x11fc0098d490629 0x33542ad8b7f0a72 0x111422480d1108a)) (q (w 0x17a4424883d048e 0x213c04a884d0ba6 0xd343ae424785aa 0x27c41238843084a) (w 0xc561238843084a 0xc54123880b1085 0xbce1f482f3048f 0xbcc3b0841b1a59)))) (q (q (q (w 0x214423c841b109a 0x25341fa4247848e 0x1ebc17d896d07e2 0x210c1eb85d30682) (w 0x5542c284cb162e 0x21044008849107a 0x135c2e58325048e 0xd841ab83a7075a)) (q (w 0x338467682110722 0x187c16a884f19aa 0x37f454b42f3812a 0x1ee433b85a50b46) (w 0xc5604f87af12da 0xd3629e8dd309cd 0x2f2a25fc2471081 0x159c2c584b5088e))) (q (q (w 0x212441e862b0c4e 0x1edc3ad87ad1266 0x14ec04a851f0ba2 0x155616a884f0a7a) (w 0x17c42f786230a99 0x16645e48a2a8a9b 0x85c271812d0a9a 0x1ee433b8849107a)) (q (w 0x1e743d689331222 0x168429e853b0f6a 0x17443d785550be2 0xb5442780950a3e) (w 0x15a45e485988a77 0xafc424853b10fa 0x1ed43ce87ad1266 0x17442aa85f10a7a))))) (q (q (q (q (w 0xb5442780950a3e 0x1bb413a89168a77 0x17bc2f8853b1402 0x212441e85550b42) (w 0x17443dc8677057e 0xb5442780950a3e 0xb5c421453b8a7a 0x12fc29b88510a76)) (q (w 0x38e462342d78a72 0x88441544bf9466 0x1ebc48f896d089e 0xdac1e08cce8a77) (w 0x28cc25f8c470fc2 0xc7c420853b10a2 0x120c2ce85a3048e 0x36442285010902))) (q (q (w 0x211c426872b0ac2 0x24cc3ba831b107a 0x175c3da879d0f5a 0xc9416a884f012a) (w 0x153604f827e8a77 0x155650083c10df1 0x1566423800b109d 0x211a056c0ad0025)) (q (w 0x213432a85610016 0x2d64596458390a6 0x35dc3f081db1d1e 0x28aa2fbc83b1c0e) (w 0x247c5ef85f70546 0x1d7c3aa8ed10dfe 0xd6c424883d0976 0x113c07f881b0cea)))) (q (q (q (w 0x213442082d51076 0x4fc0e4435b90a2 0x1d7418580530072 0x2d64675810500ba) (w 0xecc1e087e1082a 0x2134211885306b6 0xb54428844f0cea 0x187c12740399082)) (q (w 0x171425582d50072 0x11dc0bf40398846 0x2ad201cc039060e 0x32407a413f894e) (w 0x10a45dd40c981ee 0x171440080dd188e 0x379a01cc0390846 0x311a07bcb850b6a))) (q (q (w 0x10de21b835b894a 0x862106c20d0025 0xb3c0da8e791c66 0x112451445f78592) (w 0x19c45245fd8bd6 0x123407880f50882 0x123624c8c468883 0x12662b48bc50b31)) (q (w 0x1ee437f8aa10599 0x354a311c7b50f3a 0xdc1678cc30322 0x155c1c7403784d6) (w 0x4ce0998012871f 0x4a113c2270025 0x8a400946339212 0x8b611680128453)))))) (q (q (q (q (q (w 0x2c2117c22f0025 0x2a400940b18426 0x28e05180128153 0x4a053c0a70025) (w 0x4e4009423b8476 0x82e10580128273 0x4a140c2810025 0x504009413b8276)) (q (w 0xa5e14b80128283 0x19d2326c9d10025 0x2a0c009465f8426 0xa4e14980128ceb) (w 0x4a357cb1d0025 0x2bc00946f996b2 0x1cee5e68012815f 0x4a3b0cbff0025))) (q (q (w 0x2dfc009476b97b6 0x1e1e67580128ee7 0x4a1fdc3fb0025 0x15f40094793965e) (w 0x1eee3fa80128afb 0x4a3e8c2131ac9 0x84c6ba47e39392 0x6b60d680128fcf)) (q (w 0x22323fac9c50025 0x84c6ac48138426 0x13d627a80128427 0x4a27fc4ff0025) (w 0x3bc00945258a4a 0x1e7e3cf801281df 0x4a3b7c76f0025 0x219c009481d90ba)))) (q (q (q (w 0x4e14480129053 0xa261808a051311 0x20ae00e801b1525 0x20e645d800b1165) (w 0x32b242bc4d7134d 0x1e8242ec4d30ac2 0x17a4314890d073a 0x1eb4499833890bf)) (q (w 0x125a19cc7b50f3a 0x45a433c46508ee 0x77c4e0486b8cd2 0x3b4468f488d8292) (w 0x14342418c53106a 0x355413282cb0cd2 0x2d8404f8d3312fe 0x9345e28da49143))) (q (q (w 0x9746a485951b32 0x1ed43ce87af123e 0x1eb449989831de6 0x9762f485d10442) (w 0x171c31e81cf0c71 0x58620f8160839f 0x1fa21e4c3c90935 0x8cc6fd89c305fa)) (q (w 0x1f8a24dc539123e 0x312a31ec29315d2 0xa0411647e9883e 0x1be415e42818416) (w 0xc442dd81b89213 0x33c3c981410c66 0x50620f81091212 0x13341e48aeb0a69))))) (q (q (q (q (w 0x37dc26741b98926 0x3b1420f890b160a 0xecc1e08dca899b 0x14d62e48c40899f) (w 0x18ce41488630525 0x96e1ee841b04b5 0x1e4e1ee841b1709 0x42414c53904b9)) (q (w 0xc9c20f8585164a 0x107c69782bc90c7 0x107c1ee8401014a 0x14e47138cfe8803) (w 0x239447488d111c6 0x161400a490b91ce 0x56200846908ba 0xff419f8cf70055))) (q (q (w 0xff6031887e8057 0xac201830f0579 0x125c1e484290922 0x11741ee841f0012) (w 0x5600a840108d2 0xae22f846f0851 0x34da15ec195126d 0xf3409c80510062)) (q (w 0x22643b1879f00da 0x14cc3f5800f1346 0x22bc08486f91172 0x22d42e880c7036e) (w 0xc645982a5110e 0x209c676855f1a0d 0x210445982a50062 0x2c5428e8ef28063)))) (q (q (q (w 0xa9401884f91172 0xfe413e81708063 0x2e6a0b8c5e9089e 0x6060c087f916b6) (w 0x6de4ee896d1441 0x7bc03283bd003d 0x9f660889c280cb 0xc3e1a58ca70465)) (q (w 0x1b5c307877b06b9 0xf361528a450ac2 0x212079c44f01e5 0x35ca200c1bd0382) (w 0x2a5c27389b9028a 0x51610284d30a36 0x290a201c5a10c11 0xf7c436445d92e6))) (q (q (w 0x2ac41843df87c2 0xd0a052cd57014a 0x294186841b063e 0x3732052c0d110ce) (w 0x11e4068430d8cb2 0x117e1e5849687c3 0x20ea123c2471075 0xedc0f74469853e)) (q (w 0x12e46898a0103c6 0x1aec5d2847f0bfa 0xdc23486670d6e 0x3fc44782cf036a) (w 0x1ee43db86ff0eb6 0x9b44c789dd0ba6 0x214c04a85c91076 0x54421883d1092))))))) (q (q (q (q (q (q (w 0x654609827c806f 0x36dc4d484510892 0x9b45258cc301fe 0x24cc3dc86ff0bd2) (w 0x174c3db875b0f5a 0x544218037048e 0xd6a01bc849107a 0x1b43f041e3893e)) (q (w 0x11dc3b942478762 0x78c214828684fb 0x9f601b880104fa 0xdc13e84650ee5) (w 0x11e4428403792e6 0x26743d4427d806e 0x9f45fe8d1d03c6 0xdc428841b170e))) (q (q (w 0xd4206403787ba 0x31f44f181e3092e 0x10741ee8801170e 0x78e01b884f0b8a) (w 0x78c01c80151085 0x210a01bc037109e 0xf2426241e3892a 0xa1e2e0886084fb)) (q (w 0x1bfc243800f0fc1 0x292c22788430fb6 0x210460187d3123e 0x123c196400f806e) (w 0x1f841ac804d1a76 0xe442188011066 0xcb605184ff0c02 0x34ec02e843f0919)))) (q (q (q (w 0x39406f88330fc2 0x9b4084842b065a 0xe4007884304c6 0x180441d8119109e) (w 0x1f544fa87db0dfe 0x464427400f9806 0x1f544fa800f01ae 0x98c169400f9806)) (q (w 0x213c32783fb0c32 0x35e01b884105aa 0xe6c1dd871f0639 0x37e28e85610b26) (w 0x210c06f85371b69 0x2b8c06c85e701ae 0x1ed43ba89330f3a 0x213c28e85d10f5a))) (q (q (w 0x35e41e884905aa 0x24cc06cceb10c59 0x158430f81190f5a 0x187c2b080d881bf) (w 0x27c132821881b3 0x99473841198b4a 0x16540cd82c6865b 0x1be428542c783ca)) (q (w 0x33411a850d0232 0x212407f8b67044a 0xdc4208561107a 0x20cc3f085090cee) (w 0x80442741198dfe 0x214406b883b01be 0x76c08c4235801e 0xb1c11a88431aee))))) (q (q (q (q (w 0x1de43ce875b1d62 0x1f543eb87d90dfe 0x158430f80d90fb6 0x3c42880d71076) (w 0x3fc75885908233 0x48442185610c3e 0x37c42785c50846 0x3c42880d71076)) (q (w 0x245c14b400f8232 0x189c37785a104c6 0x3e007884c81af 0x9246d68e930fe9) (w 0x25441d883d1092 0x4140e440df8b9a 0x1d72029c05900a6 0xf5c1fa40df81be))) (q (q (w 0x124251801d0996 0x30bc5d18c0b188e 0x210441e8801064e 0x46634185c9006e) (w 0x98c14b809f0bed 0x37c2a980528393 0x38e408c81c91dae 0xecc1da88511402)) (q (w 0x12e454087e1088e 0x3fc6b78d1f096e 0x25b43ad884d19c2 0x1ebc3db86ff0cee) (w 0x21242e685d30f72 0x13e401b8841107a 0x3c04a883b10a6 0x154462340538956)))) (q (q (q (w 0xa1c49784a3093a 0x2004029884f0072 0x752029c00f10a6 0x200432085c90926) (w 0x124c20f870881bf 0x71c30a8c468233 0x4662e484f90232 0x1f8408984931b15)) (q (w 0x1ee437f883b090e 0x213c4268ce10ba2 0xf5427c81190c8a 0x213441d84870fc2) (w 0x33842e887b90dfe 0x464322884f09f2 0x9b4124814083ab 0x2144249883b03aa))) (q (q (w 0x25406f81190c8a 0x14c421800f10a6 0x17ec1f185be801f 0x37e13682d280a7) (w 0x39208cc2a711e9 0x326a0a0c0590152 0x113c005884f01fe 0x28ba0eac0371082)) (q (w 0x2dec07a42358322 0xa74421875b1ade 0x174469088630f6e 0xebc0a3815502a6) (w 0x25ec19282f30422 0x135c51b85cb19da 0x25430f884d057e 0x3c020a9c00b109e)))))) (q (q (q (q (q (w 0x25467682f30abe 0x54c428800b109e 0xf8c0618a0282a7 0x18bc2a98c47031a) (w 0x2c32c8ed71a7e 0xa146e684d7146e 0x25ec67681d11002 0x30e007884702a6)) (q (w 0x2bac20f83c9051d 0x55619285cb09ae 0x20ec0ea80c310a1 0x211c0a981551086) (w 0xc94507400f801e 0x200415f830c8187 0x41c49f861a82a7 0x20ec57084170b6a))) (q (q (w 0x311c69f83af02a6 0x135c23f8801146e 0x744192800b0b96 0x30c0aa897b19da) (w 0x88461240c3801e 0x341c240848308ba 0xbcc42685e90ba6 0x213c41e8849012a)) (q (w 0xdc420844f0016 0x25b43b781cc82a7 0x105c3d785bd07ae 0x54c32f82490ba6) (w 0x210c0618851089e 0xc940aa855f03a2 0x11fc4008ced12f6 0x2c42785cb001e)))) (q (q (q (w 0x9ea061c0371082 0x1ee433b809f1096 0xbec0948a9282a7 0x55604f84ef09e2) (w 0x12ac703829d039d 0x3ac406a41cd8016 0x98c56e41d18c3e 0x179c32586190992)) (q (w 0x15846b5862910a2 0x1e8c37f82d51076 0x187c75887971266 0x75616a883b0842) (w 0x158424c8c3906b9 0x1e743d689330eea 0x77c2cc42498f6a 0xb1e1d587c4851f))) (q (q (w 0x33c62388a500e5 0x34ec1c8880b0212 0x1e84007847f083e 0x113c229842f1086) (w 0x2104007883d1092 0x4341f94073806e 0xe6428385010b46 0x2b5c1e4842d090a)) (q (w 0x1ebc4b6883d1d4a 0x21042e887ad0eea 0x21243568749006e 0x1ad46298eb11086) (w 0x8846b5824d0556 0x187c41e88490ac2 0x182c0cd87ad1266 0x1ebc48f8a430bd2))))) (q (q (q (q (w 0x3c039884d0ba2 0x742039c0c3108e 0x16d420f840d0636 0x213430d8ed70b56) (w 0x1c3418e410d857e 0xb041ca86ad01aa 0x2cdc2c98db91d52 0x21246bf810d0a6e)) (q (w 0x1eb449985cd08fe 0x98c2e887b50f3a 0x32b2086c84d0ac2 0x18a4356859d0e1a) (w 0x6cc1ae41d1985a 0x93443e4221978a 0x64c1ca822103a2 0x1dd44248b370b26))) (q (q (w 0x1ed43ce87ad1266 0x2192186c5610ba2 0x186c2f38629049a 0x43418685370336) (w 0x2124131884d0ac2 0x17443d68933001e 0x1cc42880c3108e 0x1c3439080b4821b)) (q (w 0x2d635686b70c6a 0xc363d689331e15 0x210c1accea515ad 0x164c0f583b30782) (w 0x1ab405a86bd166e 0x1ebc4b6883d061a 0x1dd42b087b50f3a 0xdc42085d10f5a)))) (q (q (q (w 0x21240e88eb11092 0x1eb449987750c3e 0x18d205ac5610ba2 0xd241ca8593061a) (w 0x17443da879d016a 0x36a429840b58ac2 0x11f41f9435b872a 0x209438285a307e2)) (q (w 0xd762b084ad18aa 0x210c56b8a2306b1 0x6544b283b306ba 0x25b441e88490a86) (w 0x1eb449987750f5e 0x1ed43ce856106b6 0x65601b88410ba2 0xd6442183bb06b9))) (q (q (w 0x6542c98ea90766 0x25b441e884906b6 0x1eb449987750f5e 0x21042e887b50f3a) (w 0x18a20cac561006e 0xdc43ff84350556 0x9241108395166e 0x20f42b08195016a)) (q (w 0x1e743d689330eea 0x43442685d10f6a 0x30c423800f09b6 0x1ce0618ce100e6) (w 0x11fc05ac5b90821 0x213c2e28423001e 0x2afc007410d80e6 0x1cc42785c50846)))))))) (q (q (q (q (q (w 0x38f40168962832b 0xb465d42218622 0x13bc11084f30852 0xf8c66e82f70622) (w 0x108c086819507ca 0x11fc4008073109e 0x3a742144073801e 0x13cc0168343068e)) (q (w 0x200418883e30b72 0xb44ce82f6805b 0x3c23f880107ca 0x214c007847f1262) (w 0xe4425f402d80e6 0x310c04e8702821b 0x20f4424895704fe 0x21320cac0371082))) (q (q (w 0x136c25681950776 0x1ee434987af12da 0x25441d80ff0ba6 0x210c211884f00e6) (w 0x886007802d083e 0x12ec223844d12ad 0x3c41e88490442 0x20ec20f884301fe)) (q (w 0x1edc3ad8073012a 0x213c01b88410ba6 0x14c2110c02d0846 0x4344268ce11cfe) (w 0x1e741ca889b10a2 0x174c3db875b0f6a 0x20ec06180371082 0x108c4278073012a)))) (q (q (q (w 0x3c016841f1086 0x1c4021400f8442 0xdb404e8a30805b 0x9fa021c3f107e6) (w 0x1f82038c3f906da 0x76c59680e3077a 0x27c1f686f91472 0xecc241804300e2)) (q (w 0x1d6c25d8b67096e 0x1edc37f869312da 0x21242e987b90f5e 0x3fc007844509b6) (w 0xa2021c0371082 0x24ac3f08cdd020a 0x3fc30f8445158e 0x108c007847b08ce))) (q (q (w 0xe442685610b8a 0x10c427800b108e 0x30fa014c61f1d62 0x20f40ca834b185e) (w 0x25b43dc869309b6 0x3c22284b70f5e 0xdc42087b70eb6 0x3fc25b839500e2)) (q (w 0xa400784451092 0x1ebc4b687b90d26 0x21042e987b70eb6 0x3fc25d4043806e) (w 0x1d6c00784450086 0x8b2021c5d30f6e 0x61401c407394d2 0x214c021884f0187))))) (q (q (q (q (w 0x1e1c07740298052 0x1f84085880101da 0x3c222884d1bfe 0x213c2e987b70eb6) (w 0x10e014883b05aa 0x158464787011959 0x2f1c09888470d36 0x9c2cf85a305f6)) (q (w 0xfe40db8129032e 0x10c04f827b07e6 0x2134007844509b6 0x24cc3ba87af12da) (w 0x213c04a85d30f5a 0xbcc01b884105aa 0xb12014c0291076 0x10e2b0859f16a2))) (q (q (w 0x3c2388461188d 0x210c2c280291086 0x113c4a4400f8052 0x15d4656402990a2) (w 0xe0a077c70d0f22 0x200423884610852 0xd4c20f800f006e 0x213a086c493083e)) (q (w 0x191429c859b0ce6 0x211c07488510a32 0xf2473f8aeb05d2 0x124c08683b307aa) (w 0x21340078845083e 0x187c04a883b0b92 0x70412685da81d3 0x1e9c2cd85990a62)))) (q (q (q (w 0x1e743dc86ff1aee 0x1edc3ad84b90f6a 0x3a3a086c0ff0bae 0x21440868e7f1466) (w 0x33543ab844f088e 0x21340078845107a 0x187c04a883b01fe 0xdc42080e91086)) (q (w 0xe9c64441858766 0x2c01c89e11a72 0x6540c2884e832b 0x61625380e91086) (w 0x30e07480c31085 0x4a4656858b1a09 0x264617873b0e26 0x21243ab827f0a9a))) (q (q (w 0x1ebc488896d107a 0x134c3db875b1a3e 0x1ee434987ad0eea 0x213c01b88410bae) (w 0x20ec07f800f108a 0xb1c4768b72832b 0x132c11b8e8d07ae 0x1c3408b831d0712)) (q (w 0x20d436e86e1185e 0x134c5f28195088e 0x211441e88011092 0x1ee433b86ff001e) (w 0x1d6c68f87ad0eea 0x210442785d70f6e 0x180441d80ff006e 0x6561c8836106ae))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,26911195140),(4,163),(5,2040039),(6,1013430323420225680),(7,1876136),(8,119860593524871),(9,137451907014708),(10,1843413),(11,9335174016365799456881),(15,84634842762105703742160901),(20,940910598382202758609612054613),(21,1139534415615549602),(22,932353985658028167),(23,555403963680349886941672969790262272868396),(24,7821991513133123534913),(25,139649050722388),(26,5131999341297973902823682334802054),(27,1745064),(28,138555176583265),(30,125354057506916),(31,113260906021007),(32,999908531435208839),(33,7748766908019973905983496598118483),(41,17114603739),(47,7231902889799566033029),(49,1581168),(50,27771653583887028659818675534532577547838044766213),(56,6896712543703496560643748416192532),(57,841856052795360005665344487476),(60,136904097571014),(62,38387859393794253418905662),(64,106115691421858),(66,544992733677658150),(67,108202919607636519910367311),(68,7674638256168252833927),(72,4464580493529634537520),(73,129757741613093),(74,12953387134),(75,63473212944555885574409613688323981356),(81,10000425012),(82,136354811519096),(83,117107988783156),(84,10000310324),(86,14295408692),(87,9408979024651333074996),(88,954845044417790005),(90,135255165747416),(96,139104932896981),(97,17114800296),(98,1139516821147631763),(99,38387859362269055960227905),(100,122058542588046),(101,940872817863762158181337694254),(102,32705024239316114157085090920425913444605721329696),(103,1013431976446238880),(104,15369732309),(106,124826276857169123924820030),(107,7748643116132403840887018452926549),(108,115458614451225134589788225),(110,16510574808),(111,563016479579578421),(113,102762605791365006472347716),(115,27179728967),(116,17114603688),(118,869283799262961799),(119,7951590967784878995428472892538926),(121,2576175538829649066693219771392066),(123,1148553159406903471),(128,631424986976108392360879571111),(134,20106865606054122343806072642825887792),(139,8194856082979735404887902930714644),(140,14093884491595489222703),(141,2089173),(142,218259904036963),(143,13245334269153927553118),(144,1139547611433017560),(145,1148554808472903864),(146,945901049773382152848377651260),(147,257522057164249040121491521541),(151,1315079681447600132),(152,1315106069726666756),(153,95119098552372),(154,224307217989731),(156,92919806599220),(157,125905424130100),(159,17114800341),(160,8117414157132810461236),(161,1008928925903585376),(162,107605761685043588171735076),(165,161635054764071),(169,13909408041459511631908),(170,102770058924568306241937461),(171,126455515504774),(172,563003285440045109),(174,9335174032858675683497),(175,2576145827664243249198766473338924),(176,140204712968417),(177,4686036000757250531381),(184,517285692485822864636649854917315421110292),(189,1806001728584532012),(190,9372022446524028158097),(191,136903963353284),(192,614076596539639125725982687248),(193,38387305919409498479935492),(194,17114472616),(195,1387177408666705940),(196,14093884491596093177915),(197,3911169142677341306919),(198,102266259734690),(202,2821381868600373476243409431948148028178489441),(206,864788446912512165),(209,9408979014205570556066),(210,121510330744965),(212,60819442221795472521859221434713882694),(213,4686017987458252677180),(214,77078356079875578978795572),(219,15384998935372755279892),(220,1153061707440652448),(221,170427658133519),(223,148439304757263),(225,8620969961438410949266135018946574),(226,126455716831366),(227,1153061708850053339),(228,3568538501681615303416248743172880613727805472),(230,53174292435174848449253266631527243793),(231,631424382218050680967256342718),(232,520010942184143745670125379492119543398444),(233,572015982051573810),(234,7484825705897299204389339128537191),(235,16040902799),(241,14966653024),(250,102762716512365694136131604),(253,17114341523),(255,12986944728737727643665),(256,16980582625),(257,484579704875981214395804131905206527238148),(261,12550823988),(262,12013690932),(264,139654017622222),(265,1134975281522974741),(271,869299194305118384),(273,2039992),(274,38387453493361538668937248),(275,846777896962129972),(276,846777896961998900),(277,213861857525859),(278,846774597487591476),(279,846777896022474804),(281,1711436585126027349),(282,1387141674136117293),(285,106115288604724),(286,238048428597286),(287,136901614182452),(289,77380661420849021262217415),(290,139101174472756),(291,71939277558301698171404304),(293,17114554584),(295,76776087826073664387481792),(298,130870721258093759498174490),(299,2576175538829538377218829278871617),(300,14295408774),(301,1745029),(302,2576175541247758991868556340953154),(303,8302034752146697896096),(304,981903479714103441),(316,16980582593),(317,1697907642758242340),(318,9445746397716005208280),(319,6896712543703496560642099014533140),(320,102815344263220),(321,216060880781411),(322,139100905914530),(323,9408979025201693687970),(324,102770058316503180099354629),(325,1878070867628875802),(327,111225344864159681416273967),(329,103915527094324),(330,3911092595229719101444),(331,16980090932),(333,38388006967746293205286972),(336,14905541226988472623148),(342,14462814842529937571886),(343,17114800321),(344,1261074419674251269),(345,563003285440004149),(346,1720444882952806462),(348,16980385937),(350,13134550210374361554989),(355,96718530149646271223537696),(357,15089914069593136472110),(360,314474553079791145836574654517),(361,66526158225461),(362,16711688360),(363,477895634218035709086056300597),(364,17114579157),(370,77077323035184757726265504),(371,38387453493361539474415648),(372,1148557008301678808),(374,14020088513050473668653),(376,76170776127303093832450181),(377,12953387113),(378,7464813133368156222544847806701647),(380,500914421643819640010615308132436888911916),(383,12544168821175965876229),(385,1031437027898433672),(386,1459221259950268420),(390,207266465562683),(391,7707625168251068814067339037605892),(393,1031446924510216389),(394,1697912591500353589),(395,4464580493529634553916),(396,1026937276964839556),(398,21878128711),(400,633901773896604304574244364498),(405,314474553079791145836574638145),(406,1387144423317872660),(408,544751954929962657785800917128),(410,112710680453255),(412,113945944534685604750417968),(413,125901396811813),(422,911231467481445198121057140781),(426,15053020595190753755202),(428,1013430876397436992),(429,111225344864159682423021613),(431,1035944469373296661),(433,125359292514404),(434,1139535514053419196),(435,126045163959114853190877234),(436,222656809418773),(439,8302034753247485034656),(441,123709353992340),(442,277330607732505452550421839888),(443,172884214037719771400932070998304895778876),(444,126941195970631135958433804),(451,923346238124064922),(452,13208413748962578186278),(453,11363685274753373151252),(454,138555177050236),(455,76472675594879163092541580),(457,37480832969673354212917292),(459,1720444885033164879),(465,114859316629765052390809620),(466,25234964648),(468,563016478237302820),(476,12987070831176427241489),(482,33853944789822183766851600),(484,15101280465),(486,38387564205356125113458726),(487,14295867539),(489,135255031505112),(493,213861052088403),(495,117112150016204),(496,16980418773),(499,1052357243690982083009507115055),(510,917568),(512,544996584786927663),(513,1711436585125773363),(514,139103322153108),(516,8117436684477937098892),(517,4686036006803759177781),(519,14899937478),(522,17114529927),(524,1148554809278431448),(531,940937193163787259717503000608),(532,119860459266210),(539,122610379227304),(540,4686036006804967137333),(541,4685950410921437724716),(542,61146779990770191806619569453269368848),(544,8302034751046582272145),(554,1567320846489067604),(556,479138177808791629217784604360470814015520),(557,9798992004),(558,572025880273846364),(559,119860794851473),(561,12953559092),(565,9372054001961546662086),(570,257522056684557133011378012180),(579,1441214007528095761),(581,1153045214430298272),(587,14631420108),(589,4649875533854591027643909413584288548213080108),(596,140201625632928),(606,972891882010067078),(608,4685765761686911057940),(613,9076798003243237605538),(614,1153057859149496440),(615,5030473384961714991453310915715153),(618,13208413752811003355174),(620,841897153395224078634550132805),(629,7140250011752362946806673410621460),(630,1711436585126076507),(634,7231862344207974834228),(639,10000318516),(642,33854018585804027250196524),(645,792725903193022545),(647,34156213151735781605679149),(648,130857387475110),(650,8458064417648051617995524340817952),(658,69217939977452939333476404),(663,1387155418836852789),(664,13577312602189103489072),(665,4464621029774571585553),(666,140202632454342),(669,896322439993950305),(674,1878069770868924493),(675,126035202730826948493983789),(676,1441187619047702549),(677,9298113837849777807413),(678,6896712543703496560642099014705184),(679,13429788191944442740780),(682,279806488991789448601098330116),(684,11275272294),(685,1818837),(686,9372080965826292457557),(690,59485184138906111196473273614839693356),(697,945896811412502722554310058062),(699,13503584176538181550126),(702,1112492474402897972),(704,544994935452770372),(705,9482770506743413014639),(706,1843407),(707,139654017433774),(708,114859759342613973703311405),(712,2576145827361974932342054689685536),(724,4685936917165254262831),(727,238048294379556),(728,14647975868945930821664),(735,137454054760658),(737,314474553079777631738687881296),(748,11363644756101494644740),(749,279807395833728110513388732462),(750,128462463042712374295805999),(751,75566055071195378360795268),(752,2097401),(754,135254426509395),(761,15053110685878018850874),(767,9408830389919772065924),(769,37783470306992030017298452),(776,25692699239116721896062996),(777,999903583431557262),(785,7646782891502649991184493312344096),(793,631416521395998292612352188468),(794,37480722248663321169739820),(796,1153061708313116862),(797,8818543570814785159302),(798,631415917375819353564583698484),(806,1153060609606778932),(814,26105888772),(816,26374324228),(817,26642759684),(818,172884213875458018691234231915361341915180),(819,1751958533056086060),(820,27179630596),(821,27448066052),(822,1032479775865302696979031826500),(823,15385147558008749203476),(824,563000536660975669),(826,864795043981426740),(827,3547445),(828,37783396479476740926119956),(829,36284957532164),(831,3252489),(832,1878068121400131637),(833,3350793),(834,3318031),(835,3350799),(836,3547409),(839,1265547233580154912),(840,3514649),(841,3547417),(843,3350811),(844,3318049),(846,3252517),(848,3350821),(850,3252519),(851,3285287),(853,3350823),(854,1769972931565568044),(855,1022420481855488052),(856,1783483730447679532),(857,140202430939296),(858,1819512527466643500),(859,1842030525603495980),(860,262470492258846274375257702404),(865,3350833),(867,138555176222816),(868,139653480751310),(871,911231467998003576728762228781),(872,1878051627853185044),(874,9408979001010155683988),(877,3547447),(878,14499618272979467206722),(879,14794766178158820032578),(880,14942340130748496445506),(882,3219773),(886,3350845),(888,38085074315869460290191404),(889,1720444885033148487),(892,1204276),(895,3547457),(897,54980682227716),(898,3252549),(899,8276163990502839726534314276036674),(901,3187055),(903,3252551),(904,3318087),(906,222657145110611),(907,218259098599507),(908,14610298737421724516418),(909,126045274639577095753859122),(910,224306412552275),(913,980563370873363775201135149088),(914,544997683828891695),(916,3318097),(917,13208440776058035019846),(918,1878068121400131634),(919,3219821),(920,3252585),(921,3318109),(922,1441221704109490224),(923,1400670067352027156),(924,66498779238544705485586545),(925,74960485212600413229056052),(926,140202632241312),(928,202317321011280),(930,13134644792563942072388),(931,3318111),(934,435582533445409076593525453312685498605600),(935,80273342496875),(939,4464580493531446640672),(941,3514721),(942,92368775725188),(944,77380587498732847335899188),(946,65289558289039295534735424),(947,1441187618913476640),(949,1139542110049198132),(950,3449189),(952,139104932765844),(954,3383655),(957,3481959),(960,135255434084559),(962,93090977841985094202859570),(964,3285357),(965,1139532215988371540),(967,13540410107939457957927),(969,17114505423),(973,3023157),(974,3481969),(976,32040076422541273222185026),(978,1860053722890649650),(979,4464580475937112850464),(981,1117012568181407864),(984,1697925787183579228),(985,544994935452770340),(989,8275535108499664051701074276909108),(990,139653479907412),(991,544992733543440404),(993,1873533183275270176),(994,4464580475937247166496),(999,118761014304901),(1000,1008859098793811989),(1006,572024229797994543),(1007,1720444884832075841),(1009,1148513574035144756),(1011,61578355843093),(1012,127008694206600),(1018,139100570148916),(1023,307042076661112988414421516332),(1025,1387177409069359124),(1026,122113314548527179852423200),(1027,4612231016111485501508),(1029,1843335),(1030,309517654397566402960363356180),(1031,311995045965466587571887415362),(1032,1135032458745421929),(1033,14020390255875379257397),(1035,2555863416549102285388901706727490),(1036,1135033558257049705),(1037,4612194975767178092576),(1038,69289741610123846512237058394652581940),(1039,62871226962398830050476096),(1041,12544236376819979419652),(1043,1026937271394050132),(1044,2576175541247758991867456695083074),(1045,102770058244427991660699653),(1046,136348636741648),(1047,136354408792184),(1049,1441221707330756625),(1050,123314344747336099095494722),(1051,1720506457818898526),(1052,116556286443604),(1055,126451958227045),(1066,172882219992887137873398128228162129575989),(1067,127008962281605),(1068,93700274415803792303333429),(1069,9076838540038333137031),(1070,886463600268612827767148159054),(1071,7748194943147759593633509854953534),(1075,14832804046),(1076,1013429777422925957),(1077,6247244631740855199444264256962564),(1080,19647258416744840498020384),(1086,37480611406061045989883948),(1092,923334691372802184),(1094,38387564200831633758478368),(1095,11806479210458210877493),(1096,139102718173317),(1097,7674768869354546274440),(1098,138554371571901),(1099,4686036011203685048382),(1101,12987070831176964505665),(1102,1441220604597739537),(1104,11601929382714598245977085738667296560812044697632),(1106,113263389139078),(1108,15384967400829514850324),(1110,77380587498732848208527522),(1115,11363649248705133256724),(1123,314470925711982435748956061728),(1130,115460939060763134205345854),(1136,1711436585125814331),(1142,1860040527677202491),(1144,227056332455986),(1148,891803995416363143),(1155,1720444882952626235),(1156,15100575796),(1157,76776087821561268934590556),(1158,1720444885033271358),(1159,314473948358581881094189711426),(1160,3416421),(1164,169330495422517),(1165,572025880273395757),(1166,3383607),(1167,3416445),(1169,572025880273715260),(1170,15090697706923750588424),(1171,17181909205),(1172,14093884496544566927422),(1174,1130524467246309524),(1176,140202632478930),(1177,3383679),(1178,3137917),(1180,122058744250510),(1181,77078097834466849771208864),(1184,1157562001754161216),(1185,106115691282594),(1186,13208364209916567396422),(1187,7748648029806600979625441287831591),(1188,14020097521898996146268),(1189,1396185711593791535),(1191,77380587534779238151618708),(1192,1157565308677881920),(1193,1157494381789249600),(1194,140204713124056),(1195,38085074455495893286748226),(1196,1148557009912299708),(1197,4612231013362102345748),(1198,38387896273767753061204000),(1199,314473646385412920766806753312),(1200,4464580486932766097461),(1202,111225640025578959729721392),(1203,4169401061503622692881),(1204,91268995678343),(1205,16711852167),(1206,3416405),(1207,29319919527918515348176916),(1208,16980353230),(1212,19647332230744382502076436),(1213,15504023718),(1214,2892097),(1215,4685981937217804017684),(1216,15503917266),(1217,1720444885033402462),(1220,11363649242107861958661),(1221,2892085),(1222,990910679573217485),(1225,563016480385048643),(1227,1720444885033402430),(1228,9445881522749269713084),(1229,1387177408666705956),(1230,14899937415),(1231,1720444884831944769),(1232,1720444885033271361),(1235,125909249327237),(1236,544971293066657824),(1237,544971293200875552),(1238,38387453479834795660148768),(1240,8117414164280642846865),(1242,66524010545172),(1244,169328347742228),(1245,120960776315027),(1249,262470492037476332793191841836),(1251,109412279795844),(1254,3088693),(1255,500916249433740747871159991840370332123180),(1257,139103657795686),(1259,14093884491596093440062),(1260,139102718173331),(1262,3416373),(1265,135254427451527),(1266,118761551667347),(1267,77378373745322217581068448),(1268,38388006967746293205270608),(1269,29319845709414273399390228),(1270,3514709),(1273,19663437828),(1274,3449209),(1275,869296994543485073),(1276,1711436585126035507),(1277,1720444883154198590),(1278,15680241429891399680048),(1279,1032473428635801309758768971797),(1280,123314603042287727034376258),(1284,279808000370424893023302664236),(1286,1134986279256858657),(1289,1391681012522254396),(1290,1445688469291941908),(1291,218257487437833),(1292,1396185707835703334),(1293,9482747966750613733440),(1294,4686035995257544867872),(1295,1031448573240721544),(1301,3911007013090755969028),(1302,135254830153875),(1303,169328817643556),(1304,32040223973969267557703684),(1305,2072795),(1307,139103590695117),(1308,1441221704109391904),(1309,1139536614974398628),(1310,9335160511064274591891),(1312,170428463489062),(1313,1711437685778645084),(1314,1396185707835727910),(1315,1531278304836354068),(1317,1711437685778513980),(1318,29319919527907518889558048),(1319,11474370266987869290534),(1320,19647332235247982129446932),(1321,140754200477909),(1326,1153027619828400290),(1328,12987016787982039646225),(1329,567044848352607465658708041748),(1331,1441249191900200992),(1334,208924121587804),(1335,63474551769304308966083993069517905969),(1337,169330495365156),(1339,1711498158918287452),(1342,15200680126069894455316),(1344,12987070831177568526368),(1347,279807698323500492044639010848),(1348,34156139369260889183625233),(1350,140202498285778),(1355,1387155418031472676),(1356,945888953394666210917825888276),(1358,8707709976289488437393),(1361,314465182133603519358027694100),(1363,7121298997547969544253),(1364,1153060609606852813),(1366,59153161093694333277846271470600618030),(1368,106115557081250),(1370,16711925973),(1373,544988885588344880),(1374,1261037034869424133),(1376,990909028627644563),(1378,1148553160883421371),(1379,4169401060404111065105),(1382,14020088513050473963612),(1383,14020088513050473570349),(1385,32038969451243321323520021),(1387,123709823778976),(1394,13245334264205454065726),(1397,15503991003),(1400,77380661402821424854696098),(1402,881501563393400308432514744324),(1404,8043699247229109936261),(1405,314470321470415540720478142508),(1408,1153045214162190496),(1410,1153045214363582624),(1411,14020088513050473963580),(1413,1720444884026663003),(1417,4686036011203080994878),(1418,1035944471051493460),(1427,140202833805510),(1430,936845490791792785),(1432,13208364209916567396390),(1435,111225861422538290866479152),(1437,170428396429350),(1439,1071978770998018193),(1444,9445881505703014105250),(1445,111225344864159682825822285),(1446,16846094534),(1449,202317321011248),(1454,13209264929842041069615),(1455,38388006895683750760792096),(1456,4685909893919564873760),(1458,1531277205727518788),(1459,12987079838376621940768),(1462,9335115471767049961634),(1463,130307430523052),(1464,314466089898014508338383159316),(1465,37480611392548597437677612),(1468,17114833089),(1469,10805051408),(1472,10330555025432120655880),(1473,140203236384913),(1474,140202229776591),(1475,1139529467276443853),(1476,107598567378292548068548676),(1479,1720545490481061935),(1481,936845490254913669),(1482,13577871053491706593360),(1483,1153061705292939440),(1487,12987016787981905797152),(1488,1657386792460812368),(1489,17114554566),(1491,3137817),(1492,130307430326444),(1493,12987070831176964505632),(1494,208924121587772),(1495,14020097521898996146236),(1496,32038895677780574549164076),(1497,1032479775865302696979031826468),(1499,208915598762076),(1500,1892565),(1502,1711436584052031547),(1503,1148555359906676926),(1504,9150521906049252991096),(1509,314468809833471633322033012780),(1512,307042983687532610109160570929),(1514,15503966421),(1516,484580867950477526198262923972349360717860),(1518,114859759342597481028755488),(1519,1711436584052072507),(1521,122608432431168),(1522,886461786031288140784654999584),(1523,1261054627055542277),(1524,15385147574503101579341),(1526,841831266974935055394060533764),(1527,886471457437845056170932953120),(1528,66522601127944),(1530,138553431408764),(1533,13134550210374026240036),(1534,14765695124),(1536,210015244607582),(1537,14093884498193834369118),(1538,1819512527936544812),(1541,544992731664121864),(1544,115465402853049207104331808),(1551,544988885588361264),(1553,13134824933800324931652),(1555,14496292935),(1557,1603340298196131908),(1558,1720444884026376251),(1559,224855832674325),(1560,1585320401255948368),(1563,111227706096945661955858512),(1564,13577312602188096593959),(1570,1139547059999326328),(1571,119860593524904),(1572,1117011468535513208),(1575,77380661402830224773333190),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,1576329145188327502),(1580,122609774608468),(1583,1153060607593439420),(1584,122609238278208),(1585,61151911480016112704235382378468868142),(1586,111225787599528250737033264),(1588,12986944723789791100945),(1590,127008492798118),(1599,972891332254245000),(1603,29319919527918515347783700),(1606,91881941247319434204643361),(1608,7748821341412801958706914821677089),(1609,7674638264415596716172),(1610,6493974569610130817159),(1613,544988887534764064),(1617,15385134050510751096882),(1618,6287809451552621450102222394589188),(1620,135254830104711),(1621,1396172513696170031),(1622,108210888628098510292271182),(1623,13208337187768711651407),(1624,14093884491595489370191),(1625,1441187618913361937),(1626,140202431152326),(1628,1531279404817883141),(1632,1531292598890307652),(1636,314474553079800153585719410768),(1638,66800826099900788803485832),(1639,500916249433740747871160036878566971506754),(1640,15680241429891399876688),(1642,125355600846953),(1643,855780147206504593),(1645,111225344855152483302244369),(1649,9335178527112722612397),(1650,61151627840759837748313717404443615249),(1651,129757876101284),(1652,135254427476166),(1654,15973802213),(1656,219908701585491),(1660,140200551743650),(1661,15385147558008279416877),(1662,127008694272147),(1663,4686036011203349512284),(1665,38387896273771601955954735),(1666,13134590746619634556964),(1667,572025880273862718),(1668,17114652897),(1669,1531276106215890964),(1670,1139540463332327612),(1672,544986138151632964),(1676,15906668685),(1677,169328817643540),(1679,12987016787981436035104),(1682,459403448962834436),(1683,1387177410411634741),(1685,140754200043689),(1686,14497210503),(1687,120960776315013),(1688,8191286722713437462673),(1689,25692072022796618007199776),(1691,7231862348606625349765),(1693,1013431976714764433),(1694,93090977756411752675164204),(1695,140203236540623),(1696,421971239011997594219998423206643347464245),(1697,111225344864161882050388047),(1698,1013430876934627488),(1699,15973802210),(1700,113945944521174806136946767),(1704,14020088505352482988085),(1706,14905446628856040955950),(1707,15369674900),(1711,77380661420849021262217422),(1716,6896281737547621379734303440125972),(1717,14093884498193834369086),(1718,16980287693),(1719,1585329197751713809),(1721,13134550211474074664996),(1723,1441205211435089968),(1724,572017632392921147),(1725,1315079681447600149),(1726,13134550210374361653293),(1727,1720444884026400827),(1728,626473226154834526316784681105),(1729,1143999526496927870),(1734,12544240880419606790149),(1735,37783396443433098956726304),(1736,6494042131851214160008),(1739,9335043388883439091857),(1741,1711436585125765173),(1742,18777495616067495222851165422361100332),(1743,1139532215585603648),(1750,544997681681260576),(1751,13577312605488242360365),(1752,14093884496544566591535),(1756,111225861386506744799698991),(1757,11364509455477562056708),(1758,762659319474213650280048918532),(1760,114362497957957),(1761,279807698175895012607363776544),(1768,3023169),(1770,111225344864159680141066285),(1771,9482747976646218530880),(1772,13208377720715449483311),(1775,139100905013300),(1776,14093884496541143916583),(1777,13577312604388730724400),(1778,12544168821172140580869),(1779,1148555360443424943),(1780,1153045214564909149),(1783,136352328261685),(1784,314474553079606475709112295444),(1785,77078245480481431733387424),(1789,2535563671855448907461402672087084),(1791,1585329197751697425),(1793,111225344864159682556985361),(1795,11806425167262682431505),(1796,932341890627543176),(1797,762659319474267695125717221380),(1800,111225344855152483302383633),(1801,990879888884990013),(1803,37480611406061045989883941),(1804,37480611406062145702838309),(1807,837764099563708551),(1808,1026943868463816800),(1810,14316060564865128243204),(1811,126459139006569),(1813,932333093527847048),(1814,12987016787982040031264),(1815,32038969482772917231403012),(1818,1000352269977598010409617891360),(1820,139103590523025),(1822,1031443075212312709),(1823,932340241360101512),(1824,67128589932964404224782479367636090912),(1825,15089945617330784911409),(1829,1153060608063275196),(1831,1035951067718557792),(1832,207261498900500),(1838,1000352270494138392211066626080),(1840,999912929481719953),(1842,1000352270494138392211066683424),(1843,4103816276144165833428108442931840525166870593),(1845,881497936615941464543983828997),(1846,11806353092076257009681),(1849,1013428676568686728),(1852,96725429056282854917668884),(1853,67102393535080832861208718),(1854,5132068671379934140420398895186082),(1855,756683909819277361),(1859,14905541226988338266156),(1862,122113314206249757130063904),(1863,119860794556561),(1864,1144034166146474110),(1866,224854557499413),(1868,13134568226422339477509),(1869,1035933475532513344),(1870,125909249695949),(1872,1026926276277772352),(1875,911162256773433678778197188645),(1879,33853833920188962826453008),(1881,210015244501051),(1883,17114800353),(1893,140754468741336),(1894,16980385985),(1895,14093884491595690663998),(1896,1589821251701178373),(1899,76473708738658527365038268),(1901,122060287819955),(1904,500914421643819640010504582637496452988972),(1913,4686036011203483729982),(1919,15089995133836673368108),(1925,210015244632123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720617 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c2bc81cd048d 0x1bfc0c285c9032a 0x3c66a85d70f72 0x210c42680c3109e) (w 0x187c04a883b01d2 0x111c2a64185863e 0xe440c282970392 0x1a4c37f883d1092)) (q (w 0x1ebc4b687b90cee 0x175c3db875b1a3e 0x30c427800f19aa 0x3fc42680371082) (w 0x25441d80e91086 0xb4c14b41858c3e 0x7a433d41c184c6 0x13ac2238555021a))) (q (q (w 0x27c18a8e6b1816 0x3c422883d1092 0x24444b687b90d26 0x175c3db875b0f5e) (w 0x43607f80371082 0x12e42c9839d0db9 0x111c02485550cfa 0x25b460584eb1d32)) (q (w 0x1ed43ce87af1222 0x175c3db875b1a3e 0x26408281ac8393 0x186c3f085370392) (w 0x6144b881c119ca 0x211441e88490bea 0x1e743db875b01fe 0xdc42085d70f6a)))) (q (q (q (w 0x213c0078cd5021a 0x20ec07488430186 0x616426861f012a 0x226c54084ed102d) (w 0x347c3d7891f0a72 0x3fc2eb87b70eb6 0xfbc611873a839b 0x186c29b81c90132)) (q (w 0x128c67284b712e2 0x17d40e0818508fe 0x1e7408681cd10a2 0x1edc3da89110eb6) (w 0x213c66a85d70f5e 0x3a442180ff0186 0x212430f80951076 0x21040078845107a))) (q (q (w 0x34c204ac84d006e 0x25c40ce84370852 0x253c596873b08f6 0x3a3c08286f9052e) (w 0x7243f08099013e 0x213442288011c22 0x173432c800f19aa 0x1ed43ce82bf0956)) (q (w 0x210404a8a330ba6 0x30e424883d006e 0x16ac21b8195018d 0x187430b847b12e2) (w 0x3c66a884d052e 0xafc25585cd0cb2 0x14dc424809510a6 0x3c66a810d0186))))) (q (q (q (q (w 0x1ebc48f8029109a 0x211401b88410ba6 0x254429884d001e 0x1dd43ad80cc8053) (w 0x30e2b087ad0f6e 0x39941a68d7f04ed 0x1bfc3cb87d70dda 0x1dec04f8a0118a6)) (q (w 0x12ec25b877f0eea 0x2d9c68f80cd09d6 0x25b428c84d30ac2 0xd344e140e99222) (w 0x35fc24084831696 0x24cc06c879d17ca 0x1d4c3ac86ff0eea 0x134c41e88490ebe))) (q (q (w 0x158400788450a32 0x12b414789c2821b 0x367425c41858906 0xd346bf81850232) (w 0x1dd43bd87970fae 0x2d9c68f80cd01d2 0x20f44248911021a 0x146426980371082)) (q (w 0x3a62b0800f108a 0x3a43aa87770199 0x180426985190ac2 0x213c0058039108e) (w 0x211441e88490052 0x254429884d001e 0x30a014c0371082 0xed45e5403989a6)))) (q (q (q (w 0x212425c862d019b 0x2d9c3d68933107a 0xd343db875b1a3e 0x3c42287af1222) (w 0x1ed43ce80371082 0x3a616a884f0bae 0x43604a8b8f10a5 0x211441e8cb90cc5)) (q (w 0x61601b8841001e 0x614256810d0b31 0x120c62a830d1386 0x20f4424834d01d2) (w 0x1ee436d800f108a 0x24cc3d7891112da 0x2d9c3da879d0f5a 0x1d6c68f809510a6))) (q (q (w 0x213c17985d70f6e 0x2104014883b05aa 0x8e2074c84d006e 0x1ee436d82090296) (w 0x61616a884f0bae 0x24e44b8807f0811 0x1be43f08b3f0a16 0x250c4288cdb0b36)) (q (w 0x63c2a382bd0256 0x6144e18bd90bb6 0x14ec400847f0c4a 0x1ed43ce87af1222) (w 0x157c00788450072 0x159c36e86a30ad2 0x213468f884901d2 0x1edc3ad8b67107a)))))) (q (q (q (q (q (w 0xb5442782f30bae 0x25442980291076 0x72203fc0371082 0x12e42c584e507de) (w 0x3a403f8a61096e 0x3c422883d1092 0x1d6c3d78911109a 0x210417985d70f6e)) (q (w 0x20ec16a884f006e 0x274331407f8052 0x298425c858b0392 0x24cc2ce8c110e32) (w 0x1d6c68f8b670f5a 0x213c2eb807f0f6e 0xa441d82f305aa 0x2114426809510a6))) (q (q (w 0x20f401b8841001e 0x189411c40e99092 0x157c28b814701d2 0x172c3dc86db0a76) (w 0x2544298039108e 0x1694424883d109a 0x3c422807f09a2 0xdc42082f30bae)) (q (w 0xa441d82d5109e 0xecc59687e08073 0x16542c981db03ce 0x1be45e582ab0bb6) (w 0x304401c8629061a 0x347c03f859d062a 0x24cc3ad879d16ce 0x175c3d687b70f6a)))) (q (q (q (w 0x20ec16a82f3109e 0x211441e88490052 0x254429884d001e 0x7aa014c0371082) (w 0x16642c9810d0a7a 0x212462984b10d82 0x1ee436d80fd107a 0x24cc3da879d1696)) (q (w 0x213c17985d70f5a 0x214c07f883b05aa 0x3c422884d012a 0x1be459640398052) (w 0x16642c981db05ae 0x28cc74787b50f3a 0x1ebc48f8c9110a2 0x1f840078845109a))) (q (q (w 0xe4313859d01fa 0xbcc2eb87ad1266 0x3fc41d82d5109e 0x33404a88530052) (w 0x18b42ce85ef069a 0x21245a580390c4e 0x21340078845107a 0x1ebc488809510a6)) (q (w 0x1ed43ce87ad1266 0xb5442782f30bae 0xe601480ff1076 0x27dc009c5f90025) (w 0x1fe40086f90a16 0x9ec0db89071c2d 0x1174428807f013e 0x1f8442484b30b16))))) (q (q (q (q (w 0x1eb449987af01fa 0xdc42082f30bae 0x3fc41d82d5109e 0x213401c85690052) (w 0x7aa03fc09510a6 0xb5c273859b0256 0x21040078845062a 0x1e743d78911006e)) (q (w 0xb5442785d70f6a 0x5043ae40cd9076 0x1b0c14880cd0df2 0x1114227883510a2) (w 0x20f4424807f096a 0x200407e87e101da 0x175c3db875b01f2 0x213c01b884105e6))) (q (q (w 0xa407f883b05aa 0x213401c85690ace 0x2cb203fc09510a6 0x3940708409011e) (w 0x25c47478c4700ba 0x2b3442882911466 0x11fc31084af167e 0x247c01c855f00fe)) (q (w 0x14ec42785d70f5e 0x20ec3f082d505e6 0xa407c80ff01fa 0x213400788451002) (w 0x2142014c09510a6 0x211422284731292 0xf241ac4039801e 0x9742b0884715d6)))) (q (q (q (w 0x122c32788510a72 0x174c3d7891f0072 0xb5408a82f3109e 0x211441e8849057e) (w 0x254429884d001e 0x97203fc0291086 0x2c2b3884f19aa 0x95c72088470dc2)) (q (w 0x211429c883d1092 0x1562047c84d001e 0x3c4228cd50a32 0x75417c40cd909a) (w 0x3a641e800b108e 0x213c2e983390f41 0x39fc07d808f01d2 0x114c0f18d3b0fc2))) (q (q (w 0x2524176823311c2 0xdc420883d1092 0x20ec0148843083e 0x211429c80cd00fe) (w 0x214c2f4884d001e 0x160c3ef4037812a 0x1f0449981090916 0x20ec0148843006e)) (q (w 0x214c42885e900fe 0x2c1d24037812a 0xcac3e3884713ea 0x214401b84450072) (w 0x213400788451092 0xa4421809510a6 0x122a007c07f1076 0x3c239864b0212))))))) (q (q (q (q (q (q (w 0x188a01bc0291086 0x1f8473f83b301f6 0x42423f8d3b098e 0x23e1e48ad68073) (w 0xe406c884715d6 0x174c3d689330212 0x3c2398037109e 0x107c03f883b019a)) (q (w 0x25442980291086 0x284144400f909a 0xde30283f88053 0x124c32082e904f9) (w 0x39442ea4039883e 0x2560f8800e80ff 0x3a066c241001d 0x47c39540d982ba))) (q (q (w 0x185c5b7861881d3 0x43668c80e081db 0x24744998de11481 0x4dc007411f8556) (w 0x506227895a826f 0x3a1a0aec55f1a8d 0x38920c2c2ab1236 0x1d7c0cac65d0cee)) (q (w 0x1ee20cec0010976 0x1ec20cac5d3032a 0x6de68885d30b3e 0x125a0e0c2e7190d) (w 0x14dc54341c99552 0x223415288a0839b 0x3a0eac0ff040a 0x5bc00741398272)))) (q (q (q (w 0x78e231822e82df 0x3a0f3c2450451 0x54400741338266 0x4ee09d800e82a3) (w 0x3a0f8c47f1d65 0x53c007416582ca 0x82605288d8829f 0x8863288647119d)) (q (w 0x3a119cd2b001d 0x2a4116416b82d6 0x91e1268c2c8483 0x10a20a1c4a50285) (w 0xc9c1ee8d6d006a 0x92633d8c0a806b 0x36c2126c39d0a09 0xdc448742578556))) (q (q (w 0x14fc2288cc884fb 0xa3e499885e8513 0x23a2162c0ff0fd9 0x241447f88dd0e8a) (w 0xb5e2fa899885ab 0xb9e24e84a3092d 0x3a174c4790f15 0x8fc007416982d2)) (q (w 0xbce0238a2a847f 0x31217bc00b1bad 0x12540a140c5841e 0x83e07d82c48287) (w 0xcd2162c52d1025 0x17240e342f9820a 0x6e620f81b8838f 0x3da00bc41d002d))))) (q (q (q (q (w 0x15bc68140f78b92 0xbae17586b8861b 0x49a18fc1050e71 0x2c0e740a18142) (w 0x73e1368df0824f 0x24ea0d4c51b0351 0x171c080432b8942 0x42e08583308203)) (q (w 0x18f2198c1050c65 0x4143b24335820a 0xd2e04e882a8687 0x25a1a9c51910b9) (w 0x7dc007409785de 0x7e60fc800e83ef 0x3a0fec1fd001d 0x7cc007423b8476))) (q (q (w 0x15e02b800e83e7 0x3a028c051001d 0x13c007404b8096 0x5360a6800e809f) (w 0x3a09ec13d001d 0x56c007405580aa 0x59e0b3800e82b7 0xfe2007c16d001d)) (q (w 0x25b44ff858117a2 0xf2419e416d8a36 0x4ec27942ef883e 0xd5e2d787b8867b) (w 0x54c271803712c1 0xde3d7896d013e 0x1c8a0a9c26d1439 0xd765f283598cc6)))) (q (q (q (w 0x2fc21b0c5a71045 0x15ec093436d841e 0x1a3c49241278576 0xccc20843838546) (w 0x28547464333882e 0x4f418882f08737 0xe960f98c9285e3 0xb7a0f1c0ad03c5)) (q (w 0x78a16fc2dd0986 0x8c09841e38476 0xe9c42d84bc8757 0x172c67684d70422) (w 0x69469743a7864a 0x32d423285fe834b 0x22ba1d8c793034a 0xfbe04c809f1aae))) (q (q (w 0x1442091c0cd0245 0x178a194c32902a2 0x3342f143f1847e 0x24cc02187a487f7) (w 0x309c06a40438eea 0x1caa06ac93313ae 0x2ad418d847f15ca 0x5a2204c5c519d2)) (q (w 0x2a5c0ed81470252 0x1b6c33b8a39148a 0x116a215c2050dfe 0x2ae3b889d90156) (w 0x7160b781c502d5 0x2ec05e8e1f08b5 0x26e221bc0f101ea 0xab221fc027004a)))))) (q (q (q (q (q (w 0x12c64a42ad8d5a 0x634099816e88cb 0x175201dc14d0076 0x3b34439414d86ae) (w 0xac20f8b2686af 0x6a2015c0090072 0xe61c489450f1e 0x6ba01dc03b02cd)) (q (w 0x59e09b805b03f2 0x6a62a9813709e1 0x6860d081a702dd 0x33020d3ce4306a9) (w 0x2512182c09d060a 0xa746f944678732 0x12a4359849688d3 0x11c673c8a2a88df))) (q (q (w 0x6cc11c83c513f1 0x1adc15182cd03ba 0x2f7425d8395005e 0x1b6c37f8c9b084e) (w 0x1edc3ad896d0f72 0x113c5db8bdf1326 0xbe2e987af123e 0x9ec0a0833b07f1)) (q (w 0x113c3d7896d013e 0x174034849683bb 0x632034c0890116 0x2de4466408983e6) (w 0x7dc04a87e28117 0x10fc381423985ba 0xf1601b833b8a7e 0x8ec08384630471)))) (q (q (q (w 0x10fc1fc4239856e 0x146028845a88ef 0x112422886051dc1 0x122e0f48e0288fb) (w 0x134c5f7883517d9 0x123600082051c16 0x1ac42468dad11c5 0x1eb43ba87af12da)) (q (w 0x19dc73c87b70eb6 0x12362e987b90dfe 0x12342938e1111d5 0x1974331869b0cd6) (w 0x27c158852f0492 0x19dc349800101fe 0x174c3da879d0f72 0x26ac46f8c04891b))) (q (q (w 0x5bc70581db0a36 0x4a4022869b0cd2 0x29cc73c8bf10cba 0x123407f809f0562) (w 0x17346f78001040a 0x1ee433b86930dfe 0x119c098448d8ba6 0x35bc34d8835073a)) (q (w 0x92432e866b1bfe 0x1dd434980010562 0x27c3db875b0f5a 0x1ee433b8a73032e) (w 0x592247c2d30ba6 0x33e452081f9028e 0x37ca0b2c009053a 0xf141fc44918bea))))) (q (q (q (q (w 0x1244441844f12b6 0x3f43f2805702ca 0x1b6c43f848f01f2 0x27c43c87af12da) (w 0x19dc539812910f6 0x3a6c25385d30f72 0x17346f785c9091a 0x1a4c00085b0878b)) (q (w 0x37ca246c5d30f72 0x3e4107805702ca 0x17d425386b1091a 0x14bc466826b0252) (w 0x32ac69382d314e6 0xf1446288c310ea 0x37bc3dc86db0cee 0x17242e682050ba6))) (q (q (w 0x424029808e878b 0x14c1724491888a 0x107c24980090212 0x28aa1e2c3c505cb) (w 0xc5c048829f03ca 0x1a4c07f82b11b5a 0x38bc28e85d10f72 0x1a4c07f8dad0562)) (q (w 0x22e428e85d10f72 0x22cc4398887116a 0x1102048c3c5115e 0x28bc084812902ca) (w 0x121c3f580571bde 0x1bfc20f84930b9a 0x17443dc86770db6 0x22cc04888b90a3a)))) (q (q (q (w 0x22f20b2c3c510e6 0x21cc0b2826d0056 0x59a015c091078a 0x379c24b40918aa6) (w 0x38e40488a330fc6 0x5962fa85c9052e 0x4142e484690f89 0x2f441f5858082cf)) (q (w 0x2f9465c8358878b 0x16f465484fe86b3 0x1ad2220c227045e 0xa541b48e8d11da) (w 0x1ecc180853d0492 0x244437f80011ae6 0x1ee46d684d30f5e 0x922234c5cf0f5a))) (q (q (w 0x12660008c0b0036 0xf5c20b85df0995 0x6400e844507ea 0x4605824904fe) (w 0x1ebc4b687b90d26 0x154476b449d8b9e 0x9fc222849d0947 0x25b43dc86930b9a)) (q (w 0x9fe00485cf0f5e 0x16ec2de8a370995 0x745238bee893b 0x264605824904fe) (w 0x4ec24e827f845a 0x1dd43d7896d0002 0x173c3db875b0f5a 0x127651982970012)))))))) (q (q (q (q (q (q (q (w 0x125c36a82f909fd 0xf402b81051c56 0x127201ec2970fde 0x28cc01e80ff1a3e) (w 0x1d6c67285c9094e 0x173c3da879d0f6e 0xbec19e449d8bea 0xcf6199833c897b)) (q (w 0x9fa25fc5bb0b7a 0x1dd43d7896d0002 0x173c3db875b0f5a 0x35ea13fc4bf0276) (w 0xda434f8e8d1afa 0x347c5f784690932 0x13162ab84968987 0x7e402d81af1c56))) (q (q (w 0x13266f98cf90266 0x242e48057020a 0x28cc14b84a70bea 0x410784c289cb) (w 0x1ebc48887b90dfe 0x1edc3ad87ad0eea 0x127427284d30b9e 0x1e743db875b19ca)) (q (w 0xac2fa85cf0f6a 0x8dc13b8316893b 0x140c656870d0dca 0x5e40b985290a56) (w 0x173c3d6877506a2 0x66c22387fe82f3 0x38446ff84870ac6 0x38fc67c42778916)))) (q (q (q (w 0x41400486371abe 0x16cc2da833c8987 0x1fec02b833d8986 0x9de2e488db04ee) (w 0x121c299829f1559 0x16dc402822c89cb 0x1264261809906d2 0x1fec23480570252)) (q (w 0x9dc2698bef09ca 0x3fc6d68d1f17ea 0x17340bc849d0cb6 0x42e4802b0c3e) (w 0x1ebc48887b90dfe 0x1edc3ad87ad0eea 0x5e62e787b50f3a 0x16541df819b0c69))) (q (q (w 0xa7c5df855f12ca 0x14cc0f48dad053a 0x1ee437f80fb090e 0x66e2e787b50f3a) (w 0x23040cd81650fd9 0x129c46685f50012 0x1ee437f84e48337 0x134c6ec87af1222)) (q (w 0x9de2e787ad0eea 0xcdc23d805d071d 0x104419984cb19f2 0x23b41eb8df3082e) (w 0x28cc0828167155a 0x1ebc48887ad0b92 0x129c2fa80090b9e 0x134c46288cd0667))))) (q (q (q (q (w 0x28cc26443378fda 0x15c19b80f9052e 0x134c6ec82770fda 0x23342fa84a70336) (w 0x17240158179118a 0x242e787ad0eea 0x302c6f2824882f3 0x173c3d7896d0002)) (q (w 0x34c71589708337 0x66c04c8331035a 0x41401e83330b46 0x129c02b8a3302ca) (w 0x339407f87f11b5a 0x230c46f88e70bea 0x1edc3ad802b02f2 0x242e787b50f3a))) (q (q (w 0x270c26c8cc081a7 0x1d5c39183950e0a 0x36b468f8c9b1036 0x25b43dc86ff0002) (w 0x180453687b70eb6 0x1ebc48f844f17be 0x80a0bcc0ff0b9e 0x134c40380271bb2)) (q (w 0x1eb43ba87af1222 0x36b4391419b8b9e 0x9bc09780ff0d3a 0x14e4306866d004e) (w 0x1bfc22781791766 0x173c3d7891f0f72 0x18e40eb80c8825f 0x14cc131829d045a)))) (q (q (q (w 0xcf2064c4a7090e 0x5e602b84a70b92 0x129c25f80c90fda 0x1ee437f85c90276) (w 0x180432d812f0b9e 0x15c26140c98b9a 0x179c24387ed094e 0x2384682819b160e)) (q (w 0x230c06488c10a72 0x180432d812f118a 0x172401585cd01a6 0x247c48887b90dfe) (w 0x208a064c5cf0f5e 0x34e023841707ae 0x26427f8c0b064e 0x59425f822d0fee))) (q (q (w 0x4ec07f84a7052e 0x1ebc4b685c911ae 0x4be00488fd0b9e 0xa7c60280e70071) (w 0x13aa01cc3171966 0xf641e2816d07da 0x2ab414f88ed183e 0xccc3fb803901cf)) (q (w 0x134c07f8be517de 0x430f88e311d6 0x24444b687b90dfe 0x1d6c3d687750f5e) (w 0x5b609785cf0f6e 0x1ebc488896d01cd 0x1ee437f8be50002 0x1edc3ad80ff17de)))))) (q (q (q (q (q (w 0x173c3d6877509a6 0xe415e837481cf 0x2fbc07387a7062e 0x23cc26980ff17ca) (w 0x187c097816d11ce 0x1ebc48887b90dfe 0x1edc3ad87ad0eea 0x9418740398b9e)) (q (w 0xe544ab80711982 0x226c540842717ba 0x1bfc000861f01fe 0x1d6c4b687b90d26) (w 0x18042278a6d0f6e 0x962e787af123e 0x10a409c806109e9 0x116a030c341138e))) (q (q (w 0x184073c04f00aa 0xd7417d88210df2 0xe544ab842d1982 0x226c5408cb90766) (w 0x29b4012854501fe 0x187c01c8601089e 0x25b43dc86ff0002 0x1eb43ba87af123e)) (q (w 0x23242e787b70eb6 0x3b5a012c02b0192 0x111c4ab839d172a 0xf046b78039888a) (w 0x347c5f1827f1bfe 0x1e743db875b0b9a 0x21d46ef85cf0f6a 0x1f92064c00110f6)))) (q (q (q (w 0x187c06480fd02ca 0x21d42fa88090b92 0x35bc74c80488193 0x255c34189250a6e) (w 0x111422387bb1dae 0x24443dc86930b9a 0x347c0008ddf0f5e 0x21d42e787b70eb6)) (q (w 0x15c030412f90f6 0x38c3f283b305f6 0x1be40978dff0eae 0x187c68f8bef1466) (w 0x1eb43ba87af12da 0x20242e787b70eb6 0x21dc269887b10ea 0x76c23240e38192))) (q (q (w 0x14dc68c84ff0b36 0x11142598ed71b02 0x182097c0f90b9a 0x12d457a83b305f6) (w 0x21ec1aa89570d42 0x18637c80571012 0x5b61ec80b307e5 0x12d20d6c2fd1711)) (q (w 0x1841da856308ce 0x4bc65c816d035a 0x38c07e87e51466 0x377c064887709a6) (w 0x430f88830bea 0x1dd43d7891112da 0x1e743db875b0f5a 0x21d443c85cf0f6a))))) (q (q (q (q (w 0x1f940bc887680c3 0x66a064c44f1bfe 0x14e4566860d0bda 0x113c32d80c91766) (w 0x247c2e680610c02 0x173c3db875b0f5e 0x21fc43a887910f6 0x502012c02b004a)) (q (w 0x118412f40618132 0x15c69d8113068a 0x32620f800907aa 0x13fc071c05505e1) (w 0x1ca097c80b1212 0x13dc27882fb0b76 0x8b20b6c53700e7 0x4e476d80f70526))) (q (q (w 0x242427f825f092e 0x424067880b00a6 0x14e20f80090926 0x34a012c0250056) (w 0x26405480b7138e 0x59411687f101a7 0x3fc09d8009052e 0x129c2e484bf0df2)) (q (w 0x5e46ff87f081ef 0x3dc40c865b089e 0x1edc349896d0eb6 0x17342e987b90f5e) (w 0x230c7138e9b0a3e 0x3de012802b0a3a 0x12fc11680d30fed 0xa5c0b284a70df2)))) (q (q (q (w 0x242e4802f1032 0x389c09d80ff107e 0x1ebc4b687b90d26 0x3dc74d88c90ba6) (w 0x389a017c0250056 0x584012802b025e 0x5943f54025805e 0x1d6c40a85f519ca)) (q (w 0x175c3da879d0f6e 0x37fc3028486805f 0x196c0bc87eb1c22 0x1d6c3ce802f117a) (w 0x1ee43db87b50dfe 0x147401585cd0bae 0x21cc45788b31172 0xccc3f5402f804a))) (q (q (w 0x18042fa8ce501fe 0x1edc3ad88b50056 0x1dd46ec87b50f3a 0x134c43985d10f5a) (w 0x9445988b90a3a 0x2c1c2f3816681a7 0x1fac0cd80ff18b2 0x14e47088d0511c2)) (q (w 0x247c3ce80d3117a 0x17443d787b51222 0xac30f802f1162 0x22e428e88b510e6) (w 0x14c01288af1166 0xadc55340258056 0xae0b78129029a 0x63430981d71589))))))) (q (q (q (q (q (q (w 0x41c01581f7012a 0x172400482b7094e 0x116a015c0630a3a 0x13c02a802f83f6) (w 0x722015c02b00a7 0x190c2fa81a3038e 0xfc0b440d38012 0xd044e380f5027a)) (q (w 0x129c25484970612 0x5340588e1281ef 0xdf427b8129027a 0x2c61bd837f0702) (w 0x11ba097c13d134d 0x1a422d40b18162 0x2bc20b2c1fd1726 0x3dc0fb809505b6))) (q (q (w 0x7ec19580b102ca 0x172415b84a7020e 0x18c28e80090056 0xae0128053004a) (w 0x9ec3d780270da1 0x113c2e9809f032a 0x34c01588e71186 0xae26d8001004a)) (q (w 0x68c0e382d7092d 0x502029c0090c86 0xdc3f740b18a72 0x175c50680fd0282) (w 0xf043a040d3813e 0x1a4c24782b10492 0x175c3da879d0f72 0xf4422f40f7813e)))) (q (q (q (w 0x15c0b2c16502cf 0xcac07b80d302f3 0x2de415b810703f6 0x34e71385c900c6) (w 0x27c5bc80b111cd 0x2c603180d311a2 0x14e424d856305e9 0x35f46ec808b04d2)) (q (w 0x1f4446087bf062a 0x18c05888c51186 0x1eb43ba87af1222 0x389c2eb87b50f3a) (w 0xae00080250056 0x2c632481150371 0x5ba015c0250056 0x3de0fe80d380ae))) (q (q (w 0x8e20b6c26302d9 0x94015819b8012 0x15440498a2e8057 0x71c24b82630612) (w 0x2432181a300a6 0x28245ae859480a7 0x26c13886051456 0x81403f899b042e)) (q (w 0x1dd43dc86770db6 0x17443da879d0f5a 0xac412440938a3a 0x11f425983c10347) (w 0x1a4c3df818704e2 0x1ed43ce87b90cee 0x34f20dcc51d0ba2 0x35bc4ab856306b6))))) (q (q (q (q (w 0xadc23741c9840a 0x3920ebc11100ba 0x15c08881d70216 0x26410a81c90fd6) (w 0x112422880930372 0x22d4004861f088a 0x1edc3ad84db110e 0x14c45e87b50f3a)) (q (w 0x14742e887b90cee 0xac459802500c6 0x3d403381568127 0x51c04286f10362) (w 0x4a462c8169056e 0xafc30f87bf136a 0xac459851d116a 0x15c01281fd00c6))) (q (q (w 0x1ee433b8d3c80cf 0x8142e887af19f6 0xa74181846e81cb 0x52428380850636) (w 0x3941348a2b0802 0x15c08880670136 0x24c6ff8cfb0fd6 0x221c45a8053117a)) (q (w 0x1ebc10288af09b6 0x1eb43ba87b90cee 0x14742e887b70eb6 0x94031802b1166) (w 0x28aa029c0250162 0x3b2033c5391b36 0x190c1488b9703ee 0x4b403388bd0bea)))) (q (q (q (w 0x22d46ec81450256 0x14c45884d3110e 0x247c48887b90cee 0x173c3d687750f5e) (w 0x22cc01280630a3a 0x96012819b0056 0x347c25c80390ead 0x4f442b402b8b9a)) (q (w 0x6341f18a3d08b6 0x135c51b81a9092e 0xe64bd814f02a2 0x65407f801b17e1) (w 0x27c00088cd136a 0x135c69f803901be 0x39f2029c5c709b6 0x16ec725861b0c62))) (q (q (w 0x17d42e385130a22 0x39f430d4067850a 0x21414e81010b7a 0x25c424b8067028e) (w 0x28cc14284a70bea 0x11402b836c8127 0x12345a986b08163 0x76c04282a30586)) (q (w 0x2c40b5816f028e 0xb4c4da81970252 0x1ed433b879d0a5e 0x37e04f85d70f72) (w 0x290428f88eb1809 0xd2c0a38669032a 0x5ac36d867712da 0x1ebc0cb812917e2)))))) (q (q (q (q (q (w 0x26d407f80b10f72 0x37c71085d305a6 0x40298def013e 0xe444140538b9a) (w 0x171c26b81dd1a7e 0x37e1928c6c8163 0x1b9c2ca803704e9 0x1bc43318401036a)) (q (w 0x37c0a380851676 0x2c475088771312 0x1b6c33b879d17c6 0x26d43dc87b5032e) (w 0x187c10285d305a6 0x27c43f887b10de 0x94004805310ea 0x14e24686b0806f))) (q (q (w 0xde0128d09006d 0x5440ca8019005d 0xbe00084db12f6 0x9d2058c025006e) (w 0x31b437381471676 0xa45fa81970cc6 0x81446d82d3152e 0x25b43dc86770db6)) (q (w 0x2c45bc85d30f5e 0xc9400082bf0c3e 0x1762058c025006e 0x5041fc8539087e) (w 0x1ee433b844f013e 0x2c42e987af12da 0x2c601b800100c6 0x201c30183eb0d01)))) (q (q (q (w 0x388429c831512b6 0x1ebc045802f1182 0x18c05887d10ba6 0x3a017c037004a) (w 0x27c0a0408b83ee 0x94684802e8163 0x135c69f8038805f 0x13fc19a40df8b8e)) (q (w 0x144c2bd897102a2 0xc942e38d471a7e 0x14dc17d81b681cb 0x135c09d84f109e6) (w 0xf6519803c8203 0xf2c1e88a33092d 0xc6409482408217 0xd0417d836509d2))) (q (q (w 0x3942dd84d10216 0x9406f832500ae 0xa5c3d789110012 0x52c59d40e5805e) (w 0x270c3558e8d0217 0xbec5b28a010dc2 0x1f8c0c780e70682 0xed425386f9024e)) (q (w 0x36b468f802b0766 0x187c14b80e5041e 0x1bfc192800109f2 0x1ebc4b687b90db6) (w 0x1edc3ad8ce5007a 0x174c3da879d0bea 0xbc004802501be 0xbec02b8340828b))))) (q (q (q (q (w 0x1d0461587f30766 0xc94672803d028a 0x9406f802f0bea 0x1d6c3d789110012) (w 0x174c3da879d0f6e 0x125c2ab87e2828b 0x28cc0938ed70722 0x1114223847f12ae)) (q (w 0x37fc6b78d1f04c6 0x234c01e80ff090e 0x187c2e681450a3e 0x9406f802f0002) (w 0x1d6c3dc86ff0012 0x26aa01ec5d30f6e 0x1b844928c0500ee 0x1a4c00083b706aa))) (q (q (w 0x1de07f85d30f72 0x255c76b83910989 0x12e42228447028b 0xbf41a083b30976) (w 0x5120abc5cd05f6 0x12ec25c8445089a 0x7e404641458b9a 0x1da0b5c10500b6)) (q (w 0x5ac3fb8077877a 0x55c5b281450766 0x49c07387e3031e 0xa5c25386f91466) (w 0xf447588d701fe 0x1ebc3db896d0eb6 0xc94000861f0ba6 0x2401280df005e)))) (q (q (q (w 0x3f41e0802a807b 0x3943ad879d0fca 0x17546ef87b70f6a 0x21ec43f88771d42) (w 0xbc000861f007a 0xae004802501be 0x14cc6d6829f16e5 0x1fb4107818f090e)) (q (w 0x232401780e50fc6 0x1bfc25381271182 0x37c71085d50f72 0xac43a88c50012) (w 0x54422d402b804a 0x3964bd8857007b 0x164c3fd85371539 0x14c41ce81db03d2))) (q (q (w 0x1d5c25c844712ae 0x1fea0a2cd1f11e6 0x5141d983c102d6 0x39c09980e51022) (w 0x49c37c829315e2 0x1ed43ad879d17ea 0x23f407f85d30f6e 0xac32d8883119a)) (q (w 0x171c004861f0b9a 0xae000802f004a 0x270c38287070609 0xed439186b700e2) (w 0x226c6d6842717ba 0x1a4c37f800101fe 0x1edc3ad896d0f72 0x1ebc48f8a6d17be))))))))) (q (q (q (q (q (q (q (q (w 0x516300844f0ba6 0x255c0738dc11981 0x2a041d983950df2 0x235c2a280ff1136) (w 0x29b40808325028a 0x1edc4b6891f0eb6 0x9430f85d30f5e 0x113c3008001005e)) (q (w 0x9cc34e86e6828b 0x5042f68d7d1af6 0x14e456684df0c1a 0x244448f8bb30cda) (w 0x4043d788771d42 0x113c0a2887f0ba6 0x516015802f004a 0x313a0abc6f901c9))) (q (q (w 0x5ac3f641958b8e 0x164c2ca83b303d2 0x1be407381950abe 0x55c4608e210a72) (w 0x129c0938af10266 0x174c3da879d064a 0x196c0a288751192 0x242e6802b0c02)) (q (w 0xae01780250b8e 0xae015802f0335 0xcbc0a8804b11f1 0xac6848024805f) (w 0x9400480de8057 0x399a0a2c02b117a 0x316409380931706 0x1ed43ad879d064a)))) (q (q (q (w 0x2430f85d70f6e 0x21cc45c88af004a 0x51441388bd0bea 0x34c3f540938056) (w 0x37bc55d848703b6 0xea43dc81290dfe 0x1734049826d0ba6 0xac43988b9115e)) (q (w 0x34f2069cb790127 0xd6c2c985390c0a 0xee42248957073a 0x3f41e08dff1ade) (w 0x19dc10288b9116a 0x1e743db875b0f72 0x221c45e85d30f6a 0x2e4c1e8846e828b))) (q (q (w 0xadc0fe802f08b6 0x1faa0abc1fb020e 0x9430f8157028a 0xac45780d30126) (w 0x41c0ab863a81a7 0x544520829d18b2 0x135c6a3897b028e 0x9430f80d3104e)) (q (w 0x24c2e987b90db6 0x24e0128d090056 0xbc27f82e91b2d 0x31643f581271706) (w 0x1ed43ad879d19ca 0x37c41385d30f6e 0x94004861f0bea 0x22bc15f88b90126))))) (q (q (q (q (w 0x36742c940d38056 0x14e45a584ed11c2 0x65445888270abe 0x63c099832501ca) (w 0x1e7409386f90fc6 0x1ebc3da8c59123e 0x196c45e85d31b5a 0x173415f80ff01a6)) (q (w 0x22d401280090c3e 0x22bc45c8093110e 0x8e443940d38056 0xac049800901a6) (w 0x1ac0f981d88057 0x24e2bd814f0576 0x960128d090055 0x28da015ca09139d))) (q (q (w 0x271c20b40d389ae 0x13fc29241458012 0x11445cf415788c6 0x6c61dd854e832b) (w 0x2fc19841b78b2a 0x7d40a041b98942 0x9a45de4141889e 0x75e00086688393)) (q (w 0x3fc1028cab08e1 0x12e025805083bb 0x35b417380350819 0x106c00483dd0b92) (w 0x389c43380d080a3 0x346c13281dc81a3 0x5ba0fac0ff0562 0x1d5a101c055027a)))) (q (q (q (w 0x175c3db875b08b2 0x271c4f28428842b 0x1e4c20d81a50762 0xb6401241a58012) (w 0x385c3df4217894e 0x14a43ef407f80fe 0x100431642398a5a 0x4f427b42498556)) (q (w 0x91e123887c84e7 0x86e10c8e190435 0x231a13bc20712f1 0x3744245427b8906) (w 0xed40d3427f9c0e 0x2a8c42a8225135a 0x39e460242bb84ee 0xaf637f867703ae))) (q (q (w 0xb5e37f81d71c69 0x23a216cc4a7050d 0xb044ac8dc31412 0x2c10c8e7904c6) (w 0x12e43af86770dfe 0xb6600482d885b7 0x16402d8cf9086d 0x360c1c342e98012)) (q (w 0xd1419384290f9e 0x15c0828e91068e 0x9fc3fe42f18012 0x108c5048a3305e2) (w 0x98c135895911d2 0x27c10282771a66 0x77217ac00b01fe 0x1a4c33b8689003e)))))) (q (q (q (q (q (w 0xe7c3d186ff0db6 0x28043fe82db0b32 0xb2c17889c31412 0x814131826b0582) (w 0x23a414f82a301fe 0x108c4aa8a330016 0x2cc46d7802a803f 0x1dd43ce83b50ac6)) (q (w 0x1b1436582370dc2 0x180400f89190736 0xa8c07f809f040a 0x108c4aa88e9053e) (w 0x108c4aa88f70016 0x299c046401f85ea 0x4141e8805d0dfe 0x12e441687f90ebe))) (q (q (w 0x2f4044402b92ce 0x1740b580e1011a 0x20b43fc810507a2 0x1eac015839d04fe) (w 0xae0048391076a 0x198c4ee896d0695 0x270c71a83830dee 0x20d43708719034e)) (q (w 0x27c13b844d088e 0x81407f8d3304d6 0x224519802a8113 0x8142228d3304c6) (w 0x198a015c8ef01fe 0x19dc4b680b70696 0x16643d187990d26 0x27c13582c10d62)))) (q (q (q (w 0x77614f82a301fe 0x7400d84750c69 0x19a46d78593016e 0x1b2c366879d0d22) (w 0x8140ee89190736 0xa7c15180ff013e 0x1b84165839a85b7 0xb6c1da8a0105e3)) (q (w 0xa8c2538bbf0abe 0x23bc2fa802b053a 0x27c07f801f1206 0x11342238601088a) (w 0x35a00fc2050002 0x1d4c29b86771266 0xed425c8a870ebe 0x28c2015c5610906))) (q (q (w 0x120c15d40d7804e 0x27c22684470112 0x10aa15dc2a501fe 0x9fc3ed87f300ae) (w 0xa9415d85290472 0x7e00f80ff0002 0x16a44d683b71d5d 0xb6e1528483044a)) (q (w 0x32ac0a4831d149d 0xb6c36e89c30e1a 0x34cc13b826b15f6 0x23fc3f382a501fe) (w 0x108c005895511c6 0x7c47588fb040a 0x7e22684470002 0xb6e37f86771cf1))))) (q (q (q (q (w 0x26b43ed81b30479 0xa9424185710c5a 0x87445b80d6847b 0xb2c3e189dd1152) (w 0x113422388351386 0x27c26040d784ee 0xedc1358eae843b 0x15b41128aa3135a)) (q (w 0x35e13b80d70906 0xe4413184a30f55 0x236451980891a66 0x12ac15f84450a32) (w 0x23ec45188ef003e 0xf9422d42f5840a 0x54433184170032 0x28cc09387ab00ce))) (q (q (w 0xe4413586b1094e 0x27c0448d3304ee 0x81417a88e5064a 0x23bc25582bf088a) (w 0x242e488fb1146 0x111c178883480cf 0x21c2178c205089a 0x7a417ec2630252)) (q (w 0xc243fc8ed709ee 0xafc46c8e390aa2 0xf5c6c6430391f6 0x1b344f684170cd2) (w 0x27c10289190736 0x19dc4c48662860b 0x3b5a187c09f040a 0xc3c3d185970a6e)))) (q (q (q (w 0xc1413582c10d62 0x23941928127050a 0xed43d583030a32 0x27c2af82f10722) (w 0xa7c2538a33177e 0x12ac15f8445040a 0x172447d88a311de 0x19c004829d0bea)) (q (w 0x15ac2cb4067803e 0x29cc04484e1076a 0x37c4ee879d11b2 0xb3447286f70df6) (w 0x23bc00f82a305ea 0x23ec03381df1146 0x280413d40678012 0x113422382cb1386))) (q (q (w 0x37e132826b054a 0x26b437d84ad13f9 0x37c0ef8569059a 0x874131861d0a6e) (w 0x228c4778445054a 0xafc03389030cb2 0x19e07f88fb0956 0x25b4348834b1579)) (q (w 0x1b4c36c866b13ba 0x35c11e8cab106a 0x23fc3f38205054a 0x35e00088eb11c6) (w 0x125c2a88d0d146d 0x224528839104c6 0x22604f8205088a 0x13dc0f482fd0c35))))))) (q (q (q (q (q (q (w 0x28dc18487fd0b66 0xe4424b8e390aa2 0x28cc04482a305e2 0x81404f851911ba) (w 0x422288e911ee 0x16442f281d28113 0x1714211856103aa 0xaea06fc2a5040a)) (q (w 0x22400580df11be 0x108c000895501ae 0x3fc00f80670016 0x22ec0288902803f) (w 0x271c5a64067803e 0x106c44889bb0642 0x196400483dd014a 0x22ec033861f0113))) (q (q (w 0x7c25582bf088a 0x22fc62c828680cf 0x31fc24b40d78012 0x2db206fc0090852) (w 0x2341a381f3070a 0x37c02e83d102d6 0x1fac02b8a33020a 0x2c5421182a504fe)) (q (w 0x19c00588b901ae 0x2360048445003e 0x2ae20e896b0155 0x1faa046c067011a) (w 0x26b424b81e91c72 0x28cc45c847f094a 0x171405a8a3681af 0x49e02a8e3c816b)))) (q (q (q (w 0x10a420683e508b6 0x35c0e9c99d016a 0x22fc1528b151466 0x146421188b112aa) (w 0x2c41c88b901fe 0x2ac10ec0090b8a 0x7e00f8067011a 0x35b441780351891)) (q (w 0x146410440678836 0xa6c472408d91ca 0x11fc2538bb91206 0x23ec05288d90ab6) (w 0x2404227826d1176 0xb9c32b4209803e 0x8f62e28a53060e 0x12ac2228ab502fe))) (q (q (w 0x8c515427b857e 0x28bc401829f03ca 0x19dc44782cf1956 0x81413686ff0db6) (w 0x22c428c8c6483cb 0xd1c0f483c11d3a 0x10a43e7830b0fd6 0x92c498840f0b72)) (q (w 0x2e1424b429b8012 0x1e8c14d42bb951a 0x22e444388b503ca 0x1054516845b00aa) (w 0x3fc2e288bf18b2 0x10e413d844f0846 0x9ec22788391172 0xe6a14dc01f0412))))) (q (q (q (q (w 0xb0604f82050cd2 0xa8c0ee83b505e1 0x1f3c06f41dd813e 0x77413f87fb0496) (w 0x23cc47e80190582 0x16e415d41dd914e 0xd1c27b84f306fe 0x146446d8311027a)) (q (w 0x9ac1328a0903ba 0x116c00c80550582 0x11145fa8415145a 0x23f447988a70b8a) (w 0x111c22689050846 0x2c473827b117a 0x239c47e80ff03aa 0xa6c45e88a711e6))) (q (q (w 0x824005801f04f6 0x4f624f8496803f 0xb9a0eec4a50625 0x17d4143863f1552) (w 0x38e413042098012 0xc82125c0091466 0xf742fa863f0412 0xc6c0744209883a)) (q (w 0x9864e988c281d3 0x102213dc0151181 0x23242b0850f0542 0x5413d88cf118a) (w 0x5fc20e820903ba 0x7760058261156a 0x77445784210241 0x180422a87330b8a)))) (q (q (q (w 0x8f20eec01f088a 0x2ad40bf8495057e 0x10e420c88be82ff 0x20e445c88af0842) (w 0x11140ee86c702fe 0x98c686417f803e 0x19dc4b6891902aa 0x275c2a887db0fa6)) (q (w 0x3520aac47f0286 0x10a409341dd854a 0x49e4ce80b508b6 0xa94519815503a5) (w 0x98422288c90b8a 0x55600488c10016 0x552048c2990121 0x1b1443541558846))) (q (q (w 0x8140ee80a10b52 0x222c462851909a6 0x1ccc22b41d38fa2 0x1b143b48117035a) (w 0x134c1e681dd0292 0x18040e9842f0a32 0x108c3e8888b118a 0x2324005826102aa)) (q (w 0x45c16c88ce822f 0x80400f817f088a 0x52614786c4822f 0x2c46184390d8d) (w 0xaec1f180de82ab 0x15c516845b0f9e 0x121c3f68423082a 0x129c40189dd0dee)))))) (q (q (q (q (q (w 0x9b42e28155119e 0x111446486c70fa2 0x82600f817f022e 0x23ac15281491231) (w 0x52621c800104da 0x2c0a4840b11c5 0x121c1ea87fc8293 0x131c48c89dd0dee)) (q (w 0x106424a810911fe 0x1062147c42104da 0x52414742998842 0x1b1c22584530412) (w 0x7c222817f022e 0x424519836e822f 0x7c4658149892a 0x24a20bfc117088a))) (q (q (w 0x107c0bf42098b3e 0x5fe08b801f1196 0x7c46581090999 0xafc08b817f0caa) (w 0x1244481417f8c3e 0x7c08b88cb02fe 0x45e1888272803f 0xf8c1e985ab0b7d)) (q (w 0x21d4227888282ff 0x29ca147c87304e7 0x1f940948d6f1316 0xc242a88e3909ee) (w 0x49a14dc47f18c2 0x171414d8a2d1466 0xd4a093c00910fe 0x1c64387830f0efe)))) (q (q (q (w 0x2db2015c5190056 0x5ac1d283471752 0x1f9402b805d07a2 0x318401580f901fa) (w 0x21e443f886f10f6 0xa6e00488770016 0x12c150c34301bd 0x3f45168a330fca)) (q (w 0x49c43b829b0056 0x21bc43d85c5088a 0x111c005887910fe 0xae4398875089a) (w 0x3642025c79b199d 0x108c015412783e6 0xae00f80ab04f2 0x7c1478657124d))) (q (q (w 0x10741fd42798c3e 0x19dc10d42bb8b8a 0x12e4112875f0556 0x3341114225840a) (w 0x7860f0859885b3 0xae01582d904f1 0x244428be3050d 0x18044a984450466)) (q (w 0x2f8c55a4279803e 0x157445f4287851e 0x2462c8b4885e3 0x2fd45a442f585e2) (w 0x191c17a844f0012 0xa1c06682bb05e2 0x336015801f04f2 0x33443a82210465))))) (q (q (q (q (w 0x892015c01f0056 0x20bc21b40cd8ac2 0x3140c642219286 0x24033427980d6) (w 0x3c2a143c02b00cf 0x6c13a80b7174e 0x24645398dbb032e 0xaee375869f013e)) (q (w 0x63c00c8943086d 0x177478586b50cc6 0x1b14365891d1266 0x41c10285610576) (w 0x12c15d42f58012 0x23942918ced0abe 0x314c62a878305ea 0x220423f84ad0906))) (q (q (w 0x111c45188ef003e 0x12e26d88fb089a 0x1fe417a8e39105d 0xed41e086e10e32) (w 0x228c4778881019a 0x136c47d809f0c02 0x53c4a18e7a819b 0x8441d781a9105e)) (q (w 0x33b426b80d312f6 0x12a15dc009020e 0x2be4110404b895e 0x1fe404881fd1c72) (w 0x239402580cd01fa 0x22040838a330576 0x11342238601003e 0xac46582871176)))) (q (q (q (w 0x105a025c0090c3e 0x11fc2af8d470b72 0x31b2066c3250b96 0x43430d42bb829e) (w 0x184205ec5f9017a 0x198c2cf812d0602 0x27c5e582750c52 0x2f40c6410d9e16)) (q (w 0x33415d810d031e 0x1f6c1a988e5064a 0x1bac387830f0efe 0x11fc2418c5318aa) (w 0x180445188ef088a 0x23ec148844d088e 0x7c440810711b2 0xc3c38c40bd8012))) (q (q (w 0x89425c85670ebe 0x5ac13c410d813e 0x20b40fe8bc1099e 0x41c1d983c10ff2) (w 0x16c110412d8012 0x1c05d80e100ba 0x3f43fc882d02ca 0x28cc05e812d021a)) (q (w 0x228c4778445020e 0xa4422684470c02 0x232c47d801f1102 0x12c45d800911b2) (w 0x240a003c02b050e 0x2204003804b96f2 0x22ea003c02b003e 0x17623f844f0ab6)))))))) (q (q (q (q (w 0x2b3c4c1815f1219 0x1d543a9891f1266 0x29445d40bd8bd2 0xf3c41740e1889e) (w 0x4361d9855b1782 0x1f040ec8933106d 0x2045d7806b029e 0xbc18f82631562)) (q (w 0x2392035c00903fa 0x38446c806b05a2 0x111405e8d6f0ff2 0x228c477801f1102) (w 0x113c45d844908a2 0x1c480805d11f6 0x26c202ec02b1196 0x34ba035c28d0222))) (q (q (w 0x240422788bb0836 0x111401588cb000e 0x116c02085348103 0x129c15b81fb020e) (w 0x22ec02e89030102 0x232c0038901089e 0x1e015801f1102 0x111420f817f011d)) (q (w 0x1c00f8881022a 0x1062b486648057 0xac02ec6510465 0x25047654081800e) (w 0xac21084ab0d8e 0x4ba05ec01f000e 0x116c1f184430b66 0x202c0478a2d017e)))) (q (q (w 0x2fe21085c50212 0x10c3d087971a85 0x17a42b0820505a2 0x21dc29c851909a6) (w 0x21cc2258453017e 0x10842e284ab156a 0x2c43c886f10f6 0x111414c888510fe)) (w 0x7c04080bd092a 0x3c0070056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,26911195140),(3,8053825589),(4,163),(5,2040039),(6,1013430323420225680),(7,101166882275464),(8,119860593524871),(9,139101174456372),(10,1843413),(11,1139547609217679473),(18,17114497145),(20,12545173134338767101957),(22,932353985658028167),(23,15503335559),(24,7821991513133123534913),(25,139649050722388),(26,9335052419175860986018),(27,9408794346274111004725),(28,9335160513814328885410),(29,56221839806623086982258740),(30,127004801384580),(31,113260906021007),(32,21104030014093996422269803700605632556),(33,68626385289987265117154891668048855090),(37,1139547058119622776),(39,1122439),(40,17114833109),(41,36573917014324077492797472),(42,1122437),(43,1187977),(46,16711950529),(47,7231902889799566033029),(48,5497692750446569726037),(49,1581168),(50,27771653583887028659818675534532577547838044766213),(51,139104865656952),(52,65894131807253458274287751),(53,990898032504684689),(56,6896712543703496560643748416192532),(57,841870561786871402707760619572),(59,2454434034649952544354424135712785),(60,136904097571014),(62,38387859393794253418905662),(63,2515318404382685625413255010041876),(66,544992733677658150),(67,108202919607636519910367311),(68,628950013665657792781098680440),(69,869295894763454600),(70,9150621005580275163241),(71,123709823860896),(72,139103590260881),(73,140203236122769),(74,12953460911),(75,7748194939520982125782423545937964),(80,31435797993682744155455493),(81,10000425012),(82,136354811519096),(83,117107988783156),(84,10000310324),(85,16980582613),(86,14295408692),(87,9408979024651333074996),(88,4612231013362437890101),(90,9335174023513229689037),(95,1121522216397947100),(96,139104932896981),(97,513166913103383048379090295134144634044448),(98,139101174456467),(99,38387859362269055960227905),(100,15101313169),(101,940872817863762158181337694254),(102,15503056991),(103,1013431976446238880),(104,1035945026108989545),(105,139103724937421),(106,124829560440669586877898814),(107,42041480590682535988797597018267041824),(108,1139547611432943809),(110,16510574808),(111,981903479713964168),(113,138553834242181),(114,127008962281618),(115,1196169),(116,60148745548323807526953054),(118,9445872513899270996140),(119,7951590967784878995428472892538926),(121,2576175538829649066693219771392066),(123,106115221454993),(128,69823915254547073863426100),(133,11438305440069556068398),(134,9150544424047322529873),(139,15839568005),(140,14093884491595489222703),(141,2089173),(142,218259904036963),(143,1860056473280094255),(144,1139547611433017560),(145,140204444393665),(146,945901049773382152848377651260),(147,788217905451991176),(150,76473708544946561602035793),(151,15369781381),(152,1315106069726666756),(153,11611185204),(154,224307217989731),(155,15369347237),(156,11074052148),(157,15369281588),(158,14966964428),(159,17114800341),(160,841837010110488526825208455188),(161,14966947936),(162,1108007568217882756),(164,139103322210520),(165,161635054764071),(166,544992733543440420),(167,15503581351),(168,15503515783),(169,4686035995257544810528),(170,623997043696816033518689198133),(171,8449478081651120414772),(172,563003285440045109),(173,12416508069),(174,15503999087),(176,140204712968417),(177,4686036000757250531381),(178,8043649698836176314504),(179,14631444625),(180,96768164659336),(181,114360820310152),(182,841868443768254523571012345908),(183,101166882259080),(184,517285692485822864636649854917315421110292),(188,981890832377462929),(189,1806001728584532012),(190,9372022446524028158097),(191,15101288664),(192,614076596539639125725982687248),(193,38387305919409498479935492),(194,122106193817088749860282421),(195,1387177408666705940),(196,14093884491596093177915),(197,3911169142677341306919),(198,102266259734690),(202,12987070839973862809632),(205,17114341428),(206,247617327702785469252217602052),(208,130304477339784),(209,693282995843076330522243399696),(210,17114505415),(211,2292174755704676234238833057022001),(212,139103590695085),(213,4686017987458252677180),(214,107598567378292548068614221),(216,901257829469620001630811988012),(219,500956126496728230441287586455320302845996),(220,9408825854980640612404),(221,170427658133519),(223,148439304757263),(224,314470019017617731374547206164),(225,8620969961438410949266135018946574),(226,1035929080371937414),(227,140754603000027),(228,1711436584052023349),(230,586817734834426487486341054496),(231,38388006967725399866777620),(232,520010942184143745670125379492119543398444),(233,304928892493192881237959220609757559136309),(234,2576145826152975325746182941581365),(235,3317764),(238,124829560440669586877898817),(240,111225344864159681416126481),(241,117110941712436),(242,71947000852865517292903444980684988448),(243,9334921797192131969076),(248,210021687222331),(249,11879702673),(250,3568541233080838878362222924400209119678996500),(251,12953460909),(252,11879686289),(253,17114341523),(254,12953460881),(255,12986944728737727643665),(256,16980582625),(257,125906430853253),(260,14093884491596093349950),(261,12550823988),(262,12013690932),(263,123154966519841),(264,139654017622222),(265,1134975281522974741),(266,168800160716414663565210438393528362483744),(267,2089081),(269,6247289199093352951668953269518356),(270,626472923332633406704087367745),(271,869299194305118384),(273,2039992),(274,172884047661098934645356030701021853646868),(275,846777896962129972),(276,846777896961998900),(277,213861857525859),(278,846774597487591476),(279,846777896022474804),(281,17181909185),(282,1387141674136117293),(284,210015244607553),(285,12953526324),(286,76171514123199271736484032),(287,16711622708),(288,846774597487468596),(289,77380661420849021262217415),(290,139101174472756),(291,7748194942845675757704143853436972),(292,115457101791184544235692079),(293,139103590613137),(294,33854018585813373099032620),(295,76776087826073664387481792),(298,130870721258093759498174490),(299,1720444884832100399),(300,14295408774),(301,1745029),(302,2576175541247758991868556340953154),(303,8302034752146697896096),(304,139103656788064),(313,9298167925025503092800),(315,2398355985198288732180),(317,125358620573792),(318,2576170585860566074028993999913026),(319,34156213156237182209867793),(320,102815344263220),(321,216060880781411),(322,139100905914530),(324,314474553079782138637051363405),(325,1878070867628875802),(327,9298167936027263213632),(329,103915527094324),(330,3911092595229719101444),(331,16980090932),(333,189339823255115323651032938547364122719164424272740405),(336,65894427027208535083647040),(342,38085074315869460088864812),(343,17114800321),(344,1261074419674251269),(345,563003285440004149),(346,1720444882952806462),(348,16980385937),(350,1072088112953719591233743126532),(352,2292174754193076188319882317922308),(354,1711473419906539573),(355,96718530149646271223537696),(357,15089914069593136472110),(361,66526158225461),(362,107603770026725006237483076),(363,1072090230086545943027448545284),(364,2040001),(365,15975173130948329078804),(367,68010084109550075327742128),(370,2089185),(371,17114587340),(372,1148539961508765837),(373,32039855012066195602448388),(374,14020088513050473668653),(375,123709689479364),(376,9372081013107238641757),(377,32038969451239472898383881),(379,1157562001888428096),(380,13758505095),(383,12544168821175965876229),(390,4686022491058282995759),(398,21878128711),(404,15973802119),(405,9408947489558740058272),(406,1387144423317872660),(412,113945944534685604750417968),(413,93091900305311561828311093),(421,12545173125540526235653),(422,911231467481445198121057140781),(426,15053020595190753755202),(427,1139534415010627648),(428,34714656182836671956746279733884818011229348438048),(430,4237628925241904570891219137067151019399708676),(431,1035944469373296661),(432,12544236376817899044868),(433,125359292514404),(435,126045163959114853190877234),(436,222656809418773),(441,123709353992340),(443,172884214037719771400932070998304895778876),(444,126941195970631135958433804),(452,13208413748962578186278),(453,11363685274753373151252),(454,138555177050236),(457,37480832969673354212917292),(459,1720444885033164879),(465,114859316629765052390809620),(466,936844940499099788),(467,1144041314314813586),(469,1315106069726666773),(484,15101280465),(489,135255031505112),(493,213861052088403),(495,117112150016204),(496,16980418773),(499,1052357243690982083009507115055),(503,1031447466413039637),(504,136905708208180),(509,136905708208321),(510,917568),(512,544996584786927663),(513,1711436585125773363),(514,139103322153108),(516,616559429417263561557463048254),(519,14899937478),(522,17114529927),(532,119860459266210),(533,130871238059675543442726944),(539,8191210147225114247300),(540,4686036006804967137333),(541,4685950410921437724716),(542,61146779990770191806619569453269368848),(543,169329421623301),(544,9076797986748818030644),(554,1567320846489067604),(557,9798992004),(558,572025880273846364),(561,12953559092),(565,9372054001961546662086),(571,102770058275970783453020165),(579,1441214007528095761),(587,14631420108),(596,140201625632928),(606,125909248548916),(610,1139541012484047021),(613,9076798003243237605538),(614,1153057859149496440),(618,13208413752811003355174),(630,1711436585126076507),(639,10000318516),(648,130857387475110),(650,8458064417648051617995524340817952),(663,1387155418836852789),(664,13577312602189103489072),(665,4464621029774571585553),(674,1878069770868924493),(676,1441187619047702549),(677,9298113837849777807413),(679,13429788191944442740780),(685,1818837),(690,59485184138906111196473273614839693356),(697,945896811412502722554310058062),(699,13503584176538181550126),(702,1112492474402897972),(706,1843407),(707,139654017433774),(708,114859759342613973703311405),(735,137454054760658),(737,314474553079777631738687881296),(748,11363644756101494644740),(750,128462463042712374295805999),(752,2097401),(761,15053110685878018850874),(777,999903583431557262),(806,1153060609606778932),(814,26105888772),(816,26374324228),(817,26642759684),(819,1751958533056086060),(820,27179630596),(821,27448066052),(823,15385147558008749203476),(824,563000536660975669),(826,864795043981426740),(827,3547445),(828,37783396479476740926119956),(829,36284957532164),(831,3252489),(834,3318031),(835,3350799),(836,3547409),(840,3514649),(841,3547417),(843,3350811),(844,3318049),(846,3252517),(848,3350821),(850,3252519),(851,3285287),(853,3350823),(854,1769972931565568044),(855,1022420481855488052),(856,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(865,3350833),(867,138555176222816),(868,139653480751310),(871,911231467998003576728762228781),(877,3547447),(878,14499618272979467206722),(879,14794766178158820032578),(880,14942340130748496445506),(888,38085074315869460290191404),(889,1720444885033148487),(892,1204276),(895,3547457),(901,3187055),(903,3252551),(904,3318087),(906,222657145110611),(907,218259098599507),(908,14610298737421724516418),(909,126045274639577095753859122),(910,224306412552275),(914,544997683828891695),(916,3318097),(917,13208440776058035019846),(918,1878068121400131634),(919,3219821),(920,3252585),(921,3318109),(922,1441221704109490224),(923,1400670067352027156),(926,140202632241312),(928,202317321011280),(930,13134644792563942072388),(931,3318111),(934,435582533445409076593525453312685498605600),(935,80273342496875),(939,4464580493531446640672),(941,3514721),(944,77380587498732847335899188),(947,1441187618913476640),(949,1139542110049198132),(950,3449189),(954,3383655),(960,135255434084559),(962,93090977841985094202859570),(964,3285357),(969,17114505423),(974,3481969),(976,32040076422541273222185026),(978,1860053722890649650),(981,1117012568181407864),(985,544994935452770340),(990,139653479907412),(991,544992733543440404),(999,118761014304901),(1000,1008859098793811989),(1006,572024229797994543),(1007,1720444884832075841),(1009,1148513574035144756),(1011,61578355843093),(1012,127008694206600),(1018,139100570148916),(1023,307042076661112988414421516332),(1025,1387177409069359124),(1027,4612231016111485501508),(1029,1843335),(1030,309517654397566402960363356180),(1031,311995045965466587571887415362),(1032,1135032458745421929),(1035,2555863416549102285388901706727490),(1036,1135033558257049705),(1038,69289741610123846512237058394652581940),(1039,62871226962398830050476096),(1043,1026937271394050132),(1044,2576175541247758991867456695083074),(1046,136348636741648),(1047,136354408792184),(1049,1441221707330756625),(1050,123314344747336099095494722),(1052,116556286443604),(1068,93700274415803792303333429),(1071,7748194943147759593633509854953534),(1075,14832804046),(1076,1013429777422925957),(1086,37480611406061045989883948),(1092,923334691372802184),(1094,38387564200831633758478368),(1097,7674768869354546274440),(1098,138554371571901),(1099,4686036011203685048382),(1102,1441220604597739537),(1106,113263389139078),(1110,77380587498732848208527522),(1130,115460939060763134205345854),(1136,1711436585125814331),(1142,1860040527677202491),(1144,227056332455986),(1156,15100575796),(1157,76776087821561268934590556),(1160,3416421),(1164,169330495422517),(1165,572025880273395757),(1167,3416445),(1169,572025880273715260),(1170,15090697706923750588424),(1171,17181909205),(1172,14093884496544566927422),(1174,1130524467246309524),(1176,140202632478930),(1177,3383679),(1178,3137917),(1185,106115691282594),(1187,7748648029806600979625441287831591),(1188,14020097521898996146268),(1189,1396185711593791535),(1192,1157565308677881920),(1194,140204713124056),(1195,38085074455495893286748226),(1197,4612231013362102345748),(1198,38387896273767753061204000),(1199,314473646385412920766806753312),(1202,111225640025578959729721392),(1203,4169401061503622692881),(1204,91268995678343),(1206,3416405),(1207,29319919527918515348176916),(1208,16980353230),(1213,15504023718),(1214,2892097),(1215,4685981937217804017684),(1216,15503917266),(1217,1720444885033402462),(1220,11363649242107861958661),(1222,990910679573217485),(1227,1720444885033402430),(1230,14899937415),(1231,1720444884831944769),(1232,1720444885033271361),(1236,544971293066657824),(1237,544971293200875552),(1242,66524010545172),(1244,169328347742228),(1249,262470492037476332793191841836),(1251,109412279795844),(1254,3088693),(1259,14093884491596093440062),(1262,3416373),(1265,135254427451527),(1267,77378373745322217581068448),(1268,38388006967746293205270608),(1269,29319845709414273399390228),(1270,3514709),(1273,19663437828),(1274,3449209),(1275,869296994543485073),(1277,1720444883154198590),(1280,123314603042287727034376258),(1289,1391681012522254396),(1291,218257487437833),(1292,1396185707835703334),(1293,9482747966750613733440),(1294,4686035995257544867872),(1295,1031448573240721544),(1301,3911007013090755969028),(1302,135254830153875),(1303,169328817643556),(1305,2072795),(1308,1441221704109391904),(1309,1139536614974398628),(1312,170428463489062),(1313,1711437685778645084),(1314,1396185707835727910),(1317,1711437685778513980),(1318,29319919527907518889558048),(1326,1153027619828400290),(1329,567044848352607465658708041748),(1335,63474551769304308966083993069517905969),(1337,169330495365156),(1339,1711498158918287452),(1342,15200680126069894455316),(1344,12987070831177568526368),(1348,34156139369260889183625233),(1355,1387155418031472676),(1356,945888953394666210917825888276),(1368,106115557081250),(1370,16711925973),(1376,990909028627644563),(1379,4169401060404111065105),(1382,14020088513050473963612),(1385,32038969451243321323520021),(1387,123709823778976),(1397,15503991003),(1408,1153045214162190496),(1410,1153045214363582624),(1413,1720444884026663003),(1417,4686036011203080994878),(1432,13208364209916567396390),(1435,111225861422538290866479152),(1437,170428396429350),(1439,1071978770998018193),(1445,111225344864159682825822285),(1449,202317321011248),(1455,38388006895683750760792096),(1456,4685909893919564873760),(1458,1531277205727518788),(1459,12987079838376621940768),(1464,314466089898014508338383159316),(1465,37480611392548597437677612),(1469,10805051408),(1472,10330555025432120655880),(1475,1139529467276443853),(1479,1720545490481061935),(1481,936845490254913669),(1488,1657386792460812368),(1489,17114554566),(1493,12987070831176964505632),(1494,208924121587772),(1495,14020097521898996146236),(1496,32038895677780574549164076),(1499,208915598762076),(1500,1892565),(1503,1148555359906676926),(1504,9150521906049252991096),(1509,314468809833471633322033012780),(1514,15503966421),(1522,886461786031288140784654999584),(1523,1261054627055542277),(1524,15385147574503101579341),(1526,841831266974935055394060533764),(1527,886471457437845056170932953120),(1528,66522601127944),(1530,138553431408764),(1533,13134550210374026240036),(1534,14765695124),(1536,210015244607582),(1537,14093884498193834369118),(1538,1819512527936544812),(1541,544992731664121864),(1544,115465402853049207104331808),(1551,544988885588361264),(1559,224855832674325),(1560,1585320401255948368),(1563,111227706096945661955858512),(1564,13577312602188096593959),(1570,1139547059999326328),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,1576329145188327502),(1580,122609774608468),(1583,1153060607593439420),(1584,122609238278208),(1585,61151911480016112704235382378468868142),(1588,12986944723789791100945),(1590,127008492798118),(1603,29319919527918515347783700),(1606,91881941247319434204643361),(1613,544988887534764064),(1617,15385134050510751096882),(1618,6287809451552621450102222394589188),(1621,1396172513696170031),(1622,108210888628098510292271182),(1623,13208337187768711651407),(1624,14093884491595489370191),(1628,1531279404817883141),(1632,1531292598890307652),(1636,314474553079800153585719410768),(1638,66800826099900788803485832),(1639,500916249433740747871160036878566971506754),(1640,15680241429891399876688),(1643,855780147206504593),(1649,9335178527112722612397),(1651,129757876101284),(1654,15973802213),(1656,219908701585491),(1660,140200551743650),(1662,127008694272147),(1663,4686036011203349512284),(1666,13134590746619634556964),(1667,572025880273862718),(1668,17114652897),(1669,1531276106215890964),(1677,169328817643540),(1679,12987016787981436035104),(1682,459403448962834436),(1686,14497210503),(1687,120960776315013),(1691,7231862348606625349765),(1696,421971239011997594219998423206643347464245),(1698,1013430876934627488),(1699,15973802210),(1700,113945944521174806136946767),(1704,14020088505352482988085),(1706,14905446628856040955950),(1707,15369674900),(1716,6896281737547621379734303440125972),(1717,14093884498193834369086),(1718,16980287693),(1719,1585329197751713809),(1723,1441205211435089968),(1724,572017632392921147),(1726,13134550210374361653293),(1735,37783396443433098956726304),(1743,1139532215585603648),(1750,544997681681260576),(1752,14093884496544566591535),(1756,111225861386506744799698991),(1758,762659319474213650280048918532),(1770,111225344864159680141066285),(1772,13208377720715449483311),(1775,139100905013300),(1777,13577312604388730724400),(1780,1153045214564909149),(1785,77078245480481431733387424),(1789,2535563671855448907461402672087084),(1791,1585329197751697425),(1796,932341890627543176),(1808,1026943868463816800),(1810,14316060564865128243204),(1811,126459139006569),(1813,932333093527847048),(1814,12987016787982040031264),(1815,32038969482772917231403012),(1820,139103590523025),(1831,1035951067718557792),(1838,1000352270494138392211066626080),(1840,999912929481719953),(1845,881497936615941464543983828997),(1846,11806353092076257009681),(1849,1013428676568686728),(1862,122113314206249757130063904),(1866,224854557499413),(1868,13134568226422339477509),(1875,911162256773433678778197188645),(1881,210015244501051),(1883,17114800353),(1894,16980385985),(1895,14093884491595690663998),(1896,1589821251701178373),(1899,76473708738658527365038268),(1913,4686036011203483729982),(1919,15089995133836673368108),(1925,210015244632123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720617 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac0dd8c390385 0xae6ec8564803f 0x3892040c1071cc1 0x197433b896d17da) (w 0x1d7c3aa8ed10906 0x2f604f84bb044a 0x1ac0c6894319ad 0x20b40b280bb018a)) (q (w 0x4b405e80fd0ff2 0x1c2b081071466 0x23ec15f88a311de 0x232c02580090c02) (w 0x1ae47280671176 0x2044a180570301 0x2f407e87f900da 0x1584083812d094a))) (q (q (w 0xafc45188ef000e 0x19c45d860111f6 0x1ac62288e51196 0xad2035c04b0012) (w 0x47c33b89330436 0x12d42cf875f0ea6 0x2f2040c20512de 0x31604f8081019a)) (q (w 0x20b40b283e5082d 0xc9406280fd0ff2 0x11fc08385cb1146 0x23bc15f809f0102) (w 0x23ec519812d000e 0x19c45d88cb0c02 0x156a025c04b00d6 0x17a4003895d08fe)))) (q (q (q (w 0x722033c8fb0ac2 0x2f2c4e18d6b126a 0x170c2a084810906 0x7f408682891992) (w 0x1c03380fd0ff2 0x23ec3ee88a311de 0x239447d808d0bd2 0x347c768819c80cf)) (q (w 0x25742408c531402 0x14dc53e406b8bd2 0x4dc02d8933035e 0xb8c14e89431ad6) (w 0x1ac07e87f903fa 0x9c446c86b70d6a 0xacc079826304d2 0x1f7403388bb013e))) (q (q (w 0x23bc00388e50ac2 0x41c2f488fb1146 0x25240ce40678012 0x2eac3aa8ed1123e) (w 0x7f40b589e680d7 0xecc1e087f9105a 0xacc131810700d6 0x3ac20b406b8012)) (q (w 0x20b46a380830b72 0x250c0be805b064a 0x3f43fc81fd05c6 0x22ec159826300d6) (w 0x41c03385cb1772 0x2404003861f0ca6 0x2446588fb0096 0x37cc2f38acc80b7))))) (q (q (q (q (w 0x1d54768891f033a 0x7f45e040679756 0x19c1d983c10ff2 0x129c15b81fb020e) (w 0x23ec08d88bb0b92 0xcac0bc4067800e 0x3f43fc82b703f6 0x12c480806701f2)) (q (w 0x16c48185c91196 0x31b40b2803e8097 0xc945d184a901ea 0x41c0fd82b7094e) (w 0x12c48181fb01ce 0x284c68d404b80b6 0x9a413886b080b7 0x11e4028808880cf))) (q (q (w 0x7945dc88e480a3 0x240429c8d510f9a 0x1c05288d900a2 0x23ec07f88a311de) (w 0x146465804b1102 0x105c42c83d70e6d 0x239423f85cb064a 0x1c15281d516e2)) (q (w 0x23ec07f88a311de 0x3b4415e406b813e 0x3fc5638dff0ebe 0xe940c64083813e) (w 0xba439e83b302d6 0x4142538ed10976 0xb5c39f40898012 0x12ec1da89571a16)))) (q (q (q (w 0x27c07f8d1f096e 0x23416b875e811b 0x9ac515408d81fe 0x234160829f0546) (w 0x3fc4518089011b 0x23ec04187f91206 0x20c416800711de 0x1c02888bb00d6)) (q (w 0x12c44088fb11de 0x314c25b404b9196 0x1bf43af8e5d1a3e 0x205a028c6910d26) (w 0x347c25b84bb07b2 0x1a4c4b6875f07e6 0x5fc3d5406b8d1a 0x107c24a80cf0b0a))) (q (q (w 0x2260258881022a 0x250a052c0090319 0x2452e40c58012 0x3860048284819b) (w 0x2ac2075c0090525 0x2445640f38012 0x44600489f6821b 0x1f8a08ac0090851)) (q (w 0x2467c41378012 0x596004825e82bf 0x271a0bcc0090995 0x2401a417d8012) (w 0x6060048436806b 0xea01cc0090071 0x240dc403b8012 0x24cc10483f28013)))))) (q (q (q (q (q (w 0x636346868b12da 0x5220cec5bf092d 0x12c0a4c41f08e6 0x195424980c8835f) (w 0x121c3fc8113099a 0x2404136866f0dee 0xafc00388fb035e 0x5445d809f0112)) (q (w 0x314170404b8096 0x226066810703ee 0x32633b852f1455 0x22ba0d7c2a50811) (w 0x318455a41b98ce2 0x6ee21183dd170e 0x407e83c10179 0x2f415087e4817b))) (q (q (w 0x28b422d80551466 0x21cc43d8601133a 0x2c43c85610376 0x2f62e2842301b2) (w 0xd1443b85ef01d1 0xecc02b8e390536 0x3f404087e51b3e 0x129463081c106d6)) (q (w 0x21cc04f80bd08fe 0x21ec43a85610376 0x180406c888510f2 0x20621185c50016) (w 0x171449383fb0cad 0x376451540bd8846 0x1f0206cca7d0eea 0x146426989490086)))) (q (q (q (w 0xb6412740e98bd2 0x20604084230b8a 0x118422d811510d1 0x202c06780bf145a) (w 0x3a40848877092a 0x1b1c0058879040a 0x108c2e281210956 0x20402e888500ba)) (q (w 0x28b400c817c8103 0x2dc23f867b081e 0x27c0288ac716e2 0x3fc15280ab1166) (w 0x171400588df11d2 0x1c02580810846 0xd8c01a40518002 0x6bc5c380c10826))) (q (q (w 0x2fe21185c507ba 0x2d43f5805701bd 0x28cc10e80d704fe 0xa942b0842301fe) (w 0x1f6a05ac04b017e 0x75402282390856 0x3fc04f818d016e 0x37a067c2a50002)) (q (w 0x2d206bc0571c72 0x222205ac007019e 0x15c06f810503b6 0x1bd43f58a331aee) (w 0x22c428c81dd04fe 0x2d406782a50ac2 0x12c2118007017e 0x20c12587fc816b))))) (q (q (q (q (w 0x23dc21180c1117e 0x17144f18016817f 0x5e02583dd0846 0x5c45f80a10119) (w 0x2fc46e851909a6 0x14405a88f701fe 0x1c0258081040a 0x30413d40178002)) (q (w 0xbca028c423035e 0x1fb444680b704ee 0x23140008205041e 0x2363e8897f054a) (w 0x74c22d847f1459 0x37c46087cf05f2 0x28cc046805701ae 0x14445787d1031a))) (q (q (w 0x5c46188cf054a 0x20421185c50016 0x239a00bc0070096 0x22f2028c8e902c6) (w 0x22fa046c439019e 0x144046890502b2 0x55446740518016 0x20400b80bd00a2)) (q (w 0x73a00bc0070096 0x146152843906be 0x1ff417d80571ce5 0x1bdc2cf848707ee) (w 0x1b344ee805b13da 0x14445f8919013e 0x5409086c704da 0x1c04080170956)))) (q (q (q (w 0x12c21185c50016 0x23f4055804a802f 0x1c1fe80ff02a6 0x641b5818280a3) (w 0x28b4207845b022a 0x2dc423f80dd133a 0xa9402888b90fce 0x227c21185c5000e)) (q (w 0x3fc47f804b11d6 0x14600b83fd1192 0x9b42f487e700b5 0x5409086c71172) (w 0x23fc1fe80510956 0x108c2e28007002e 0x8f41ff40178096 0x48c0d2886700f2))) (q (q (w 0x255475b879307ba 0x1460258423002e 0x16e4398a1b0465 0x116c09785b91261) (w 0x17142538415145a 0x254411940798846 0x20621189551106 0x1464269853901b1)) (q (w 0xbdc00c887b10ee 0x28b42f0845b0c8e 0x108c2e284a7082a 0x9a413880010c3e) (w 0x21d404f82b300f2 0x1c028805b0102 0x5c1578eb70c3e 0x6433d40518096))))))) (q (q (q (q (q (q (w 0x105451680b708b6 0x84c0418bf500d6 0x430f88f3117a 0x45c458401981fe) (w 0x354422d85370a72 0x31643e68415145a 0x56445988b503ca 0x171400580ff0032)) (q (w 0x421189550c3e 0x6e4466400b827e 0x108c4aa8eb70016 0x5c0038051027e) (w 0x4fc2a540078096 0xabc003887f1192 0x108c00b8eb712aa 0x280414440078096))) (q (q (w 0xf22005c48118a6 0x34b40084017960a 0x66191802c8023 0x334044809501e5) (w 0x12e0628180805b 0x1464808ecd1101 0x16e0f980e10219 0x42a035c6130149)) (q (w 0x198413a86a302ea 0x65c000865d0dc6 0x20e0008a2a8103 0x1b6c1028401003d) (w 0x1e743d689330f72 0x7e00385d30f6a 0x11442248d490dc1 0x9a44a485390d6a)))) (q (q (q (w 0x2263d7891f0bd2 0x291411c89471471 0x24cc3dc86db0dfe 0x3fc00385d30f5a) (w 0x2862a48218811b 0x120405c86630d29 0x17c475982a904aa 0x86451780230002)) (q (w 0x3a9a055c2050cee 0x8640118a2b0332 0x40038205145e 0x2d60c98dd48047) (w 0xf6a005c00b1805 0x1a6c115872d1862 0x1b0c38940bd8262 0x3b3443d40bf83d6))) (q (q (w 0x14a447b88f30fbe 0xd5c45e40c18a5a 0x27c20288be819b 0x100c10c40cf8132) (w 0x36610b88e881af 0x15ca06ec2171209 0x37e38b8cf1069e 0x233a070c2171109)) (q (w 0x9a405540e9842e 0xa9471780a081e7 0x28604d820507ce 0x23da085c2051949) (w 0x85c067410d842e 0xe2c06b40cf800e 0x17bc24240d784e2 0x9ac11a8734822f))))) (q (q (q (q (w 0x5341d587be8243 0x1a7443e8123800e 0x1c54476412f8d62 0x1aa4257828307f2) (w 0xac421f809b0d46 0x12040428d250296 0x1a4c75982a90156 0x1ebc4b687b90cee)) (q (w 0x1c2eb87ad1266 0x9844734131825e 0x12141ec8cf0827f 0x1a9c14187470e5a) (w 0x2140a586a30d52 0x3acc1548f0b073a 0x175c3d689330f5e 0x4bc2f88207000e))) (q (q (w 0xeec3ff412f8262 0x7c2f784830b2a 0x1b6c08f8249171e 0x1e743d689330f72) (w 0x15a400385d70f6a 0x54e062806a8263 0x1e820aac131025d 0x7c2ca853106e2)) (q (w 0x24cc3dc86db171e 0x175c3da879d0f5a 0x17bc3168569000e 0x55400fc2570556) (w 0x1eb4499812f0ad2 0x202097c0070bae 0x5564da87bf1312 0x175c3dc86770db6)))) (q (q (q (w 0x2120acc205000e 0x20a0b1c0071a4a 0x56404d81630552 0x1ea0c6c12f0303) (w 0x22ba0ccc58b0b1a 0xf040f040cd819a 0x1bac13a8218834b 0x36c44fd86e10b42)) (q (w 0x24cc3dc86771d9e 0x39aa0d7c1750f5a 0x16842d286270962 0x1ee433b86931312) (w 0x1eb449987af1222 0x302a0dcc0070bae 0x3154258867f0092 0x86477f8a008093))) (q (q (w 0x12431385a10bde 0x6bc0da85990372 0x1eb449987b90cee 0x15a40d28b4b02ea) (w 0x1c2eb87b50f3a 0x69674a83548093 0x1eb44998ecf13f6 0x1ed43ce85691696)) (q (w 0x6920d7c0070bae 0x6d42cc83b51616 0x24cc5a58049035e 0x175c3da879d0f5a) (w 0x7c024c569000e 0x24cc097818d0ad2 0x7e00385d70f5a 0x1e54355814b0109)))))) (q (q (q (q (q (w 0x378a097c0070aee 0x1cbc35f854f03d6 0x2140a586a30d4a 0x4bc1a4839d1ade) (w 0x1ed43ce87b70eb6 0x86a097c0070bae 0x1ee433b812f040a 0x1662097c0070bae)) (q (w 0x7ac0c6c5950362 0x1a9407e872f0d7e 0x58c0a582b10d46 0x1fc3df821b1676) (w 0x19dc34986db025e 0x175c3da879d0f72 0x318a03fc007040a 0x1e3435f81eb0a9e))) (q (q (w 0xf041da83bb0e16 0x2f434d86a10d3a 0x1bc41298123029a 0x27c04d8163055a) (w 0x1d6c3d7820500fe 0x175c3da879d0f6e 0x11e45fe407f800e 0x85c091c8bf017b)) (q (w 0x564097c099013e 0x1fe00380dd00fe 0x37410b8ecd119d 0x1ee434981a282b3) (w 0x6da0d1c0070bae 0x6320d2cc390366 0x1e240d28085036a 0x10043df82750dd2)))) (q (q (q (w 0x5d42eb87b50f3a 0x1fe003815900fe 0x1b6c03f820502a9 0x1c2eb87b90cee) (w 0x1c00f80dd025e 0x157c12387be803f 0x1c070887919da 0x1fc0c0887680ff)) (q (w 0x175c07087ad1266 0x2f4439407f800e 0x220c03f8099013e 0xd141f280e680ff) (w 0x2bac1e48495081a 0x55619285cb083e 0x21d403f80490261 0x7c43c80e102aa))) (q (q (w 0x31c003401f800e 0x1fe0c58a448093 0x4c657583c90fd1 0x19dc36d832d00fd) (w 0x1fe00385d70f72 0x1fc04d82a502c5 0x19dc196805280ff 0x14e00385d70f72)) (q (w 0x14c161818b0109 0x1ee433b832d0f7e 0x1c09780070bae 0x58e10b88dc810b) (w 0x1c03f808501b9 0x36c460f827c80ff 0x46415385990a62 0x77c0038db90ad2))))) (q (q (q (q (w 0x4663928006810b 0xf0c1a785f30e35 0x198c33580030e4e 0xdc4102898909ba) (w 0x1d0c1ec84568007 0xc33183f507f2 0x339c0b1898909c6 0x1664094853706e2)) (q (w 0x10044da85330b2a 0x1ee433b82050546 0x1ed43ce87af12da 0x4640ef81750bae) (w 0x36406e812f000e 0x1e7400f807f010a 0x175c3d687b51266 0x35b40a14003800e))) (q (q (w 0xc1fe401f97aa 0x4fc0aa88c880ff 0x12603f80030092 0x12403fc21711fd) (w 0x22e2001c003000e 0x11fc20b4049802a 0x1cb449983d70c4e 0x172c2e887af0f5a)) (q (w 0x237c0868205064a 0xc29685290a56 0x12bc04b4003800e 0x2d941fa83f9089a) (w 0x1a4c2ec843f0562 0x1ebc4b687b90cee 0x1c2e987ad1266 0xf844598085813e)))) (q (q (q (w 0x1c28f8e270002 0xff443c8ecd1186 0x25e47380010006 0x347c370874d1c59) (w 0x389c1f088b316ce 0x1d6c3dc86ff1cba 0x238c00385d30f6e 0x239c04b813f01fe)) (q (w 0x54a04bc0010006 0x6a40a783af094a 0x25ec6768211020e 0x214413887309ae) (w 0x2ee4003851f042e 0x2f5445e41198002 0x33b410883ad010a 0x428f81191022))) (q (q (w 0xc1fe8007042e 0x2aa08cc0970002 0x24cc3dc808d04ca 0x46400385d30f5a) (w 0x105c0f8887c811b 0xfd42cf83d704ae 0x27c16985d9087e 0x1ee433b801f019a)) (q (w 0x1eb449987af12da 0xc942e580070ba6 0x7e00380010a3e 0xff2055cecd10ed) (w 0xf5c4c0401f803e 0xbbc04f82fb07ea 0x107c00a8aeb019a 0x1ebc4b6801f119a)))))))) (q (q (q (q (q (q (q (w 0x7e19280070ba6 0x21640a3847f11a9 0x1ee436d82a5148a 0x7c08cc7ad1266) (w 0xc04b808d064a 0xe00385d30002 0x11fc47883d7082d 0x30042e58205064a)) (q (w 0x1eb4499800311be 0x5e2001c0070ba6 0xe406983d7094a 0xa421f816307ea) (w 0xb4c5398a330102 0x25b45dc88bf013e 0x1ee43d786db0cee 0x172c10b80dd0ba6))) (q (q (w 0x7e003800301b2 0x2dc1518e6d0cf5 0xac404f852f0106 0x1bfc3498677117e) (w 0x42e987b91772 0x1c10b810d01b2 0x7e001801f01fe 0x15c3fe80fb17e1)) (q (w 0x3841e487e9008a 0x233c76680cf15d6 0xc06c80dd003e 0x346a001c007042e) (w 0x7e00389b5032e 0x26404f80bd1165 0x174c4e6801e8073 0x239c01c8045800e)))) (q (q (q (w 0xebc1d6806a8073 0x25ec676846b029e 0x1ae19285cb09ae 0x139c05a84d102b9) (w 0x1e743d78911029a 0x4ac00385d30f6a 0x1ac45888270a7a 0x21cc1fe80c5020e)) (q (w 0x27c09181191772 0x1ee433b801f0132 0x1c10b818f0ba6 0x1ae0018039064a) (w 0x11404f8bb91179 0xe001803900d6 0x3d201cc4a51cc1 0x33b436483af094a))) (q (q (w 0x232415c87f680d7 0x8c05a82468103 0x24cc33b85611e16 0x1dd410283e70f3a) (w 0x1ed43dc86db0f5a 0x42011c0070ba6 0x8c09182591466 0x35b420d83e9042e)) (q (w 0x2fa008c0070a3a 0x1d045a98cad0782 0x5cc0bb85290a56 0x1dd428e801106a2) (w 0x174c3da879d0f5a 0x4600183fd000e 0x27c1e084b10345 0x8c60088b50e82))))) (q (q (q (q (w 0x1e743d689330a3a 0x1c2e980010f6a 0x236008800307fa 0x15c71c8e09092d) (w 0xac407e87fd03fa 0x1c08381630bb2 0x2fbc6468964812f 0xf6414a8a010ac6)) (q (w 0x37640d68a2b11da 0x1eb43ba89110a3a 0x1ed43ce87b70eb6 0x134c04f801f05a6) (w 0x1ee433b80290cd6 0x1c2e987af12da 0xa432e86bb07fa 0x38445f8a33012e))) (q (q (w 0x19dc349808d021a 0x4400082170f72 0xc2e987af12da 0x9940854011800e) (w 0x8e415281210592 0x27c091401f8002 0x7c08681f50132 0x1b6c37f82b10002)) (q (w 0x24cc3dc86770d26 0x85c07f85d30f5a 0x460088003000e 0x4135826515a5) (w 0x2b4a00fc2051956 0xb245178191053e 0x1bfc0fa801f1352 0x407f86770d26)))) (q (q (q (w 0x1ee436d82051956 0x103a00fc0070ba6 0x35b420d8143006a 0x91c2b083fc8053) (w 0x81416980450bba 0x1b6c3da809f006b 0x174c3d689330f72 0xa60038029019a)) (q (w 0x27c1b08dbd152d 0x304462404593e6 0x1eb44998029011b 0xa630f80070ba6) (w 0x1c014815901c1 0x17bc651899e8053 0x13f41e3837906aa 0x24cc4fa87af0ada))) (q (q (w 0x1b6c52282050f5a 0x167404340978f72 0x8e43ef81d10c5a 0x3ec1584087854a) (w 0x21c2b08393012e 0x10fc4c4802108aa 0xb2c33487290e66 0x346c1f3832d1aaa)) (q (w 0x81409080a11372 0x1a4c36d86ff0f6a 0x8e43ba87b90cee 0xa42e887ad1266) (w 0xfbc4604097800e 0xc0088096816b 0x1214387874a812f 0x17bc2808399195a)))))) (q (q (q (q (q (w 0xa9c314862d0b3a 0x1eb449987750ade 0xad205fc0070ba2 0x1d1c1fa83d9090a) (w 0x21c35a80270ada 0xa940908a730192 0x1dd43d7896d0dfe 0x2fc3d689330472)) (q (w 0x1ee433b852f013e 0x25c013c0070ba2 0x21e00180110052 0x4427c80491c9d) (w 0xc00380870a3a 0x2dc1a580448093 0x1e1454c4097813e 0x8141528a4509f6))) (q (q (w 0x19dc36d809f0a36 0x24cc3d7896d0f72 0x2de00385d30f5a 0x25b404b80fb0101) (w 0x1ee43d786930cee 0x4401480490ba6 0x1c043851d0a36 0x28cc04740498006)) (q (w 0x12600080488103 0x85c4678015117d 0x20205fc007010f 0x14a040c47301f2) (w 0x25c16d851b17ca 0xfa401b88cf0102 0x1a4c37f810d0002 0x1eb43ba87af12da)))) (q (q (q (w 0x1c2e987b90cee 0xa415f80bf013e 0x4600180110092 0x1c1fe88190045) (w 0x4400188f309f2 0x8c479801e8047 0x2332011c0110006 0x4401188bd002a)) (q (w 0x27c47980348053 0x24cc3dc86db0f6a 0xd600385d30f5a 0x229c01a80b7004d) (w 0x4400180230052 0xc06e80068007 0x13403440038022 0x444008cb9308b6))) (q (q (w 0x162c67f402382ce 0x33c42248c311306 0x22408e87a50e2e 0x1d6c499806702f6) (w 0x247c1d181870f6e 0x19dc68d82050f5e 0x1eb42f4811f0f72 0x237a013c0070ba6)) (q (w 0x61c04140299772 0x37c1b340358cee 0x9c3c880351312 0x24cc03386ad02f6) (w 0x1ebc48f83a3030e 0x1ee433b8d1b040a 0x174c3d685e9023e 0xe43f84027800e))))) (q (q (q (q (w 0x29045dc829d01a2 0xac40c580f901fa 0xfa40148035004e 0x61c00086930db6) (w 0x19dc3d7891f0746 0x1eb42f4811f0f72 0xde00380030ba6 0xe8c01380890109)) (q (w 0x19dc68d87af123e 0x1eb42f4811f0f72 0x22d201cc0070ba6 0x12600385270162) (w 0x25b4013803902e1 0x1ebc48f83a30002 0x1c2e987b90cee 0x209c03588b2804f))) (q (q (w 0x14845208085053a 0xac44c4818b01f2 0x19c01a8731004e 0x346c08f80370092) (w 0x1eb42f4861f040a 0x61c00086930db6 0x19dc3d7891f0746 0x1c00185d30f72)) (q (w 0xde252813c804f 0x3cc48d80290105 0x17a408f87b91266 0x26c00385d30f5a) (w 0x20a014c003004e 0x3cc08f80290092 0x24cc3dc85e91236 0x1c00185d30f5a)))) (q (q (q (w 0x112013c0270136 0x22fc178814108ee 0x19dc30082171772 0x174c3d7896d0f72) (w 0x400389b50006 0xa6003802701b2 0x27c00382170f79 0x1c01380d90052)) (q (w 0x15c0b38892804f 0x9445f402983fa 0x11607381688073 0xff4003851d0015) (w 0x177400086b70d6a 0x246c36d87b5040a 0x1ee43d6893301e6 0x1d3a005c0070ba6))) (q (q (w 0x11fc6978ac1133a 0x106c083844504c6 0x2edc5d68c010092 0x247c300800b058a) (w 0x174c3d689330f5e 0xa43fe400b800e 0x129424f8d6f092e 0x41c10b855b08fe)) (q (w 0x1c2e987b70eb6 0x1c00580e107fa 0x19e419d83f88053 0x27c0588a730282) (w 0xa401288bf05e2 0x1ee433b86010016 0x1c2e987af12da 0x7a005c0270006))))))) (q (q (q (q (q (q (w 0xc00582bf058a 0x9c2e987af123e 0x19dc06b400b800e 0x7e3d7891f0f72) (w 0x17a4013c11f0069 0x174c00f87ad0f72 0x5544674029800e 0x36404383e9004a)) (q (w 0x17a41588026806b 0x1ee4349801f0f5a 0xd400180070ba6 0x290a013c0070016) (w 0x10c44c181bf0332 0x290438b8cf1069e 0x1a940a5872d0206 0x8409a86850d32))) (q (q (w 0x1ad4358817b0036 0x47c01489890d6e 0x7c2f48205136a 0x1ebc48f86890db6) (w 0x19dc0c387ad1266 0x12600385d30f72 0x3d405d803f0089 0x1d414e81db01e2)) (q (w 0x40c520859708fe 0x18141c883971962 0x1a64352814b0082 0x1ac41fc83f51a82) (w 0x10fc02481290d6a 0x346c4da811f0052 0x1b6c00f85e90002 0x1eb449987af12da)))) (q (q (q (w 0x19dc0c387b50f3a 0x1c01a85d30f72 0x9c005800301f2 0xe7c1d08982807f) (w 0x19e46a0839700f6 0x1cb408181ed01be 0x1e5409a86990d76 0x199c0bd801b0042)) (q (w 0x262435b86b50d62 0x346c4da811f0052 0x1ebc2f48001040a 0x24cc34486db003e) (w 0x1ee433b81870f5a 0xfc00380350ba6 0x6e0058003004e 0xe9a00fc0151165))) (q (q (w 0x2ee4457402199fa 0xf7c0ce40279186 0x10941b98d45125a 0x7a014c10908da) (w 0x27c005802702aa 0x1bcc18e401b8036 0x61438882370a0e 0x17443d689330eea)) (q (w 0x14742b08897000e 0x5fc0b2401f800e 0x233c20f8495081e 0x21c1f48025020e) (w 0xff4003801f01c2 0x6e00d80030016 0x2bac3a0851d11bd 0x1e7456b808f0766))))) (q (q (q (q (w 0x174c4ad87b5088a 0x5445a83fd013e 0x21ec0878527000e 0x2c001801b118a) (w 0x7e0aa88788037 0x1c01880990051 0x21c001801b013e 0xa604f800b000e)) (q (w 0x19dc3ba851b0141 0x1ed401386ff0db6 0x2d42e987b90f5a 0xa4462888b01d2) (w 0x6c0058007013e 0x1ee433b88028017 0xc00d80070ba6 0x59c00840038016))) (q (q (w 0x219c4c68496800f 0xf742ad84a5093e 0x107c010400b8836 0x6e329802c8023) (w 0x86229844b10bd 0x9e00180ad1aad 0x6ac063818916e5 0x1eb2014c003054a)) (q (w 0xd62eb82a501aa 0xfc201fc0950149 0x172c3c040458006 0x13614080a48093) (w 0x78a029c6af09e1 0x225427840678006 0x292c0b68a4280d3 0x12ac00d406b8006)))) (q (q (q (w 0x684029401b804a 0xc09d816f033e 0x125c252814480a7 0x1d842d585510152) (w 0xa5c3268ed718be 0x1d600186f91466 0x12ac15f807b8cb2 0x9445f8031117a)) (q (w 0x206001813b004e 0x382466681cb0099 0x4540b38b3f00da 0x25c423d8091020a) (w 0xc02b813b1466 0x326c3f5847f009b 0x3fc0408445158e 0xc445e82a51172))) (q (q (w 0x1b60138025117e 0x52c023856103dd 0x1a9433186c1124a 0x304462a8c53106a) (w 0x9447598f0b1676 0x64c227844d16e6 0x1b040f740478006 0x1dc61783691402)) (q (w 0x326c25d848300e2 0xb244a58193008e 0xa9411c8a3916ce 0x1a4c36d86ff01fe) (w 0x24cc3d7896d0f72 0x174c3db875b0f5a 0x111403a82f0808f 0x1de2558659004e)))))) (q (q (q (q (q (w 0xa0405281f3000d 0x39c0b58105085a 0x1c43fe89570132 0x12ec6ff83b3076a) (w 0x347c37c8077096e 0x4ec02388f711fe 0x1a4c07f82bf004a 0x1d6c3d7896d0f72)) (q (w 0x9c03685d30f6e 0x6a036c0010006 0x87a00dc0030476 0x82c06280a5012a) (w 0xc11d813b044e 0x6c12286af0352 0xc013813b0476 0x4e00180128037))) (q (q (w 0x1b4013801b10e5 0x225c08088788037 0x248c22e85410876 0x2214139888310fe) (w 0x9c01284ab10f6 0x8ec01640718006 0x12ac016c6530006 0x94036801b00e2)) (q (w 0x4ec01d4071804e 0x80c22d403b8006 0x338c05280950076 0x89c2db820d0416) (w 0x11146ef807b0476 0x4ec01380250956 0x1294026403b8006 0x37fc03d87e51b3e)))) (q (q (q (w 0x9c01284ab10fe 0xfe203bc0030276 0x8bc3578099097a 0xec03b82450476) (w 0x1ebc4b680030276 0x1c42e987b70eb6 0xfa00dc06d0036 0x13c105816f00a6)) (q (w 0x4ec2318157044e 0x8a01dc0030476 0x41c37c8a330026 0x29dc039404f8006) (w 0x14e001896d123e 0x2402036c01b11f5 0x1964222844f00ea 0x9c45d84ab0c3e))) (q (q (w 0x38e4417804c80e3 0x1ce001813b00ea 0x16ec2dc82410289 0x1de00186f90b5a) (w 0x28e403dcd1f034d 0x120c02986f70eaa 0x28745af826304ce 0x1fe403989010bd2)) (q (w 0x4ec4778071158e 0x2d84255861f0cb2 0x3fc01388bb054a 0x2efa038c0031102) (w 0x57c09b84970afe 0x1ce00185f51466 0x186c671855105ce 0x113c48085f5052e))))) (q (q (q (q (w 0x240c01388bb088a 0x206001803b00e2 0x1dc51d81a900e5 0x4ec4808297094e) (w 0x203c40640738006 0xbec29b85eb13d6 0x1de27984f114c6 0x16cc2dc8243082d)) (q (w 0x129c37c80e500ee 0xc07f813b0b92 0x12ac03986010cb6 0x220447780271176) (w 0x20401d80711206 0x287c034822c80ef 0x39c0be85bd0b72 0x172425386f9028a))) (q (q (w 0x180400180e30276 0x240c03b809900e6 0x4036803b00e2 0x8fc111401b8036) (w 0xbec66040698006 0x6e034801a80db 0x8b2038c0030451 0xc11740738006)) (q (w 0x20600180ac80ef 0x82a041c003014d 0xc12240858006 0x2260018296810f) (w 0x19d2048c0030c99 0xc07540978006 0x27e00186ae8137 0x2ba050c0030df1)))) (q (q (q (w 0xc5b940a78006 0x2be0018462815b 0x15f2058c0030ed5 0xc09b40b58006) (w 0x2ee0018bb0816f 0x32a05fc0030fe9 0xc40e40c18006 0x28e00180a28193)) (q (w 0x2a2065c00309fd 0xc48440a98006 0x33e001813a819b 0x79a068c0030475) (w 0xc09c40d38006 0x35e001813281ab 0x110206fc0030335 0xc00440e18006))) (q (q (w 0x2600d88c88007 0x3bcc133826f0499 0x232a072c3771626 0x10bc31540eb80d2) (w 0x8403540f18bde 0x25b448f89330a52 0x174c3d787ad1a0e 0x6c00080270062)) (q (w 0x98c0294021854a 0x23f2029c5e91246 0x2406780210292 0x3ce03488fa80d7) (w 0x1084022406b80d6 0x1ac1fe40458b8a 0x23fc75b88fa80d7 0x26004806b00fe))))))))) (q (q (q (q (q (q (q (w 0x1d471c81430099 0x20cc3f680cf0036 0x174c32c87b90dfe 0x2415f861f0b9a) (w 0x13600d80eb0036 0x134035c03b10e9 0x6c466801b0012 0x6c010806a809b)) (q (w 0x3ac0678009009a 0xa9444b404d8036 0x98c04f84f080d7 0x1d6303860b0a6e) (w 0x107c09f851d0069 0xec0a48882806b 0x6c004804d006a 0x21cc6f48052813f))) (q (q (w 0x180430f80270caa 0x23c00680e6804f 0x1114405810f038a 0x9c06880f700ea) (w 0x247c499898308fe 0x14742e887af0f5a 0x107c02280090ac2 0x27c01085e9009a)) (q (w 0xec43c400d819e 0x2404f8021001a 0x524480400d819e 0x44c41987f88043) (w 0x19543ed84cd0dfe 0x187c15f82a51252 0x2202013c5e90c02 0x239401080270076)))) (q (q (q (w 0x1340228009001a 0x198461782fe8013 0x1e8424287490ea2 0x167c2f785010732) (w 0x25b431489d70b3a 0x1eb449987750f5e 0x37ea006c5610bae 0x2bc0608a6f0672)) (q (w 0x1eb449987af123e 0x2e2010c5410bd2 0xd54133828b0d2e 0x21403940279386) (w 0xee058814f014a 0x13430f80110011 0x4636389008013 0x136439805d1175))) (q (q (w 0x14e43c805d11c9 0x232a01cc0391175 0x52406e407581d2 0x33405480e2811f) (w 0x240478601013f 0x34240b0809e8163 0x1d405880091206 0x36a04fc0090036)) (q (w 0x1e4467409b8136 0x114004809f0036 0x2a40394009813e 0x106c4ce845a8037) (w 0x35b4041803704b6 0x19436f4037817a 0x33c435d86870cd6 0x11607f83db0e3a))))) (q (q (q (q (w 0x13442698d471165 0x30442af804511da 0x2b42f88f0b1d66 0xb244a589fb0326) (w 0x1a4c34489330eb6 0x1eb43db86ff0db6 0xc42e98c1f0f72 0x22c445a88bb054a)) (q (w 0x2407f80010016 0x1960058872808b 0x2c4574045808a 0x31a022c04500f3) (w 0xb1c6d6802900d6 0x1eb437f893301fe 0x209c2e882a50f72 0x11400588b51176))) (q (q (w 0xa603280790012 0x7cc07685f90149 0x1c022c00903f2 0x28cc04481050142) (w 0x1e6226851480cb 0x11a041c48303fd 0xa446480478002 0xc2c452809a813f)) (q (w 0x16469b8e2b024e 0x16622d80cb01aa 0x2840828a33000d 0x341c6c780408137) (w 0x76c04d88cd1292 0x1ebc48f8a39058e 0x1fb41528e211182 0x174c3dc86ff1066)))) (q (q (q (w 0x28402c40b18012 0xbc02b80b101f2 0x1ee437f88330fda 0x3400088c30ba6) (w 0x27c0238e21054a 0x174c3d689330472 0x11e00480010052 0x1fe402cc0450135)) (q (w 0x27e04482a512ce 0x2840a280d50035 0x16ac2db809f08fe 0x24040448c5f0122) (w 0x240200dc445089e 0x29345af826300b2 0x1d6c03d82cc80b3 0x1f343e582670dfe))) (q (q (w 0x1ee1528949143a 0x120c03d80651201 0x6c56387f900b2 0x23bc00088fb0cb2) (w 0x232c07f8b6111b2 0x11c00482a50c3e 0x1964022401b8052 0x2243f28b7b000e)) (q (w 0x11e50b8924800f 0x3f404188350e32 0x11342238a33000e 0x2841f4861f051e) (w 0x1ee4349887b10ea 0x22042e987b70eb6 0x2524022888280b3 0x7cc43f8659012e)))))) (q (q (q (q (q (w 0x3f41d987e5103e 0x21dc30f84b7096a 0x60a022c00910ea 0x1ebc4b68cb90a8a) (w 0x31a40c140658ba6 0x1944418a33000e 0x25b443b8cb90c3e 0x1d6c0738059008a)) (q (w 0x174c3d7891f0f6e 0x220443d88750142 0x28cc003407b8012 0x1ec07e80651106) (w 0x187c0738059008a 0x21ec43a80a110ee 0x1edc3ad87af123e 0x6c00488810ba6))) (q (q (w 0xb72003c0290002 0x2540578107018a 0x344045401b814a 0x116c06a80768053) (w 0x16605a80e0808b 0x11fc10a8bfb0252 0x37fc6b780830782 0x22c401187eb01fa)) (q (w 0x24440438887116a 0x174c3db875b0f5e 0x28cc0508013020e 0x2441388b9117a) (w 0x11606580448047 0x1c00580d10045 0x187c300802c8017 0xb2005c0070016)))) (q (q (q (w 0x187c00588af006e 0x187c016400b800e 0xac657843c8047 0x37643678f0b01fa) (w 0x333a016c5610186 0x15845b38d1f0106 0x1fbc46880fd0782 0x134c01640658012)) (q (w 0x1dd43d789110002 0x1ed43ce87ad1266 0x11c1aa402d8ba6 0x2d9c68f808318aa) (w 0xb43f880fd1ade 0x1ee43498001057e 0xb62e987b70eb6 0xb45d083c10fe5))) (q (q (w 0x1d6c000804f00ca 0x174c3da879d0f6e 0x2471380630c02 0xa401f800e805b) (w 0x4c073804502a2 0x3e04380d10142 0x2c0038023005a 0x8e01180068027)) (q (w 0xac16e8caf186d 0x1b3c0068f0b053a 0x3c46184d30ac2 0x2444462888b1182) (w 0x1eb449987750f5e 0x21c2e987b50f3a 0x3440838e211192 0x1c00580230012))))) (q (q (q (q (w 0x1584668400b8026 0x12e447287590a32 0x186c29b812d001e 0x21c47d88d9088a) (w 0x6a006c0090bce 0x34c03b808501ae 0x22ec0068c870132 0x167c0688087006e)) (q (w 0x3f402787f8801b 0x12c06b80588027 0x3400dc47f020e 0x2fc02280050026) (w 0x2c46580d1010e 0x2392006c0070046 0x4c096800f12be 0x3400d88cb11f6))) (q (q (w 0x21c0058045000a 0x8c00380d1017e 0x1e00a800580d2 0x2cc2d38be91ad1) (w 0x252c0de89ab1432 0x1ee436d80050956 0xe7415287af12da 0x1eb449987df1342)) (q (w 0x235a005c5e90ba6 0x2cc1ae400d8012 0x3946b480f1013a 0x12ac0058545004e) (w 0x25b4589839d000a 0x14a43d689330eea 0x1bfc2c480011de6 0x1ee42f487af123e)))) (q (q (q (w 0x2e152800d0ba2 0x1400580150061 0x23f40a480048017 0x389a005c3fd0016) (w 0x24002800b02aa 0x55401a400b81e6 0x36002800b0956 0x1425581490021)) (q (w 0x554485400d801a 0x162409282671bf6 0x159c37f891f1266 0x1ebc3d685290ad2) (w 0xc42e98d070f72 0x4002861f002a 0x1ac15285e90c02 0x4600680090016))) (q (q (w 0x195400281130999 0x1fe430f82bf0c02 0x102009c00b1066 0x265c176894911c2) (w 0x1bd437b8933123e 0x4c00585390bd2 0x23bc15280151176 0x4006801111b2)) (q (w 0xe32006c009000a 0x1a400640118402 0x2405588da801b 0x18a41cc81168027) (w 0x158400284ab00fa 0x17443d689330016 0x3c2c35a8747046e 0x244436784d31bb2))))))) (q (q (q (q (q (q (w 0x2343da879d0f5e 0x1cac30f84ab1266 0x17443d687751662 0x1400680130a32) (w 0x7a009c00b0ac2 0x239a00ac005001a 0x4c00a8ecd02aa 0x140068051000a)) (q (w 0x2c2b084d48027 0x1400880128037 0x21dc43d88288023 0x24005851d0ac2) (w 0x1c01088b08027 0x97478582ab021e 0x24cc44b800511a6 0x158428e85d10f5a))) (q (q (w 0x400980d10016 0x7e004800d0022 0xb7c05a82310085 0x341413181db0252) (w 0x134c5d7801b166e 0x4c068801f0a72 0x244448f87750f3a 0x17443d787ad0f6a)) (q (w 0x1444b851d053a 0x400585e9001a 0x12009c0150022 0x284022401582aa) (w 0x202c00dc0d1015e 0x21da009c013000a 0x7e00488d900ba 0x8600680691101)))) (q (q (q (w 0x8e1a68f0b0055 0x300c23f899d0035 0x6e002841f0016 0x2ebc1f58d790175) (w 0x247c3ce8745069a 0x6c3e987d71222 0xc34269856111de 0x17a4005801f0a32)) (q (w 0x1402e8007009a 0x1e746578022800f 0x1f243ba89330eda 0x25244f487c10f8e) (w 0x158402e88ef000e 0x3400f851909a6 0x14a003c00b000a 0x4c0108007002a))) (q (q (w 0x160088005001a 0x14004816311b1 0x1401b80dc800f 0x3600280ee8017) (w 0x1b742238cb90cc1 0x111402d809a8023 0x146b784b70ffa 0x8c42c78c1e8027)) (q (w 0x10cc62b87a50eae 0x19640098489086a 0x34656831d0712 0x2fbc008870d0e92) (w 0x1d407f807917ca 0x1bfc2698001057e 0x1dd43d7896d0f72 0x17443db875b0f5a))))) (q (q (q (q (w 0x1447b80070a36 0x944828039011e 0x2402005c0050016 0x140058903014e) (w 0x5ac0f980b6801b 0x1fe41d9809b0023 0x23ec6b784b90027 0x1405080e71206)) (q (w 0x37fc00984ba802b 0x347c00a8957088e 0x39c48188fb11de 0x3a62009c0050142) (w 0x30146bb86630b1a 0x24943868d7d195a 0xd5436e87191d1a 0x14640d680ff0dc2))) (q (q (w 0x23b4056401b89a6 0x1d5448887531afa 0x1fe40ed809a803f 0x8647d8487059e) (w 0x1a4c00f83d90035 0x4c3af87551222 0x8401c88ef0002 0x13e40b0807501fe)) (q (w 0x3447d85191bb2 0x134c00589031202 0x73200dc005000e 0x31142808ed70732) (w 0x6c1c88563076a 0x3fc28c84d3057e 0x23ec27c816100ea 0x24040448903000e)))) (q (q (q (w 0x1fe200dc0050016 0x14c40ed81e90136 0x1d6c3cb80150026 0x400d877d0eea) (w 0x1d407f80390a32 0x3447d84f902c2 0x2c4818901000e 0x2fbc0094015800a)) (q (w 0x1bd437e87750eb6 0x146403a80ff002a 0x427c88fb02c2 0x2404481800709a6) (w 0x1400680390016 0x36002807e8017 0x13b45c0801d05d5 0x3429c8807032a))) (q (q (w 0x1ebc48f810d07d2 0x3fc5f787b90d26 0x1d6c26987ad0eea 0x1428d85d10f6e) (w 0x1bfc2278358801b 0x1ebc48f896d0f72 0x146c2e887ad0eea 0x3401c401381fe)) (q (w 0x1c00580010026 0x1d1403f400d800a 0x11b4040840705f6 0x1ebc4888005084a) (w 0x2c02009c51b0ba2 0x107c0848655002e 0x180415f8013004a 0x3407480070016)))))) (q (q (q (q (q (w 0x46c481400d800a 0x1d9a00ac0050027 0xa8c736401784ce 0x25b465c86688037) (w 0x5c00d86b5089e 0x75a00ec89d01fe 0x1ad400e868d17ce 0x3fc44e80170036)) (q (w 0x6e00688fa802f 0x240c05080111781 0x1fe44168167000a 0x14e432d8a89038e) (w 0x12ac227801b0a32 0xe44818601057e 0x1c005800d002a 0x1d2003c00509f2))) (q (q (w 0x34481800705ca 0x2fbc4ab4007800a 0x6403785868017 0x39c0a889690652) (w 0x1c47480a108b6 0x12424b400d800a 0x144c01d805f0616 0x1cc2dd85bd1a8e)) (q (w 0xc940448a330152 0x3406a85cb00aa 0x23a2006c00711d2 0x4600280071772) (w 0x11fc050803d18d9 0xc9403a80ff1502 0x1c474800502aa 0x4401c87b70eb6)))) (q (q (q (w 0x1b44ab4015800a 0x2eac1d983950682 0xc9403a80ff1502 0x23a447b805502aa) (w 0x151400a8005000e 0x140088038802b 0x36002800c8023 0x25b400680151209)) (q (w 0x174c3db875b0f5e 0x24002801111ba 0x5ac05b400d8002 0x4602b81670126) (w 0x1ca006c2170019 0x56065807102b6 0x4e002800d0025 0xca428885bb0029))) (q (q (w 0x131200ac3251a8e 0x25c430d80b71466 0x22400a85790af6 0x239448189010bea) (w 0x56002800d000e 0x4401780cb0005 0x37fc4be80168007 0x5422780030ff2)) (q (w 0x239446c88ef0002 0x23ec00388391206 0x240028013001a 0x468480748003) (w 0x3400388e51206 0x23fa000c069000a 0xcc0334003800a 0xe40028001110a))))) (q (q (q (w 0x2c6b74007800a 0x3643fe84d301fa 0x1134223800f009e 0x1edc3ad87ad0eea) (w 0x241446e851f0ba6 0x221445588f70006 0x2e00480050002 0x2c6ff804f0ff9)) (q (w 0x174c3db875b120a 0x140018001110a 0x14e403080c88017 0x1c001800b0a3e) (w 0x34446e85d30f5e 0x144818001110a 0xf4c1e440038012 0xbec094833f016a))) (q (q (w 0xc9c06c82d51a0a 0x34407380450262 0x241446e88ff0a72 0x2214057841f1d9a) (w 0x1e00280090002 0x4a43d9898111d1 0x1c1f280a300ee 0x23fc29c80d1015e)) (q (w 0x2214766890511ba 0x24002841f0002 0x233c2e987af1222 0xe00289030006) (w 0x37c0014005842e 0x1a400280011102 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have good : Claims4 f s2720617 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3982 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1232 u120 120),(R Z2166 u122 122),Z3158⟩,⟨⟨Z392,Z4076,Z392,Z392⟩,(R u78 Z1532 78),Z2385,Z3357⟩,⟨⟨Z797,Z4165,Z797,Z797⟩,Z1732,(R Z2615 u59 59),Z3620⟩,⟨(R u85 Z1062 85),(R u101 Z1935 101),(R Z2853 u120 120),Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4004,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1320,(R u107 Z2255 107),Z3225⟩,⟨⟨Z479,(R Z4096 u120 120),Z479,Z479⟩,Z1557,(R u79 Z2424 79),Z3496⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R (R Z2670 u20 20) u36 36),Z3674⟩,⟨(R u85 Z1106 85),(R u37 Z1974 37),(R u57 Z2925 57),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4023 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1438,(R u101 Z2320 101),Z3293⟩,⟨⟨(R u78 Z651 78),Z4133,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1608,Z2475,Z3550⟩,⟨Z929,(R (R u100 Z1867 100) u116 116),Z2768,Z3742⟩,⟨(R u21 Z1144 21),Z2031,(R u121 Z3026 121),Z3873⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4043,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1496,(R u78 Z2359 78),Z3319⟩,⟨⟨(R u78 Z721 78),Z4149,(R u78 Z721 78),(R u78 Z721 78)⟩,Z1655,Z2554,Z3596⟩,⟨Z1026,(R u101 Z1895 101),Z2811,Z3765⟩,⟨Z1192,(R u121 Z2100 121),(R Z3101 u122 122),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u107 Z2197 107),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,(R u78 Z1538 78),(R (R Z2408 u15 15) u43 43),Z3399⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1750 100),Z2632,Z3641⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),Z2860,Z3814⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4009 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1337 u122 122),(R u100 Z2263 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u78 Z502 78),Z4100,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u27 Z1566 27),(R u79 Z2428 79),Z3505⟩,⟨Z883,(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z3694⟩,⟨(R u85 Z1110 85),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3840⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z4028 u20 20),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R (R Z1445 u76 76) u91 91),Z2332,Z3300⟩,⟨⟨(R u78 Z698 78),(R Z4137 u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,(R (R Z1629 u28 28) u64 64),Z2484,Z3566⟩,⟨(R u27 Z954 27),(R u37 Z1873 37),Z2775,Z3752⟩,⟨(R u85 Z1158 85),(R u100 Z2042 100),(R u121 (R u107 Z3037 107) 121),Z3877⟩⟩,⟨⟨⟨Z333,Z4047,Z333,Z333⟩,Z1507,Z2366,Z3325⟩,⟨⟨(R u79 Z765 79),Z4153,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1659,(R Z2565 u58 58),Z3602⟩,⟨(R Z1038 u116 116),(R u101 (R Z1904 u69 69) 101),Z2815,Z3775⟩,⟨Z1202,Z2117,(R u57 Z3106 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1282 u91 91),(R u107 (R Z2219 u75 75) 107),Z3198⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u78 Z1542 78),(R u107 Z2413 107),Z3437⟩,⟨(R u78 Z817 78),(R u100 Z1754 100),(R Z2643 u116 116),Z3649⟩,⟨(R u21 Z1077 21),Z1958,Z2878,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z1352 27),(R u37 Z2281 37),Z3246⟩,⟨⟨(R Z509 u76 76),Z4116,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1583,Z2444,Z3521⟩,⟨(R Z906 u20 20),(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101),Z3704⟩,⟨Z1129,Z2009,(R u121 Z2938 121),Z3860⟩⟩,⟨⟨⟨Z179,(R Z4032 u20 20),Z179,Z179⟩,(R u21 Z1456 21),Z2343,Z3309⟩,⟨⟨(R u78 Z704 78),Z4141,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1634,Z2488,Z3572⟩,⟨Z972,(R u37 Z1880 37),Z2796,Z3757⟩,⟨(R u85 Z1168 85),(R u100 Z2050 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3881⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4066,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1518,(R u78 Z2370 78),Z3333⟩,⟨⟨(R u79 (R Z773 u75 75) 79),Z4157,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2589 u116 116) u122 122),Z3610⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),Z2826,Z3782⟩,⟨Z1213,(R (R Z2138 u44 44) u58 58),(R u57 Z3118 57),Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,Z4000,Z35,Z35⟩,(R (R Z1311 u28 28) u58 58),(R u107 Z2250 107),(R Z3207 u122 122)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,(R u78 Z1546 78),(R u79 Z2417 79),Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),Z1763,Z2648,Z3665⟩,⟨(R u21 Z1083 21),(R u37 Z1969 37),(R Z2884 u64 64),Z3827⟩⟩,⟨⟨⟨Z87,(R Z4017 u20 20),Z87,Z87⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2307 101),Z3261⟩,⟨⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R Z4120 u120 120),(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15)⟩,(R u79 Z1595 79),(R (R Z2460 u44 44) u64 64),Z3540⟩,⟨Z923,(R u100 Z1853 100),Z2764,Z3710⟩,⟨(R u21 Z1140 21),Z2021,(R u121 Z2942 121),Z3864⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4037,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1484 85),(R Z2354 u14 14),(R Z3315 u120 120)⟩,⟨⟨(R u78 Z717 78),Z4145,(R u78 Z717 78),(R u78 Z717 78)⟩,Z1647,Z2537,Z3578⟩,⟨Z1016,(R u101 Z1890 101),(R Z2801 u120 120),Z3761⟩,⟨Z1180,(R u57 Z2070 57),Z3085,Z3885⟩⟩,⟨⟨⟨Z375,Z4072,Z375,Z375⟩,(R Z1526 u14 14),(R u78 Z2374 78),Z3341⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R u101 (R u65 Z1704 65) 101),Z2594,Z3616⟩,⟨(R u21 Z1057 21),Z1931,Z2849,Z3787⟩,⟨Z1220,(R (R Z2143 u44 44) u58 58),(R u121 Z3138 121),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3983,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1235,(R Z2167 u122 122),Z3168⟩,⟨⟨Z400,Z4077,Z400,Z400⟩,Z1533,Z2390,Z3359⟩,⟨⟨(R (R Z801 u14 14) u15 15),Z4166,(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,(R Z1734 u36 36),(R Z2616 u59 59),Z3632⟩,⟨(R u85 Z1064 85),(R u101 Z1936 101),(R Z2854 u120 120),Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1322,(R u107 (R u100 Z2257 100) 107),Z3226⟩,⟨⟨(R u78 Z491 78),Z4097,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u27 Z1558 27),(R u107 Z2425 107),Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R (R Z2671 u20 20) u36 36),Z3689⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R u57 Z2926 57),Z3832⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4025 u20 20),(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R Z1441 u76 76) u91 91),Z2325,Z3294⟩,⟨⟨(R u78 Z654 78),Z4134,(R u78 Z654 78),(R u78 Z654 78)⟩,Z1609,Z2480,Z3551⟩,⟨Z930,(R (R u100 Z1868 100) u116 116),Z2769,Z3745⟩,⟨Z1154,(R Z2033 u36 36),(R u121 Z3027 121),Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1500,Z2361,Z3321⟩,⟨⟨(R u78 Z722 78),(R Z4150 u120 120),(R u78 Z722 78),(R u78 Z722 78)⟩,Z1656,Z2560,Z3598⟩,⟨Z1029,(R u101 Z1896 101),Z2812,Z3767⟩,⟨Z1196,(R u121 (R u107 Z2102 107) 121),(R (R Z3102 u116 116) u122 122),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1268 121),(R u107 Z2207 107),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,Z1539,(R u107 Z2409 107),Z3432⟩,⟨(R u79 Z811 79),(R u100 Z1751 100),Z2639,Z3642⟩,⟨(R u85 Z1073 85),(R u101 Z1940 101),Z2862,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1338 u122 122),(R u100 Z2266 100),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u78 Z503 78),Z4101,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u27 Z1571 27),Z2435,Z3506⟩,⟨Z901,(R u107 Z1808 107),(R u37 (R u21 Z2719 21) 37),Z3697⟩,⟨(R u85 Z1111 85),(R u101 Z1997 101),(R u121 Z2935 121),Z3854⟩⟩,⟨⟨⟨Z173,(R Z4029 u20 20),Z173,Z173⟩,Z1447,Z2335,Z3302⟩,⟨⟨(R u78 Z699 78),Z4138,(R u78 Z699 78),(R u78 Z699 78)⟩,(R Z1630 u64 64),Z2485,Z3568⟩,⟨(R (R Z959 u3 3) u20 20),(R u37 Z1875 37),Z2776,Z3753⟩,⟨(R u85 Z1159 85),(R u100 Z2044 100),(R u121 (R u107 Z3039 107) 121),Z3878⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1511,Z2367,Z3327⟩,⟨⟨(R u79 Z770 79),(R Z4154 u120 120),(R u79 Z770 79),(R u79 Z770 79)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3603⟩,⟨(R Z1039 u116 116),Z1905,Z2816,Z3776⟩,⟨(R Z1203 u20 20),Z2122,(R u57 Z3111 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,(R u107 (R Z2220 u75 75) 107),Z3200⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u78 Z1543 78),(R u107 Z2414 107),Z3439⟩,⟨(R u78 Z818 78),Z1755,(R Z2644 u116 116),Z3651⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R Z2880 u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 (R u11 Z1353 11) 27),(R u37 Z2287 37),Z3258⟩,⟨⟨(R u12 (R u11 Z566 11) 12),Z4117,(R u12 (R u11 Z566 11) 12),(R u12 (R u11 Z566 11) 12)⟩,(R u79 Z1587 79),Z2450,Z3522⟩,⟨Z920,(R u100 Z1846 100),(R u101 (R u85 Z2745 85) 101),Z3706⟩,⟨(R u21 Z1130 21),Z2011,(R u121 Z2939 121),Z3861⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4033 u20 20),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1462 21),Z2346,(R Z3311 u120 120)⟩,⟨⟨(R u78 Z706 78),Z4142,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1637,(R u57 Z2490 57),Z3574⟩,⟨Z981,(R u37 Z1882 37),Z2797,Z3758⟩,⟨(R u85 Z1169 85),Z2052,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3882⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4068,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1521 u14 14),(R u78 Z2371 78),Z3335⟩,⟨⟨(R u79 Z774 79),Z4158,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2591 u116 116) u122 122),Z3613⟩,⟨(R u21 Z1048 21),(R u37 Z1910 37),Z2829,Z3783⟩,⟨Z1214,(R (R Z2140 u44 44) u58 58),Z3129,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1312 u28 28) u58 58),(R u107 (R u100 Z2251 100) 107),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z473 12),Z4093,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1548,(R u79 Z2418 79),Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2649,Z3666⟩,⟨(R u21 Z1085 21),(R u37 Z1970 37),(R Z2885 u64 64),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4019 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1431,(R u101 Z2310 101),Z3262⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4121,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u79 Z1599 79),(R (R Z2461 u44 44) u64 64),Z3545⟩,⟨Z924,(R u100 Z1859 100),Z2765,Z3712⟩,⟨(R u21 Z1141 21),Z2025,(R u121 Z2943 121),Z3866⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4039,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1487 85),(R Z2355 u14 14),(R Z3316 u120 120)⟩,⟨⟨(R u78 Z718 78),Z4146,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1650,Z2541,Z3579⟩,⟨Z1017,(R u101 Z1891 101),(R Z2802 u120 120),Z3762⟩,⟨Z1182,(R (R Z2086 u9 9) u43 43),Z3097,Z3886⟩⟩,⟨⟨⟨Z376,Z4073,Z376,Z376⟩,Z1527,(R u78 Z2375 78),Z3351⟩,⟨⟨(R u12 Z794 12),(R Z4162 u120 120),(R u12 Z794 12),(R u12 Z794 12)⟩,Z1712,Z2601,Z3617⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2850,Z3789⟩,⟨Z1222,Z2152,(R u121 Z3143 121),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2168 u122 122),Z3178⟩,⟨⟨Z401,Z4078,Z401,Z401⟩,(R u78 Z1536 78),(R (R Z2404 u15 15) u43 43),Z3388⟩,⟨⟨(R u79 (R u78 Z805 78) 79),Z4167,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,(R Z1735 u36 36),(R Z2618 u59 59),Z3635⟩,⟨(R u85 Z1065 85),(R u101 Z1937 101),(R Z2855 u120 120),Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1328,(R u100 Z2260 100),Z3231⟩,⟨⟨(R u78 Z492 78),Z4098,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u27 Z1560 27),(R u107 (R u79 Z2426 79) 107),Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),(R u107 (R u100 Z1799 100) 107),Z2700,Z3690⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R u57 Z2927 57),Z3833⟩⟩,⟨⟨⟨Z141,(R Z4026 u20 20),Z141,Z141⟩,(R (R Z1443 u76 76) u91 91),Z2329,Z3296⟩,⟨⟨(R u79 Z656 79),Z4135,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1620,Z2482,Z3563⟩,⟨Z934,(R (R u100 Z1869 100) u116 116),Z2770,Z3746⟩,⟨(R u85 Z1156 85),(R Z2034 u36 36),(R u121 (R u107 Z3028 107) 121),Z3875⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z4045,(R (R (R Z326 u3 3) u5 5) u15 15),(R (R (R Z326 u3 3) u5 5) u15 15)⟩,Z1501,(R u78 Z2362 78),Z3322⟩,⟨⟨(R u78 Z723 78),Z4151,(R u78 Z723 78),(R u78 Z723 78)⟩,Z1657,(R Z2562 u58 58),Z3599⟩,⟨Z1036,(R u101 Z1898 101),Z2813,Z3769⟩,⟨Z1197,(R u121 (R u107 Z2106 107) 121),(R (R Z3104 u116 116) u122 122),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1271 121),(R u107 Z2217 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,(R u78 Z1540 78),Z2411,Z3433⟩,⟨(R u79 Z812 79),(R u100 Z1752 100),(R Z2641 u116 116),Z3644⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),Z2863,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1339 u122 122),Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u78 Z504 78),Z4102,(R u78 Z504 78),(R u78 Z504 78)⟩,(R Z1577 u15 15),Z2437,Z3517⟩,⟨Z903,(R u107 Z1809 107),(R u37 (R u21 Z2720 21) 37),Z3701⟩,⟨(R u85 Z1112 85),(R u101 Z1998 101),(R u121 Z2936 121),Z3858⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4030 u20 20) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1449 21),Z2340,Z3303⟩,⟨⟨(R u78 Z701 78),Z4139,(R u78 Z701 78),(R u78 Z701 78)⟩,(R (R Z1631 u28 28) u64 64),Z2486,Z3569⟩,⟨Z968,(R u37 Z1878 37),Z2777,Z3755⟩,⟨(R u85 Z1166 85),Z2046,Z3052,Z3879⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4049,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1513,(R u78 Z2368 78),Z3328⟩,⟨⟨(R u79 (R Z771 u75 75) 79),(R Z4155 u120 120),(R u79 (R Z771 u75 75) 79),(R u79 (R Z771 u75 75) 79)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3604⟩,⟨(R Z1040 u116 116),(R u37 Z1906 37),Z2823,Z3778⟩,⟨(R Z1204 u20 20),Z2126,(R u57 Z3112 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1305,(R u107 (R Z2221 u75 75) 107),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1544,(R u107 (R u79 Z2415 79) 107),Z3445⟩,⟨(R u78 Z819 78),Z1757,(R Z2645 u116 116),Z3661⟩,⟨(R u21 Z1080 21),(R u37 Z1960 37),(R Z2881 u64 64),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 (R u11 Z1355 11) 27),(R u37 Z2290 37),Z3259⟩,⟨⟨(R u12 (R u11 Z570 11) 12),Z4118,(R u12 (R u11 Z570 11) 12),(R u12 (R u11 Z570 11) 12)⟩,Z1588,(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨Z921,(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101),Z3707⟩,⟨(R u21 Z1131 21),Z2019,(R u121 Z2940 121),Z3862⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4035,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1470,(R Z2352 u14 14),(R Z3312 u120 120)⟩,⟨⟨(R u78 Z714 78),Z4143,(R u78 Z714 78),(R u78 Z714 78)⟩,Z1641,Z2511,Z3575⟩,⟨(R Z983 u91 91),(R u37 (R Z1888 u5 5) 37),Z2798,Z3759⟩,⟨(R u85 Z1170 85),(R u100 Z2055 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3883⟩⟩,⟨⟨⟨Z353,Z4070,Z353,Z353⟩,(R Z1524 u14 14),Z2372,Z3337⟩,⟨⟨(R u79 (R Z775 u75 75) 79),Z4159,(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3614⟩,⟨(R u21 Z1050 21),(R u37 Z1911 37),Z2830,Z3784⟩,⟨Z1216,(R (R Z2141 u44 44) u58 58),(R u121 Z3132 121),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1314 u28 28) u58 58),(R u107 Z2252 107),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z474 12),Z4094,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1553,(R u107 Z2420 107),Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1787 u3 3) u36 36) u43 43),Z2652,Z3668⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),(R u57 Z2923 57),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4020 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1433,(R u101 Z2311 101),Z3263⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4122,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R Z1601 u91 91),Z2469,Z3546⟩,⟨Z925,(R (R u100 Z1865 100) u116 116),Z2766,Z3713⟩,⟨(R u21 Z1142 21),Z2026,(R u121 Z2944 121),Z3868⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4041,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1488 85),Z2356,Z3317⟩,⟨⟨(R u78 Z719 78),Z4147,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1653,Z2548,Z3589⟩,⟨Z1020,(R u101 Z1892 101),(R Z2803 u120 120),Z3763⟩,⟨Z1190,(R u121 (R u107 Z2093 107) 121),(R (R Z3099 u116 116) u122 122),Z3898⟩⟩,⟨⟨⟨Z379,Z4074,Z379,Z379⟩,(R u78 Z1529 78),Z2376,Z3352⟩,⟨⟨(R u12 Z795 12),(R Z4163 u120 120),(R u12 Z795 12),(R u12 Z795 12)⟩,Z1729,Z2607,Z3618⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),Z2851,Z3791⟩,⟨Z1225,Z2161,(R u121 Z3144 121),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1242 57),(R Z2169 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,Z1537,(R (R Z2405 u15 15) u43 43),Z3390⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1749 100),(R Z2619 u59 59),Z3639⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),(R Z2856 u120 120),Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1336 u122 122),Z2261,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z495,Z4099,Z495,Z495⟩,Z1562,(R u107 (R u79 Z2427 79) 107),Z3503⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 (R u100 Z1800 100) 107),(R u37 (R u21 Z2710 21) 37),Z3691⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R u57 Z2928 57),Z3835⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4027 u20 20),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1444 u76 76) u91 91),Z2330,Z3297⟩,⟨⟨(R u79 Z657 79),Z4136,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1628 u28 28) u64 64),Z2483,Z3564⟩,⟨Z936,(R (R u100 Z1870 100) u116 116),Z2771,Z3747⟩,⟨(R u85 Z1157 85),(R Z2036 u36 36),(R u121 Z3036 121),Z3876⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4046 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1504,(R u78 Z2365 78),Z3323⟩,⟨⟨(R u79 Z764 79),Z4152,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1658,(R Z2563 u58 58),Z3601⟩,⟨(R Z1037 u116 116),(R u101 Z1901 101),Z2814,Z3774⟩,⟨Z1198,(R u121 Z2109 121),Z3105,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1280 121),(R u107 (R Z2218 u75 75) 107),Z3186⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1541,(R u79 Z2412 79),Z3434⟩,⟨(R u79 Z813 79),(R u100 Z1753 100),(R Z2642 u116 116),Z3645⟩,⟨Z1076,Z1957,Z2869,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1340 u122 122),(R u37 Z2278 37),Z3245⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,(R u79 Z1582 79),Z2439,Z3519⟩,⟨(R Z904 u20 20),(R u107 Z1811 107),(R u101 (R u85 Z2736 85) 101),Z3703⟩,⟨Z1128,(R u101 Z2000 101),(R u121 Z2937 121),Z3859⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4031 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1452 21),Z2341,Z3306⟩,⟨⟨(R u78 Z703 78),Z4140,(R u78 Z703 78),(R u78 Z703 78)⟩,(R (R Z1632 u28 28) u64 64),Z2487,Z3570⟩,⟨Z969,(R u37 Z1879 37),Z2778,Z3756⟩,⟨(R u85 Z1167 85),(R u100 Z2048 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3880⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4065,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1515,Z2369,Z3331⟩,⟨⟨(R u79 (R Z772 u75 75) 79),Z4156,(R u79 (R Z772 u75 75) 79),(R u79 (R Z772 u75 75) 79)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2588 u116 116) u122 122),Z3608⟩,⟨(R Z1041 u116 116),(R u37 Z1907 37),Z2824,Z3780⟩,⟨(R Z1205 u20 20),Z2135,(R u57 Z3117 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3999,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u107 (R Z2222 u75 75) 107),(R Z3206 u122 122)⟩,⟨⟨(R Z455 u75 75),Z4091,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u78 Z1545 78),Z2416,Z3449⟩,⟨Z830,Z1758,Z2646,Z3663⟩,⟨(R u21 Z1081 21),(R u37 Z1961 37),(R Z2883 u64 64),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 (R u11 Z1358 11) 27),(R u101 Z2304 101),Z3260⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4119,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R u79 Z1589 79),(R (R Z2458 u44 44) u64 64),Z3525⟩,⟨Z922,(R u100 Z1849 100),Z2753,Z3708⟩,⟨(R u21 Z1133 21),Z2020,(R u121 Z2941 121),Z3863⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4036,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1475 85),(R Z2353 u14 14),(R Z3314 u120 120)⟩,⟨⟨(R u78 Z715 78),(R Z4144 u120 120),(R u78 Z715 78),(R u78 Z715 78)⟩,Z1643,(R u121 Z2516 121),Z3577⟩,⟨(R Z988 u91 91),(R u101 Z1889 101),Z2799,Z3760⟩,⟨(R u85 Z1171 85),Z2064,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3884⟩⟩,⟨⟨⟨Z372,Z4071,Z372,Z372⟩,(R Z1525 u14 14),(R u78 Z2373 78),Z3339⟩,⟨⟨(R u79 (R Z776 u75 75) 79),Z4160,(R u79 (R Z776 u75 75) 79),(R u79 (R Z776 u75 75) 79)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2593 u116 116) u122 122),Z3615⟩,⟨(R u21 Z1052 21),(R u37 Z1913 37),Z2832,Z3786⟩,⟨Z1219,(R Z2142 u58 58),(R u121 Z3137 121),(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4003,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1317,(R u107 (R u100 Z2254 100) 107),Z3211⟩,⟨⟨(R u12 Z475 12),(R Z4095 u120 120),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u27 Z1554 27),(R u107 (R u79 Z2421 79) 107),Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),(R u107 (R u100 Z1796 100) 107),Z2658,Z3670⟩,⟨(R u85 Z1104 85),(R u37 Z1973 37),(R u57 Z2924 57),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4021 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1435,(R u101 Z2317 101),Z3291⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4123,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1606,Z2472,Z3547⟩,⟨Z926,(R u100 Z1866 100),Z2767,Z3715⟩,⟨(R u21 Z1143 21),Z2027,(R (R u121 Z2945 121) u122 122),Z3872⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4042,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1490 85),Z2358,Z3318⟩,⟨⟨(R u78 Z720 78),Z4148,(R u78 Z720 78),(R u78 Z720 78)⟩,Z1654,Z2551,Z3591⟩,⟨Z1023,(R u101 Z1894 101),Z2806,Z3764⟩,⟨Z1191,(R u121 Z2096 121),(R (R Z3100 u116 116) u122 122),Z3899⟩⟩,⟨⟨⟨Z382,(R Z4075 u120 120),Z382,Z382⟩,Z1530,Z2382,Z3353⟩,⟨⟨(R u12 Z796 12),(R Z4164 u120 120),(R u12 Z796 12),(R u12 Z796 12)⟩,Z1730,Z2610,Z3619⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),Z2852,Z3792⟩,⟨(R Z1230 u120 120),(R Z2164 u122 122),(R u121 Z3150 121),(R Z3981 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
