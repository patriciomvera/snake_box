import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (lf 57349) (lf 127007486173319) (lf 2023635) (lf 57349)) (node (lf 5838659603) (lf 14564352197) (lf 17249050849) (lf 5838659603)) (node (lf 26391030841352) (lf 123710025162959) (lf 3195245) (lf 26391030841352)) (node (lf 102266662445202) (lf 1117024664621449384) (lf 139654889193596) (lf 102266662445202))) (node (node (lf 4764803079) (lf 7315628109) (lf 2056315) (lf 4764803079)) (node (lf 6241394709) (lf 9076798002144061472918) (lf 3211535) (lf 6241394709)) (node (lf 15906250925) (lf 53332690051105) (lf 117657408552976) (lf 15906250925)) (node (lf 2039977) (lf 139104396091565) (lf 2039977) (lf 2039977))) (node (node (lf 1216014783430647814) (lf 14966989007) (lf 68726725247036) (lf 1216014783430647814)) (node (lf 15100813457) (lf 16846151899) (lf 3211569) (lf 15100813457)) (node (lf 11879702695) (lf 59380406698020) (lf 1753174) (lf 11879702695)) (node (lf 12685107381) (lf 132507192058063) (lf 12685107381) (lf 12685107381))) (node (node (lf 12013723795) (lf 12396716465226540220432) (lf 9445881521099197104318) (lf 12013723795)) (node (lf 2751782919) (lf 16980353229) (lf 3342667) (lf 2751782919)) (node (lf 11879702697) (lf 127008828350631) (lf 126458870415456) (lf 11879702697)) (node (lf 17114325167) (lf 62129789599792) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 1204359) (lf 745549) (lf 2056371) (lf 1204359)) (node (lf 5838659603) (lf 118761350267028) (lf 3162371) (lf 5838659603)) (node (lf 483373) (lf 15101321423) (lf 3162479) (lf 483373)) (node (lf 29140413874196) (lf 62129722662957) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 13355786375) (lf 14832738501) (lf 8523833435) (lf 13355786375)) (node (lf 855771900466610318) (lf 136904298930391) (lf 3309861) (lf 855771900466610318)) (node (lf 15906349229) (lf 53332488618016) (lf 98967321215016) (lf 15906349229)) (node (lf 8254890043) (lf 139104127393965) (lf 8254890043) (lf 8254890043))) (node (node (lf 113811198713999) (lf 16040714439) (lf 1139548160517701820) (lf 113811198713999)) (node (lf 29139809902597) (lf 6510321755) (lf 3350935) (lf 29139809902597)) (node (lf 16040452263) (lf 1062977070778040516) (lf 1966192) (lf 16040452263)) (node (lf 16980091061) (lf 140203773452495) (lf 16980091061) (lf 16980091061))) (node (node (lf 172051) (lf 123709085556881) (lf 141304359002337) (lf 172051)) (node (lf 6912532487) (lf 69825498701915) (lf 3293521) (lf 6912532487)) (node (lf 11879686289) (lf 9076843046387410583718) (lf 139653010145376) (lf 11879686289)) (node (lf 1153025970829394080) (lf 9445818464107209818288) (lf 1153025970829394080) (lf 1153025970829394080)))) (node (node (node (lf 2483200005) (lf 1794255) (lf 16712130775) (lf 2483200005)) (node (lf 1543675913) (lf 51682885648454) (lf 3252619) (lf 1543675913)) (node (lf 1532079) (lf 17114587355) (lf 3309935) (lf 1532079)) (node (lf 846776247694688404) (lf 68726792429613) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1122313) (lf 15906480269) (lf 16980598971) (lf 1122313)) (node (lf 1318945) (lf 6376104027) (lf 3309863) (lf 1318945)) (node (lf 4228259887) (lf 9445746397715736690848) (lf 126455112319016) (lf 4228259887)) (node (lf 12550824091) (lf 62129856897071) (lf 12550824091) (lf 12550824091))) (node (node (lf 7674566190327676371080) (lf 8781650092566125265038) (lf 69826438225983) (lf 7674566190327676371080)) (node (lf 10773348923201055662084) (lf 8389402717) (lf 3211591) (lf 10773348923201055662084)) (node (lf 26941189333009) (lf 1892455) (lf 123159664394326) (lf 26941189333009)) (node (lf 8523341883) (lf 1080995317645164718) (lf 8523341883) (lf 8523341883))) (node (node (lf 434197) (lf 6107619411) (lf 141304358904033) (lf 434197)) (node (lf 95668787273862) (lf 69825364451415) (lf 3293523) (lf 95668787273862)) (node (lf 8855234388183685070992) (lf 136904835916005) (lf 138553766936676) (lf 8855234388183685070992)) (node (lf 15369543813) (lf 1007699) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 13221666949) (lf 6241787981) (lf 2039929) (lf 13221666949)) (node (lf 2147647496) (lf 9076798002144061571270) (lf 3350935) (lf 2147647496)) (node (lf 7315267629) (lf 17114587343) (lf 3219847) (lf 7315267629)) (node (lf 3355754518) (lf 139104396091621) (lf 3355754518) (lf 3355754518))) (node (node (lf 9740061023700435124228) (lf 6375989319) (lf 2072701) (lf 9740061023700435124228)) (node (lf 6509830161) (lf 8255168603) (lf 3260715) (lf 6509830161)) (node (lf 7449468967) (lf 15504023779) (lf 117659824472116) (lf 7449468967)) (node (lf 8389107771) (lf 13503521126143398363182) (lf 8389107771) (lf 8389107771))) (node (node (lf 3422724115) (lf 62128917192781) (lf 69826371108926) (lf 3422724115)) (node (lf 125906229436549) (lf 16980353243) (lf 3195211) (lf 125906229436549)) (node (lf 62125695672361) (lf 56631426072614) (lf 136353804124246) (lf 62125695672361)) (node (lf 17114325179) (lf 62129856716849) (lf 17114325179) (lf 17114325179))) (node (node (lf 12147925125) (lf 1794259) (lf 141304224751841) (lf 12147925125)) (node (lf 26940786663433) (lf 12913288357382577635406) (lf 3162467) (lf 26940786663433)) (node (lf 483379) (lf 136904835915945) (lf 139653412798566) (lf 483379)) (node (lf 1468220762757849094) (lf 679987) (lf 1468220762757849094) (lf 1468220762757849094))))) (node (node (node (node (lf 155653) (lf 127008023044231) (lf 2023603) (lf 155653)) (node (lf 188423) (lf 14832836805) (lf 17249018097) (lf 188423)) (node (lf 26391030824968) (lf 140202833862871) (lf 3244397) (lf 26391030824968)) (node (lf 1482805) (lf 1941613) (lf 1482805) (lf 1482805))) (node (node (lf 2617434119) (lf 14027432133) (lf 8523849851) (lf 2617434119)) (node (lf 6241296397) (lf 9076798001593970114710) (lf 3244315) (lf 6241296397)) (node (lf 12684992677) (lf 53332622934096) (lf 126453501706256) (lf 12684992677)) (node (lf 16644473000) (lf 139104127590605) (lf 16644473000) (lf 16644473000))) (node (node (lf 9731956871) (lf 16040730831) (lf 1153060609606910172) (lf 9731956871)) (node (lf 1351717) (lf 9224371956933029675162) (lf 3244337) (lf 1351717)) (node (lf 11879702671) (lf 55531914428452) (lf 1835104) (lf 11879702671)) (node (lf 16980091067) (lf 140203907735759) (lf 16980091067) (lf 16980091067))) (node (node (lf 12013756563) (lf 132506252353743) (lf 9445881518900173848766) (lf 12013756563)) (node (lf 6912548903) (lf 1135030266232520908) (lf 3178833) (lf 6912548903)) (node (lf 11879702673) (lf 9076870068535266394310) (lf 131956428636256) (lf 11879702673)) (node (lf 1564833) (lf 62129655382064) (lf 1564833) (lf 1564833)))) (node (node (node (lf 9798992004) (lf 181425459019852) (lf 1126035161941164210) (lf 9798992004)) (node (lf 5838659591) (lf 120960373522580) (lf 3187075) (lf 5838659591)) (node (lf 483375) (lf 17114603743) (lf 3211631) (lf 483375)) (node (lf 32988905898004) (lf 68727060930637) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13355835527) (lf 15906480325) (lf 8523833403) (lf 13355835527)) (node (lf 999903581619568782) (lf 16711950553) (lf 3326245) (lf 999903581619568782)) (node (lf 15906218125) (lf 9445746397716005191888) (lf 1376296) (lf 15906218125)) (node (lf 8254906427) (lf 1080994217999302828) (lf 8254906427) (lf 8254906427))) (node (node (lf 13892968591) (lf 13893165199) (lf 1153060608667254972) (lf 13892968591)) (node (lf 55528894308389) (lf 8389369947) (lf 3178821) (lf 55528894308389)) (node (lf 16040583343) (lf 1062977070778040484) (lf 2031736) (lf 16040583343)) (node (lf 16980091053) (lf 140203773452463) (lf 16980091053) (lf 16980091053))) (node (node (lf 3556941843) (lf 132506252353681) (lf 17249067261) (lf 3556941843)) (node (lf 10847144907794660253702) (lf 53332690001999) (lf 3342673) (lf 10847144907794660253702)) (node (lf 16174686381) (lf 9076870068535266164902) (lf 126459138850916) (lf 16174686381)) (node (lf 1613893) (lf 9445818464106941382832) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 14631420108) (lf 17114783975) (lf 4630683653)) (node (lf 2147663892) (lf 51682885648406) (lf 3260675) (lf 2147663892)) (node (lf 12483674284) (lf 140202699579599) (lf 3342703) (lf 12483674284)) (node (lf 4228177943) (lf 13429734148748914294828) (lf 4228177943) (lf 4228177943))) (node (node (lf 2751537159) (lf 5436465223) (lf 17114816731) (lf 2751537159)) (node (lf 270353) (lf 6241869907) (lf 3162411) (lf 270353)) (node (lf 7449485359) (lf 9445746396616225063072) (lf 131952670539816) (lf 7449485359)) (node (lf 16845856923) (lf 69826572574799) (lf 16845856923) (lf 16845856923))) (node (node (lf 7674638256168252850316) (lf 1712209) (lf 69827176546398) (lf 7674638256168252850316)) (node (lf 10773348927599370608644) (lf 8389369933) (lf 3227975) (lf 10773348927599370608644)) (node (lf 62125695688745) (lf 61029808136231) (lf 125358687682646) (lf 62125695688745)) (node (lf 8523341871) (lf 1144046262788145326) (lf 8523341871) (lf 8523341871))) (node (node (lf 3556941829) (lf 5839151123) (lf 17249067249) (lf 3556941829)) (node (lf 1384489) (lf 69825364418639) (lf 3342675) (lf 1384489)) (node (lf 1466419) (lf 128108608659625) (lf 139653278580836) (lf 1466419)) (node (lf 125358017388676) (lf 1007667) (lf 125358017388676) (lf 125358017388676)))) (node (node (node (lf 13221798021) (lf 7315529805) (lf 16712130793) (lf 13221798021)) (node (lf 1270064576834265106) (lf 8191327264458147414166) (lf 3178761) (lf 1270064576834265106)) (node (lf 4094009381) (lf 9371954918371161194702) (lf 92368640737296) (lf 4094009381)) (node (lf 4161060886) (lf 132507057823949) (lf 4161060886) (lf 4161060886))) (node (node (lf 5167521805) (lf 7449731143) (lf 68727664902236) (lf 5167521805)) (node (lf 1319057) (lf 6376087579) (lf 3309867) (lf 1319057)) (node (lf 4228243471) (lf 15436906723) (lf 126455917625396) (lf 4228243471)) (node (lf 4094074925) (lf 13503584177088541343790) (lf 4094074925) (lf 4094074925))) (node (node (lf 10134659219) (lf 53331750395921) (lf 9445881521099734106334) (lf 10134659219)) (node (lf 810742502202318980) (lf 15101305037) (lf 3244363) (lf 810742502202318980)) (node (lf 62125695639569) (lf 60480052314150) (lf 138552827412566) (lf 62125695639569)) (node (lf 1564847) (lf 62129722499121) (lf 1564847) (lf 1564847))) (node (node (lf 98966046916740) (lf 1728659) (lf 17249050873) (lf 98966046916740)) (node (lf 26940786647049) (lf 123710025195735) (lf 3195235) (lf 26940786647049)) (node (lf 417811) (lf 136905372803301) (lf 138554572243056) (lf 417811)) (node (lf 1468229558850871302) (lf 67076786634802) (lf 1468229558850871302) (lf 1468229558850871302))))) (node (node (node (node (lf 141838207991812) (lf 117661570228358) (lf 2056419) (lf 141838207991812)) (node (lf 5838659591) (lf 120960776290500) (lf 17249018081) (lf 5838659591)) (node (lf 11342766245) (lf 15101321431) (lf 3309933) (lf 11342766245)) (node (lf 32988906012708) (lf 68727060930661) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 4764917767) (lf 14832771277) (lf 8389615707) (lf 4764917767)) (node (lf 414348759649124364) (lf 15101272279) (lf 3178789) (lf 414348759649124364)) (node (lf 15906218149) (lf 53332622934048) (lf 131951059927056) (lf 15906218149)) (node (lf 4228358203) (lf 139104127590573) (lf 4228358203) (lf 4228358203))) (node (node (lf 11745239183) (lf 14027448463) (lf 1153060609606910140) (lf 11745239183)) (node (lf 29140078370853) (lf 1810525) (lf 3326257) (lf 29140078370853)) (node (lf 16040468655) (lf 59380406452260) (lf 1867876) (lf 16040468655)) (node (lf 139100906021045) (lf 140203907735727) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14161240211) (lf 123709085573265) (lf 9408965512754617893054) (lf 14161240211)) (node (lf 3154436103) (lf 1826911) (lf 3211601) (lf 3154436103)) (node (lf 16174686383) (lf 9076870068535266394278) (lf 136354475212896) (lf 16174686383)) (node (lf 1548465) (lf 9445818464107210014928) (lf 1548465) (lf 1548465)))) (node (node (node (lf 1409359877) (lf 1695949) (lf 17114800375) (lf 1409359877)) (node (lf 14429642899) (lf 1761367) (lf 3195139) (lf 14429642899)) (node (lf 163831125229612) (lf 140202699612375) (lf 3244399) (lf 163831125229612)) (node (lf 103915996995749) (lf 68727060930605) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 13355901063) (lf 15906611405) (lf 17114833147) (lf 13355901063)) (node (lf 999903581619536014) (lf 136354476007638) (lf 3211559) (lf 999903581619536014)) (node (lf 1433647) (lf 9445746397716005191840) (lf 117659019165736) (lf 1433647)) (node (lf 12819341499) (lf 1957999) (lf 12819341499) (lf 12819341499))) (node (node (lf 1187857) (lf 16040845519) (lf 2089087) (lf 1187857)) (node (lf 55528088969221) (lf 68725987057741) (lf 3195205) (lf 55528088969221)) (node (lf 16040452239) (lf 1044961022799544484) (lf 2064508) (lf 16040452239)) (node (lf 139100905971885) (lf 131407143362735) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 3556941843) (lf 1080987069898670284) (lf 141304358969569) (lf 3556941843)) (node (lf 127005338443943) (lf 69825498701911) (lf 3162451) (lf 127005338443943)) (node (lf 16174686377) (lf 9076870067985174806694) (lf 131956697071716) (lf 16174686377)) (node (lf 178125984538628) (lf 9445818463007429755056) (lf 178125984538628) (lf 178125984538628)))) (node (node (node (lf 9463472261) (lf 1679437) (lf 17114783959) (lf 9463472261)) (node (lf 1476558856) (lf 47834259308566) (lf 3293443) (lf 1476558856)) (node (lf 3288703013) (lf 14967038159) (lf 3252619) (lf 3288703013)) (node (lf 4161159206) (lf 13429788193594314162220) (lf 4161159206) (lf 4161159206))) (node (node (lf 2751537157) (lf 6376005711) (lf 17114816699) (lf 2751537157)) (node (lf 794657) (lf 8255152219) (lf 3195179) (lf 794657)) (node (lf 4228243495) (lf 6913040483) (lf 139649252048936) (lf 4228243495)) (node (lf 1548349) (lf 69826572574767) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850312) (lf 62128917192783) (lf 69827176546366) (lf 7674638256168252850312)) (node (lf 125905424130181) (lf 15101305051) (lf 3342663) (lf 125905424130181)) (node (lf 62125695688721) (lf 60480052543558) (lf 126458199326806) (lf 62125695688721)) (node (lf 1432213954964701230) (lf 1974385) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 3556941829) (lf 1522266157846519826) (lf 17249067233) (lf 3556941829)) (node (lf 26940786663461) (lf 12913153249393756520526) (lf 3211615) (lf 26940786663461)) (node (lf 434227) (lf 136905372803303) (lf 131956831289446) (lf 434227)) (node (lf 1630279) (lf 811091) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1543577607) (lf 6241755205) (lf 16712016089) (lf 1543577607)) (node (lf 119859250946194) (lf 9076798002144061571222) (lf 3211529) (lf 119859250946194)) (node (lf 7315234853) (lf 1843297) (lf 98965710602256) (lf 7315234853)) (node (lf 1482921) (lf 132507057823917) (lf 1482921) (lf 1482921))) (node (node (lf 9887797121270329483268) (lf 7449862223) (lf 68727664902204) (lf 9887797121270329483268)) (node (lf 15100813457) (lf 14967087323) (lf 3326251) (lf 15100813457)) (node (lf 7449600047) (lf 1876069) (lf 131953475846196) (lf 7449600047)) (node (lf 8389107765) (lf 13503584176538181550126) (lf 8389107765) (lf 8389107765))) (node (node (lf 12013707411) (lf 62128917192721) (lf 9445881521099734106302) (lf 12013707411)) (node (lf 1368103) (lf 16980386013) (lf 3260747) (lf 1368103)) (node (lf 11215841098488869093392) (lf 131407277777095) (lf 139652339056726) (lf 11215841098488869093392)) (node (lf 17114325167) (lf 62129789829200) (lf 17114325167) (lf 17114325167))) (node (node (lf 1237015) (lf 14698602707) (lf 141304224686305) (lf 1237015)) (node (lf 26391030841380) (lf 140202833862875) (lf 3342691) (lf 26391030841380)) (node (lf 12550840499) (lf 1080992019110461608) (lf 139654083887216) (lf 12550840499)) (node (lf 127008023109831) (lf 2056439) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1106053) (lf 126457663250566) (lf 2056403) (lf 1106053)) (node (lf 712727) (lf 120960776290452) (lf 17248952545) (lf 712727)) (node (lf 8560081976655523119240) (lf 140202833862863) (lf 3342701) (lf 8560081976655523119240)) (node (lf 32988906012692) (lf 62129722662989) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 11208302727) (lf 15906513101) (lf 8389615675) (lf 11208302727)) (node (lf 12819112087) (lf 16711885015) (lf 3227941) (lf 12819112087)) (node (lf 12684992653) (lf 53332622835744) (lf 139647641436176) (lf 12684992653)) (node (lf 4094124083) (lf 130307497500845) (lf 4094124083) (lf 4094124083))) (node (node (lf 13892722831) (lf 14966972615) (lf 1153060609606779068) (lf 13892722831)) (node (lf 55528357437477) (lf 68725987057755) (lf 3277119) (lf 55528357437477)) (node (lf 12819226791) (lf 130307497435301) (lf 1884262) (lf 12819226791)) (node (lf 12685058221) (lf 132507191861423) (lf 12685058221) (lf 12685058221))) (node (node (lf 1220629) (lf 132506252353741) (lf 141304359002361) (lf 1220629)) (node (lf 6912598055) (lf 53332690034775) (lf 3244369) (lf 6912598055)) (node (lf 11879686313) (lf 8781695141208057757862) (lf 138553498501216) (lf 11879686313)) (node (lf 1548449) (lf 9445818464107210014896) (lf 1548449) (lf 1548449)))) (node (node (node (lf 2483101701) (lf 1794253) (lf 16712130791) (lf 2483101701)) (node (lf 14429642887) (lf 52232641372183) (lf 3227907) (lf 14429642887)) (node (lf 1532077) (lf 14967070935) (lf 3285391) (lf 1532077)) (node (lf 12148056213) (lf 68726792429645) (lf 12148056213) (lf 12148056213))) (node (node (lf 13356032135) (lf 14832738445) (lf 16980599003) (lf 13356032135)) (node (lf 999903581216882830) (lf 1794139) (lf 3260711) (lf 999903581216882830)) (node (lf 3288719399) (lf 9445746397716005126304) (lf 125355600674856) (lf 3288719399)) (node (lf 12685107379) (lf 69826572574823) (lf 12685107379) (lf 12685107379))) (node (node (lf 2951623176328392572936) (lf 16040714383) (lf 69827243663423) (lf 2951623176328392572936)) (node (lf 55528894275589) (lf 6510321741) (lf 3342661) (lf 55528894275589)) (node (lf 1450033) (lf 1062975421309026468) (lf 2080894) (lf 1450033)) (node (lf 1564735) (lf 140203773255855) (lf 1564735) (lf 1564735))) (node (node (lf 172037) (lf 1080978823360118928) (lf 17249067257) (lf 172037)) (node (lf 127005338427527) (lf 69825498701903) (lf 3277139) (lf 127005338427527)) (node (lf 16174686353) (lf 132506789404901) (lf 136354743648356) (lf 16174686353)) (node (lf 15369609413) (lf 1007715) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 11074183301) (lf 5436448837) (lf 16577781975) (lf 11074183301)) (node (lf 2147663880) (lf 51682885550102) (lf 3326211) (lf 2147663880)) (node (lf 4094042157) (lf 17114587351) (lf 3187075) (lf 4094042157)) (node (lf 4161159190) (lf 13429788191944442740780) (lf 4161159190) (lf 4161159190))) (node (node (lf 2751602697) (lf 7449747535) (lf 1144052860663316666) (lf 2751602697)) (node (lf 6509830161) (lf 6376087635) (lf 3244331) (lf 6509830161)) (node (lf 3154436111) (lf 194620404039779) (lf 1474612) (lf 3154436111)) (node (lf 4094124085) (lf 69826438291503) (lf 4094124085) (lf 4094124085))) (node (node (lf 1543675923) (lf 53331750412305) (lf 69827176415294) (lf 1543675923)) (node (lf 125906229502117) (lf 139103322218715) (lf 3162443) (lf 125906229502117)) (node (lf 26941055115281) (lf 60480052543526) (lf 131955757547606) (lf 26941055115281)) (node (lf 1564859) (lf 62129856946257) (lf 1564859) (lf 1564859))) (node (node (lf 12147925139) (lf 1761491) (lf 141304224751857) (lf 12147925139)) (node (lf 22542605918217) (lf 12913288357932669026382) (lf 3318163) (lf 22542605918217)) (node (lf 3959857203) (lf 132506789404841) (lf 138553901154406) (lf 3959857203)) (node (lf 56630687883271) (lf 811059) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 2617319431) (lf 7315497029) (lf 1153058410315186392) (lf 2617319431)) (node (lf 4093911061) (lf 9076770979996205891734) (lf 3195149) (lf 4093911061)) (node (lf 7315365933) (lf 53332690051153) (lf 1179664) (lf 7315365933)) (node (lf 2039989) (lf 139104396091597) (lf 2039989) (lf 2039989))) (node (node (lf 112161729912964) (lf 14027448519) (lf 68727664771132) (lf 112161729912964)) (node (lf 1843361) (lf 16846135515) (lf 3178801) (lf 1843361)) (node (lf 4058562945784431820814) (lf 59380406698052) (lf 139650057355316) (lf 4058562945784431820814)) (node (lf 8389107757) (lf 140203907735783) (lf 8389107757) (lf 8389107757))) (node (node (lf 10403111059) (lf 12396644407632502292496) (lf 9445881521099733975230) (lf 10403111059)) (node (lf 3154452519) (lf 139103322218701) (lf 3293515) (lf 3154452519)) (node (lf 11216124826914795126800) (lf 128108608413863) (lf 125359358771296) (lf 11216124826914795126800)) (node (lf 2089151) (lf 62129789829168) (lf 2089151) (lf 2089151))) (node (node (lf 188435) (lf 14430134419) (lf 17249050865) (lf 188435)) (node (lf 22542538801160) (lf 15101321435) (lf 3178861) (lf 22542538801160)) (node (lf 12148170899) (lf 1117020816129425576) (lf 138555109113976) (lf 12148170899)) (node (lf 118211393151111) (lf 2023651) (lf 118211393151111) (lf 118211393151111))))))
set_option maxRecDepth 65536 in
private def p2742652 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44a2c1c42308ad 0xa622c2c1d903ba 0x6622c3c4150626 0x6522c4c35907ee) (w 0x34408681d301be 0x122c24884a5096e 0x162e0028489091e 0x116a2c6c3af08a9)) (q (w 0x7ca2c7c401080e 0xa1414383990032 0x164613c842f0886 0xa4a2c9c3f3032d) (w 0x5d40cb459587f2 0x166621684428b2f 0xa6c14e8417040d 0xa6c20082a08b37))) (q (q (w 0xa8603881868537 0x1662200c50f095d 0x12142b344af88ce 0x76c089459d88f6) (w 0x11ac22341d783ae 0x2fc2b2459f885a 0x11bc23d85808b43 0x169628c84d88b47)) (q (w 0x167a2d3c42d088d 0x119c20f45a98392 0x16b60ef845e8b57 0x11122d7c3f108a5) (w 0x11a42d345b1885a 0x59e0b3811288d3 0x4de09d81370329 0x157209dc1750311)))) (q (q (q (w 0x112a2d3c40d0822 0x13dc26f45b38732 0x16d6086820b0976 0x70c0e583c50225) (w 0x16e603b800a8b6f 0x12f22ddc1c9088d 0xd0a25ec10d0932 0x10c408945bd87ee)) (q (w 0x17061c1844a8b7f 0xb0a2e1c42908ad 0x12ec08642c3885e 0x11a616e84688977) (w 0x171615e82290425 0x67c07881110301 0x5cc0cc45c78342 0x8a410982bf0816))) (q (q (w 0x1f406e82870512 0x44415f843682e7 0x11ec2e380f10816 0x6414281a108de) (w 0x166c0b9805b0016 0x10fa0b9c41f04ee 0x153a2e4c2d1037a 0x172421185cb862e)) (q (w 0x14dc03c85b88b9b 0x153414485cd0b73 0xaf410982e10452 0x11ec2a645cf84ee) (w 0x2c03b85370b9a 0x173c14382850032 0x81413b841f02e6 0xd841af802f081e))))) (q (q (q (q (w 0x17360ba818682e7 0xa1a2e7c2770539 0x10fa2e2c2890b8a 0x17142cd45d18846) (w 0x171606581848b37 0xa422e9c3f3087d 0x11ec20f429185da 0x175e02d800a8bab)) (q (w 0xa14143829d0032 0xafe13b82bf0582 0x171c030805d0b35 0x44421b405d84ee) (w 0x142a160c0f108de 0x10de1dc820b0b4a 0x116a2cdc1750329 0x145424745c7885a))) (q (q (w 0x176e00284b70bb3 0x3f22eec1cd0225 0x7142ee45df8196 0x142ec84da838b) (w 0x27405745d98416 0x17860ba81848bbb 0xf9224bc499092d 0x107a1f2c3eb0242)) (q (w 0x10d40894499854e 0xbb404382968bc7 0x179e0ba81988bcb 0x3740cf8537010e) (w 0x17ae1c6843c8bd3 0x103c24c85e90a81 0x97419345e986be 0x124424780048bdb)))) (q (q (q (w 0x51c0a081e8891f 0x124601b8096828f 0x432076c0ed0225 0x12dc08645db8bb6) (w 0x17be1fb8194896f 0x82a2f8c3ef067d 0x70408944db89b6 0x18e03181808383)) (q (w 0xd2a2f9c25d0a3d 0x122400245f5874a 0x2d419244898916 0x17de04382948917) (w 0x11722fcc083012d 0x2ec29045fb885a 0x17fe03980988bfb 0x662300c47b0bd1))) (q (q (w 0x21c301c29507f2 0x181e0f8834c8c0b 0x17420582bf0581 0xa9c0b9405d8342) (w 0x17942ad417383fa 0xb0621185c8857f 0x7d43008173057e 0xafe03e819882e7)) (q (w 0x182603881bd030d 0x5cc2d1860b82ea 0x168e038809282e7 0x183629682ed0a69) (w 0x3740b986050a71 0x17a40fe819f03ea 0x17a624c820482e7 0x81413b82a700b9)))))) (q (q (q (q (q (w 0x5cc2f4860106c2 0x176207802f06be 0x5ce0d981b10815 0x6ce10585a509e9) (w 0x71c0e0435f85f2 0xd86207841e8383 0xa222d2c22b0695 0xfdc1a045e984ee)) (q (w 0xd52302c1890c03 0x114a1aac29507ea 0xce41b4460f875e 0xa62308c40f06e2) (w 0x9e404e46138602 0x185e01b851e8c2b 0x133230cc33506ad 0x186e27284cd8a32))) (q (q (w 0xd6a30ec3f506b1 0x108c229461f81c6 0x188e18283308c43 0x189613183010661) (w 0xa52313c3850879 0xb74225461d8c3a 0x173e15285ce8c53 0xda2315c3990889)) (q (w 0x89c19940298052 0x18be118803e8c5b 0x10ea24bc4970009 0x178c22e46318846) (w 0x15d40ad85228c67 0x15240ad851e8a47 0x18de16e82868c6b 0x18e60e581c30225)))) (q (q (q (w 0x178a31dc42308a9 0x18f6231845f078a 0x18fe2218405069d 0x118623083fd08c5) (w 0x18a231c4110931 0x125400240638362 0x123624680048363 0x432002c4930009)) (q (w 0x12d408644938966 0x43625c810c892b 0x82a24cc4d70415 0x137410544b389b2) (w 0x12e626f820a896b 0x9d2105c4e10415 0x13bc13a44d789e2 0x1376279827489b3))) (q (q (w 0xcda13ac4ed04e9 0x13ec19b44df89fa 0xcde27c833689c3 0x124a276c5170a11) (w 0x145c24c44938a2e 0x9d628b82748933 0x127a19bc517066d 0x1464280449f8a32)) (q (w 0x123628c848c89df 0x12ca24ac5190929 0x146427044b38a32 0x129e28a84a689c3) (w 0x12269c51509a5 0x143c08640058a1e 0x12d628784b4821b 0x6c2274c4f709d1))))) (q (q (q (q (w 0x13dc25c41b189ee 0x135e27b84d68973 0x1312255c4c90955 0x83c2c844c58992) (w 0x13c606586048993 0x612279c0cb0689 0x61227bc0cb0b7a 0x4a422344f98c02)) (q (w 0xebc29d44fb8756 0x13ec22144fd8a7a 0x56c01b810289f7 0x7ae0f5828a8a03) (w 0x126406684cb03d9 0xca2265c341067e 0x4842df450984b2 0x117a287c44b088e))) (q (q (w 0x58c0894515885a 0x1fc247451782d2 0xebc07183568a33 0x31c25d4591866a) (w 0x74c0c981d101fa 0x16fe17485c28b7b 0x170e12a82590415 0xf8c17783870415)) (q (w 0x16f42df85c3064e 0xcc03f84970362 0x180604c8093006a 0xf72302c42908a5) (w 0x101c14f4641870e 0x170c17486048c87 0x1904105460587b2 0xc9c17782e908a2)))) (q (q (q (w 0x19160e884bd0c0a 0x170c22a842b0979 0x262323c5bf07b2 0x192e247864980de) (w 0x402326c0e30c31 0x1762327c0970326 0xb9422d465180fe 0xb141ef8325075a)) (q (w 0x10b42d884470706 0x10842234653882a 0xf8422883268cab 0x1fc0d885bc8caf) (w 0x193c04980350066 0x12e428283968b7b 0x196e04184968cb3 0x197601a8033092d))) (q (q (w 0x125c0bc807f032d 0x31c07080df097a 0x197e0818101019a 0x1fc330c17b032d) (w 0x198c32e865e8cc7 0x197e06f84b68cbb 0x1452332c2e90649 0x8b41d54667882a)) (q (w 0xfe40cb4669888a 0x19ae218844687f3 0x1992336c1df0ccd 0x125c2e186658592) (w 0xcc01a860100d2 0x193c2a785450c03 0x19bc32b854e8cdf 0x170c32e85448cdf))))))) (q (q (q (q (q (q (w 0x125a338c54f0b7e 0x3f408180e1006a 0x82c32e8659023a 0xc9c16482cf047a) (w 0x19c41f183e10652 0x47621c866f0cc6 0xcfc1a080cd03d9 0x47605a811c8cdf)) (q (w 0x2d408e846b0ca5 0x194e03480a4823b 0x19c603f80690125 0xcd4339c0e306b1) (w 0x82c327865c8ceb 0x95412c86650c02 0x197410546018aa6 0x195c110823d0562))) (q (q (w 0xca419383e307c2 0x154c05a855d0c02 0x195e0ef84608c03 0xf7c19283ad05ca) (w 0x16c42238383058a 0x2d4300846b085a 0x8b4223411d823a 0x180603481b0845b)) (q (w 0x65208ec1c90239 0x3840cc465d87e6 0x19e623585148cef 0x146233dc1df03d1) (w 0x6ac25e45198106 0xf64302864708a6 0x384325467d864e 0x12f40bc819501f2)))) (q (q (q (w 0x192e167820b09b6 0x5640a986450cc6 0xc9c17783290562 0x74425e467f8a8a) (w 0x19fc302c6050c8e 0x153a323c15902a6 0xca433fc2c50b3e 0x11ac0ef85148d03)) (q (w 0x19fc19246838a9e 0x15e233fc68305ca 0x105420b85730c9a 0x191c34083d90cfe) (w 0x1914325832887b3 0x199417786710c0a 0x18160ac81530cfa 0x18142ae846b0cf5))) (q (q (w 0x4740a783d90aa6 0xf642fe4605816a 0x4740ad80b50c0a 0x1bc32d411d8392) (w 0xf6604c8671012e 0x170a2fec385067d 0xca421281a9097a 0x131a302c4410876)) (q (w 0x694086c1d5021a 0xfbc21284ca8c8b 0x191e0e781e88997 0x174421f842506bd) (w 0x12ec0d284548c97 0xca232dc4b906be 0x2d4168860507b6 0x4740a981590a9a))))) (q (q (q (q (w 0x132c168843a87b7 0xe141f1825504b2 0x18160bc83fa8997 0x19f60dc8427087d) (w 0xf6c2a684cb0a89 0x4cc22a411d823a 0x11ac2d843db8262 0xe842c286668997)) (q (w 0x3fa265c47f0996 0x19fe01980970046 0x57c1ca84ef0981 0xe52340c1190436) (w 0x3fa341c49909fe 0x75c0f44685806a 0x1a0a344c3a10d0f 0x19741ed468b8232))) (q (q (w 0x19ea32ec131025e 0xee4229468d88e6 0x12fa347c3ef066a 0x12fe0af84938926) (w 0x1266130849909c5 0x3d425f81d10329 0xcfc1a283f7022a 0x652271c499042e)) (q (w 0xcfc1a283f701ea 0x197434084e28d23 0xe5608c839489c7 0x4c0f68497099d) (w 0xd1406685d88d27 0x15c04186830d26 0x3e40cc45d985d2 0x4c04c4683812e)))) (q (q (q (w 0x33401a83450027 0x1a0c03f8083091a 0x13bc1ca866f07ee 0x13be13084e5099a) (w 0xbe624684f505f1 0x138e174823509c5 0x96c04c85d9012d 0x8d4271803702ae)) (q (w 0x138e11a84ee82af 0x153c0e7847f0ccd 0x85c10d86910a92 0x153a271c2e509c6) (w 0x138c02686350996 0xb9419481c902ae 0x13605a811d064a 0x55e21583b908a9))) (q (q (w 0x82a026c04d0a99 0x45c1c7815f098a 0xba4177843b07b6 0x66a262c4230ba2) (w 0xfea265c131025e 0x196c0bc83b9066a 0x136425c85110b6a 0x26404b8057096a)) (q (w 0x45c1c784c5006e 0x1744174843b07b6 0xca411a811d0846 0xe4408b8440896b) (w 0xe4433e84be8723 0x123401e8652898b 0xcc13084e5093e 0x139c130403d806a)))))) (q (q (q (q (q (w 0x1fc0668083091e 0xaec01e809701fe 0x1a3201ec23506be 0xf419442bb8176) (w 0x85c2f8843a807b 0x4bc01e449f871e 0xca424f8391098a 0x186c130403d816a)) (q (w 0x1bc041848e898b 0x25c02b867d096e 0xf401b81510132 0xe4408e80b5096a) (w 0xd6201ec48b009a 0x20c3414025804a 0x12fc2608179091a 0xcd41a0404d82be))) (q (q (w 0x4e01a801282a3 0x26404b8057092d 0x921acc0fb019a 0x1a041a040258046) (w 0x1a0c26580fb07ee 0x85c0f64391812e 0x12d610d839483db 0xfaa265c3170b01)) (q (w 0xd6434244e3877e 0x13be27f85070912 0x87610e82210689 0x88626d8069091d) (w 0x20c27fc07f0919 0x3340af80970982 0x1a0a08ac11501f6 0xd141fb80130ca2)))) (q (q (q (w 0x19fc10e868b0682 0x104051804e82bf 0x20c03f848d0942 0x33408a80970132) (w 0xac4177815f01f6 0xee2020c321063e 0x123c229850d046e 0x19fc03f83ef0026)) (q (w 0xe440a88341068a 0x4e32e8681022a 0x144c25a868f0cdd 0x3d41ac84ef099e) (w 0x64c2df404f8432 0x1fc02780ff02be 0xdc12b80970106 0x10405a83270026))) (q (q (w 0x4e01e811d0cba 0x111a020c6890895 0x724027c1910812 0x45621584568147) (w 0x57e235847f0af9 0x57c2bd84730b01 0x64e1df846082bf 0x15ec2c085770996)) (q (w 0x11841d6864c84af 0x160426581df04ae 0x3ec04c80670146 0x3ee0af82c50186) (w 0xfdc0bd86930685 0x87433f86830126 0xe543498344863f 0x87433f848f0a06))))) (q (q (q (q (w 0x1bc04c831f00fe 0x42402643218132 0xfdc0ca813103aa 0x13bc26383950682) (w 0xd401b80f9000a 0x87418f807f0642 0x4c05a80fb0cfe 0xa2a002c11d007a)) (q (w 0x8dc229401384ee 0x10f2026c2ef064e 0xb4400240f98be2 0xcc2fc4005807a) (w 0x160028544807b 0x3ee06680350205 0x132084c0f70331 0x153c23f84db0caa))) (q (q (w 0x15340e4859f0a92 0x8760e4854c83ab 0xb3c338848f03a9 0xf407d82d10592) (w 0x2d41628005023a 0x11fc0b7804083ab 0x1062a685490a3e 0xd1218fc07d0535)) (q (w 0x6fc32f43218186 0x98401b864b0202 0xf4338848f09ce 0x19f41948325046a) (w 0x160426585ac86b3 0x7b410b84c48723 0x127c07d8358872b 0x199c12b43598652)))) (q (q (q (w 0xfec0e783350a9e 0x24c0af8059032e 0x13fc17482b70572 0x1394172848d0966) (w 0xbe202cc23504c2 0x654048807f0b7a 0xd141fb80f70332 0x164104821b067e)) (q (w 0x8d401b83950066 0x10ac22a405981f6 0x153c33683908123 0x55c25b40f782be) (w 0x15c1ec848f0a26 0x37c07b80970132 0x100c204864f01c6 0x25c01180fb0322))) (q (q (w 0x30c04c80670202 0x16410e8103018e 0xc941ac823505ca 0x754002811d0652) (w 0x1661d085b0800b 0xe4a002c0b50009 0x151207bc4b90a0a 0xa8a002c541000a)) (q (w 0x161431e40fb84ee 0x1614319410188e6 0x476239816b02ca 0x10ea0abc4070509) (w 0x7d414d41d58436 0x844171421d80fa 0x986218844484af 0xc92171c2c50649)))))))) (q (q (q (q (q (q (q (w 0xba425c42f985a2 0xba426d435985de 0xa9c143439385de 0x119c2d8439584ee) (w 0xf661de83de8773 0x5ae0b581650225 0x102603e81f50545 0xda41b1814901e1)) (q (w 0xf460a583d08293 0xee2250c6670b8e 0x3d41ef422d845a 0x2a1dcc3410c32) (w 0xb842cc427f84fe 0x11402944b5873e 0xcd41d783b8898b 0x131e11581f28773))) (q (q (w 0x81a267c30d0531 0x13be1ae84e78492 0xb6c27fc2d50425 0xbe2282c2850a07) (w 0xd1c14542f9816a 0x15400a803e8a1b 0xe141ef401580a6 0x14461cc8442807f)) (q (w 0x17ea013c0270051 0x974194402988d6 0xa7412382068af7 0x35c1a545ad853e) (w 0xe14318439d873a 0xd8c02e83648b7b 0x16fe19c834a80bb 0x17661b883390691)))) (q (q (q (w 0x1722f8c14f07bd 0x17620783710672 0x102a2fcc46f08bd 0xa9c14e46198672) (w 0x18ce242832c8c37 0x661428019050d 0x168a31ac0b50651 0xf14230463d816a)) (q (w 0x104c1df845a878b 0x6a60d486048c97 0x1182183c30708c1 0xc6423046058616) (w 0x1112328c3c30c9f 0x194e1d2842d0396 0xa7a32ac1750541 0x186a14fc29d048e))) (q (q (w 0x8a4144461b8822 0xdd420f4289850e 0xdc41b0465b881e 0x11b4206841e86c3) (w 0x197e13b829888db 0xb614c802d0539 0x199e2088277054e 0x7ca336c08f0545)) (q (w 0x117a337c399073e 0x65a1e8c45b07a2 0x2e42f64671810e 0x7fe0ff82a28cff) (w 0x1a061fe84070059 0xcba316c62d0895 0xe6413046838616 0x1a16184833084c3))))) (q (q (q (q (w 0xa82344c4810b75 0x101c22142a1836a 0x88c11382850d17 0x1a3e13e802c8d1b) (w 0xa62346c2250d19 0x9f414e4691840e 0x1a5e23e85b28d2b 0x66234cc2dd0509)) (q (w 0x80c13f469b8b2a 0x9fe20b829b053a 0x59a34ec14507a5 0x104c1b1416182c2) (w 0x7440e985b482cf 0x6e00d80da8d3f 0x44a2cac595032d 0x111c2218129035a))) (q (q (w 0x105413e84ce835b 0xe9e1d3834e899f 0x2622d7c5af0525 0xb9423046a1806e) (w 0x101c15146a3875a 0xa72232c4650d4b 0xbb422946a7880e 0x104c22f46a98846)) (q (w 0xc5c20a85ce8d57 0xd9412482048b9f 0x1abe043869a8d5b 0xcca2e0c1b50b81) (w 0xfc414846b18482 0xfb2148c04d0466 0x18b2359c39f04ce 0x9dc30d462d85be)))) (q (q (q (w 0x194e23586528c37 0x17e215dc16f0575 0xb6426445f9881a 0x8b6216822c8993) (w 0x95a250c4150941 0xffc1b54257841a 0x119c116436786ce 0xdae10c849e845b)) (q (w 0x18021ffc0cb0275 0x101c286449f80de 0x1436223844b009e 0x69402b80250bb5) (w 0x3f40c481850262 0x38c0ba859b0332 0x3f408b8184804b 0x960718175004a))) (q (q (w 0x5d4012800d0311 0x32c19a80e301fe 0x15e0678188804b 0x1a6a067c22b0895) (w 0x20414a422b81c6 0x69c0ca45db84e6 0x17bc1ab41a7834a 0x252098c1330262)) (q (w 0x11ac3554133810e 0x73422545ef885a 0x13d417b41cd8742 0x5ec0cc42f78966) (w 0x9742a444b38112 0x1806358832c89eb 0x1aae15982b70645 0x4be097813907c1)))))) (q (q (q (q (q (w 0x1362358c2a50d31 0xe242da42b7856e 0x87e1a18341043e 0xd0621482f108a5) (w 0x7ea1a1c59308a9 0x86419244d589aa 0x12c407544d9864e 0x122424d45938362)) (q (w 0xfdc1ab44898072 0x8a4067449b8332 0x8a60658188819f 0x185235ac5b70051) (w 0x4840f4406580ca 0x8d41ee41218252 0x136a30ac3b308a6 0x163235bc2eb05ce))) (q (q (w 0x5d4338458d8846 0x1ae61b783648ce3 0x1aee26d84d303f5 0x652101c2030cd9) (w 0x1a42336c17501c6 0x1af6208866704ee 0x179a35fc38d0b69 0x38c2ef46c181c6)) (q (w 0x1b0e228819a8bbf 0x1352362c1f506cd 0x6c1a444d5892e 0x7c41a7401b8696) (w 0x1b1e04482928697 0x1772014c4130051 0xfe42fb45dd8056 0x9dc35843f9810e)))) (q (q (q (w 0xb7413b80188bef 0x7dc045861c8d63 0x139426681ec83ef 0x38c0cd41ed84be) (w 0x139625e8512899b 0x10f2289c0cb02a1 0x30c0c5461d8846 0xe241c385b48d93)) (q (w 0xae01582068713 0x36a365c519096d 0x6d40c34017802e 0x1b3e0c181a28d9b) (w 0x1b4625b80e1091d 0x1b4e21282b10875 0xc9419382c70b85 0x20404284968dab))) (q (q (w 0x45e08b85b48103 0x21c010801f0c05 0x180e24a84ac8043 0xe2c21d821907b9) (w 0x180e30180ea8433 0x181236bc0dd0335 0xfbc1ab460583be 0x7da1f7c3af0c1e)) (q (w 0x8d41f040e981d2 0xad41fd41f7847a 0xad611d8620846b 0x10f22f7c1df0bdd) (w 0x5e425d4427884e 0x13c1c183208db3 0x44081404f8896 0x8ec1ee4103801a))))) (q (q (q (q (w 0x3142c543218466 0xe941a746db82ea 0x1b6e06586da8dbb 0xdbc1df833902cd) (w 0x1b861f9843a8dbf 0x16cc0da86c90c7d 0x6ec0c5463f8732 0xefc35c40c5818a)) (q (w 0xd2235cc4130672 0x22433046c986de 0x7ee07181fa8113 0x14ea330c3390d91) (w 0xbda29dc53f0bde 0x7841e242f78d3e 0xf161d6846083c3 0x11522f7c1230895))) (q (q (w 0x98c19746c9876a 0xed41ef46e388fa 0x1b9e0b581e88dcb 0xda61bc86ad06d1) (w 0x1b8a1bcc0870125 0xf1c1f446ad8612 0x78617281e0878f 0x1ada374c47d0a21)) (q (w 0xf6c37246eb891e 0x1afe1c586be8ddb 0x17e2013c02706d1 0x8dc1ef45f983be) (w 0xeb41b3423787c6 0x1bbe09a864486cf 0x2e42bd46f18332 0x1bce13383328af7)))) (q (q (q (w 0xd9a1b4c40f06d1 0xb7c109436783ea 0x10c40b042df85ae 0x1b6e06486da8deb) (w 0x117c329c6530b09 0x117412685148def 0x2e4248445d885a 0x10c4334850e8923)) (q (w 0x7a428b816302d2 0x2e605c86a082d3 0x13c60c585c109e1 0x72c2c283cb0051) (w 0x2c432340298c72 0x986130816a8b83 0x44a057c07d015d 0x1c06d46478742))) (q (q (w 0xd9e06e83668cd3 0x6122dfc36f0b7d 0xcc04b46a18db6 0x110c11384fa8df3) (w 0xe942f785f48df7 0x48e091834e8bdf 0x1aca358c2a50d61 0xa9c35e46b388fa)) (q (w 0x4c607381308d7b 0x191a37ec23f06c5 0x191e223844b0862 0x13561d983af09a9) (w 0xef235dc0e10d75 0x3240c443bd89ca 0x62623b865a8193 0x44a206c40d0b55))))))) (q (q (q (q (q (q (w 0x111a0e2c1c50cd6 0x32c27844e5880a 0xb64170821289e3 0xb94176853a8b57) (w 0xa6014859e8a77 0x143e0f481630a1d 0xd3a32dc0470159 0x181a335c3a303de)) (q (w 0x12ea06ac33901aa 0xfe2303c1b70376 0x21c1a183ad0d8a 0x180a1a1c0870dae) (w 0x4d4010811b034a 0x19c40cc81330b9a 0x1b1604381750276 0x1b121b3c3670b5d))) (q (q (w 0x21c0ba813b0212 0x4261a881330a6e 0x84a1a8c0cb09f1 0x86c1ef44f983de) (w 0x21604286f88d8b 0x16bc11d82710931 0xbb414b84910526 0x42603881088daf)) (q (w 0x9c414946f98a6e 0x9cc36342f185e2 0x74c06f859a8d8f 0x10e02180508dff) (w 0x7aa028c08b0ced 0x13c427b808b80ce 0x1b403a81b089ef 0x16fe1cc85be8363)))) (q (q (q (w 0x181a0f9c1f30d31 0x5d42e241b18362 0x19de03a80568c0f 0x2d4380c07106f1) (w 0x167c2db84608e07 0x12d410985ab0622 0xde225ac1df0ca2 0x22c27945b7816a)) (q (w 0x38c043849a8117 0x15d40ce853309e7 0x11742308413075a 0xb6417082130632) (w 0x77c25a853d0b52 0x124604384908aeb 0xa1a382c5750a9d 0x161435a4707855a))) (q (q (w 0x9e420546b58396 0x1c2e1d182128e13 0x8a2386c4c70509 0x10bc288470f80e2) (w 0x17641e0828309f2 0x6260c4839900ba 0x1324133c2670425 0xb740f383330c02)) (q (w 0xa2c033863e8783 0xd3c00b828a8c7f 0x18e40b583c6802f 0xbf4325416b8386) (w 0x84c05f86ac878f 0x102356c5bb085e 0x24c04a80b1006e 0x7ac0274041810e))))) (q (q (q (q (w 0x13e2dd84070392 0x724314839f0d59 0x18e432341eb85ba 0x19460ef86508c8f) (w 0x21c33885c10125 0x19c615084468b83 0x7ca356c1b50ca9 0x193a0f9c2dd0032)) (q (w 0x1c42784711875a 0x19c02047138ada 0x1c4c29e81c9009e 0xb7421c85330ada) (w 0x2ac02f809c8083 0x8041b6405f815a 0x1a4a100c3cd01de 0xcfc2e680e900da))) (q (q (w 0x1c42e040e9866a 0x170602d807a866b 0xe7c349c40703e5 0xb741e08629088e) (w 0x1c4e0f383328783 0x33a38ac4470df6 0x7cc142868d0e26 0xb741e08715080e)) (q (w 0x1bec34686928783 0x1a2c34c469385ba 0x1a2e16e84f90e16 0x712342c2630d09) (w 0x73c35141cd839a 0x96012852a8d33 0x940c186f90a8d 0xf5438240258a8a)))) (q (q (q (w 0x101c03c870c8d47 0x7242dd804f0896 0x14dc15680b505c6 0x1a8c1768419051a) (w 0xca2012c543004a 0x1bc04042ad859e 0x96012854485c7 0x122a171c2e30171)) (q (w 0x12d429f46fb858a 0x60c35144b58e06 0x74435044b5896a 0x1a860ba80510d8e) (w 0x17a0f2c1e507d1 0x91412083270162 0x18fc27c81e504a6 0x10bc21884070732))) (q (q (w 0x73c22983ad0b66 0xbb4288842108ae 0x72429b41e5896a 0x7960f285b30483) (w 0x61402881150db5 0x4560ba86c70d42 0x9161768185836a 0x114c1d6826107d1)) (q (w 0x52315c62b0842 0x84a093c053024e 0xb641cc862b02d6 0xb14191825305c2) (w 0x5ae25a82ed03ca 0x10140e581c90035 0x6e1cc85110b66 0x962a1816b0049)))))) (q (q (q (q (q (w 0x14a401480e90a61 0xe0c0da852f0a6a 0x3a609483ab042a 0x5ae0da83510a89) (w 0x3a607485370706 0x146c0f2c5170989 0x2c40e18639016e 0x2dc0f2851c842b)) (q (w 0x14a0f2c1c30c72 0xd4628b80450176 0x17b40e186390a36 0x147225ac2ed0a66) (w 0x17b40e1863906a2 0xe0c25a816b0a7a 0x4a41d58231044e 0x7921a8c0e905da))) (q (q (w 0xd440588215048a 0xeac113823101d2 0x13dc29f40e98252 0x812094c5730a6a) (w 0xe041b2836301de 0x183c31c853101df 0x15b20f2c28d0a66 0x6d40b584f707ae)) (q (w 0x18e20b5c2ed064e 0x7940c284fd01de 0x4a41768453075a 0xff420284070842) (w 0xa3407485990886 0x882074c1b50832 0x21c01e809300de 0x940e480e881df)))) (q (q (q (w 0x8fc1c0836281d3 0x79628b8049002a 0x14cc30786f90a61 0x1be427e421585da) (w 0x114c10a816b044f 0x6d4203812905da 0x83427d8421085a 0x2dc0f2851c82d7)) (q (w 0x61427e81cb0c72 0xeb410a816b0162 0x106409482ed08a6 0x101c20283fd036a) (w 0x13ec21684310842 0x9407481c9041a 0x7741e7864e81d3 0x145c02480148253))) (q (q (w 0x2dc129851b002b 0x183419283230162 0x70c0e586390252 0xb84162828d0b56) (w 0x16141e784608093 0x87a05bc1cb0c72 0x18e41fb8177025a 0x14fc2be80cb0b8a)) (q (w 0x6d410980b70ae6 0xb9417682eb05ce 0x4b618c80b68253 0x4b42b986070a7d) (w 0x18e2096c1b50426 0x14740e581c3002a 0x454129853d04ba 0xc8c058812d0426))))) (q (q (q (q (w 0x7240da8129064a 0xb1416c82e10092 0x19ea00ac02501d2 0x22c27840498162) (w 0x13c03385b68117 0xe0c203808b0a7e 0x167c22584470ae6 0x3a60ef8120809f)) (q (w 0xde208ac4190345 0x100c0c8812980ce 0x16c41d581250cf2 0x4b617281df05c2) (w 0xeac09680b101d1 0x45437d82e10b62 0x123a074c52b009e 0x22401e85b700de))) (q (q (w 0x5a412c81cf0d6e 0x2d429383290176 0xb14074857d0af6 0x13e295804f0df6) (w 0x15b430786f90ad5 0x226223842105da 0xe0c044808b044d 0xbb422984070896)) (q (w 0x2aa044c4470842 0xeac0a1820d0636 0x2c409081e90226 0x19c03b8379013a) (w 0x22422b81cf0e0e 0x101c2108431085e 0x1064146844b088e 0x13c176844d0a56)))) (q (q (q (w 0xeaa044c025002a 0x1bec044408b8242 0x9400a804f05da 0x724381853c802b) (w 0x1d424b404f804a 0x1b1c0ba85cd00a2 0xb2419381b50b86 0x2ec0934089864a)) (q (w 0x2260448536813b 0x2ae13880870525 0x195a044c1c90111 0x170a074c3dd075a) (w 0x14403a806d092e 0x272028c1750b9a 0x144074406d8a2e 0x14617282e7036a))) (q (q (w 0xeb430f828f0935 0x14ec32980e308c2 0xe0c0e482e500a2 0x13c044854f0b32) (w 0x84a028c0150a56 0x1d619282e5016e 0x149c0e1804700d9 0x94c12e80750426)) (q (w 0xb1416c82e10652 0x13e05a804f00a2 0x2ec1d685f103d1 0x974172851b08c2) (w 0xf7a028c329064a 0x144024814f0e22 0x167c1c182c50b56 0x14cc29a86530b62))))))))) (q (q (q (q (q (q (q (q (w 0x15d40c181148093 0x2ec279852280a3 0xeb41ef814f03d2 0x77c28a84610826) (w 0x16c41c1832505ca 0x1442168447058a 0x9400a804f0092 0x14da00ac54f016a)) (q (w 0x540e4852b048a 0x13e27a85248093 0x111c20381290e0d 0x10641468325058a) (w 0x56024801505da 0xfba024c157088d 0x2d400a405181c6 0x1b6071849a802b))) (q (q (w 0x1aba00ac0150a85 0xebc03640758d86 0x27612c82ac8113 0x82c36b82e30931) (w 0x199426c83270522 0x2de0af82ed016a 0x1922040c0350101 0x27407740e9806a)) (q (w 0xb9c21c815f016a 0x3ba090c2ed05d6 0xc9c05b82c904aa 0x540908439064a) (w 0x57a05bc52b063a 0x2dc26c82ed013a 0x2d418e80150872 0xc9416485c2802b)))) (q (q (q (w 0xb2411040b7864e 0xc9426c82970466 0x96c15640ef864e 0x127401c80ef0d6e) (w 0x34034848f091a 0x3cc04980970042 0x5600a80b5010e 0x11fc01281eb0229)) (q (w 0x5e0918016804b 0x153a00ac0150a85 0x14ac2a480870112 0x9400a82dd0b52) (w 0xcba012c547022a 0x21c0444039817a 0x5d4150833481df 0x4860ce8536822b))) (q (q (w 0xb7408a86f50ce1 0x5409081750902 0xa5a012c025022b 0x21c1fc835508a2) (w 0x4a637c80248247 0x4a400a847d03d5 0xeac067828a825b 0x1a242258125080e)) (q (w 0xb7424081c90146 0x28e09680150252 0x11441b280dd0d35 0x53c10683df0d3a) (w 0x73c05881e90116 0x153c043834306f2 0x112c27283fd0706 0x7242d486890082))))) (q (q (q (q (w 0x5416e80250902 0x4a403384190702 0x10608a812d0146 0x712045c1110399) (w 0xe9400582130402 0x10bc03b80790746 0x1a24286844b07fa 0xce409484810392)) (q (w 0x5416e80250082 0x9606c834a802b 0x150a020c145020d 0xf02051c5370e06) (w 0x542a584790556 0x542a5819f0146 0x41e00a854a8147 0x45621581d108ad))) (q (q (w 0x49613b82a50531 0x1b42094c4770311 0x1324137412d81be 0x2f4195820f0422) (w 0x173205ec2d7065a 0x1c42238145836a 0x5416b842f0a72 0xa9416b842f0d12)) (q (w 0x72c2254157817a 0x55a0b4c3a102bf 0x9241f4415785fe 0x2f617d80bc82d7) (w 0x61622183fd0c85 0x59a0c4c1bf0c89 0x24a0b3c3c903fa 0x152006c097001a)))) (q (q (q (w 0x4440b840558182 0xbc35c40c1821e 0xb6c142402f8dbe 0xe5a087c21309f2) (w 0x19020d1c4bd0a0e 0xdc41a641c584b2 0x54408c80fc8397 0x6cc17a40c7818e)) (q (w 0x92c127846482a3 0xa8a0d9c0ad082a 0x118420383c3040e 0x5720eec41508be) (w 0x74404841e58926 0x7ae112832c8123 0x1a0a100c2d50659 0x25210ac475017e))) (q (q (w 0xaa414c401f803e 0x88618180958822 0x6e40df86ed0b69 0xb2113c2d30596) (w 0x10cc384423185f6 0x1afc0df843c8467 0x89c3134245897a 0xe1421186310c2a)) (q (w 0x96e1668328844f 0x184a145c30f0d29 0x1bca147c41703fa 0x73c2cb429185b6) (w 0x6fc1c68440855b 0xb263788196837f 0x72a165c2fb0d29 0xc3c27c41cb8672)))))) (q (q (q (q (q (w 0xb8e241846285af 0x9ee13d8077050d 0x84a17ac47109c5 0x994109430f844a) (w 0xb6c109426584d2 0xc6e329845c84d3 0xc9e0f182430661 0x23c19ac08d0015)) (q (w 0x1c03d427f84fe 0xbec131826680f7 0x9a2196c32d0666 0xcb416a832d0c4a) (w 0xc3a196c0bf04d3 0x78c1988633047e 0x116c2c78433012a 0x256242830308c2))) (q (q (w 0x101c34084ef0441 0x117a110c3030552 0x11b411083d1064e 0xc0c1548411090a) (w 0x994112826e861f 0xd743198331099e 0x117c1be81e30792 0x11b4110832d0342)) (q (w 0x104404a8303090a 0xdec23641e38552 0x2540f18361061e 0x9a204ac411090a) (w 0x5e409641e3854a 0x59431c8260825b 0x13e41cd86608443 0xa1c00c85d6844b)))) (q (q (q (w 0x43c16a82cb0462 0x98620b8277051e 0x81e267868f040d 0xbe36f802f0409) (w 0x99620882a70cbd 0xc6a110c47f0441 0x1140934269882a 0x1bda093c1630176)) (q (w 0x9a2137c46b082a 0x1054080426988d6 0xaa435a80588553 0x191a02cc47f082a) (w 0x175c30d42a988fe 0x46c1a242cb8cce 0xa46243829085ab 0xe4a03dc00900f5))) (q (q (w 0x11cc0c9430f8a32 0x6b40a585c68327 0x7fa0d6c42d08be 0x3c09d41ff811e) (w 0x14e2007c5ff00e6 0x1dc0c8431b80e2 0xcc606b83a6864f 0x8ce1e482330425)) (q (w 0xd221a5c0d70db9 0x50c02f434989f2 0x57a02fc0c102e2 0x4f431040c18752) (w 0x11cc32841438b06 0x3561b980d482bf 0x6ca0b8c27d0461 0x11fc00d41b38632))))) (q (q (q (q (w 0x11c421983c68037 0x178c0a083648463 0x9120a0c413080a 0x10fa122c20b0846) (w 0xb213ec4250562 0x18a2158c4150606 0x7ac311431988fa 0x8e415a41eb860a)) (q (w 0x27c05085d0856b 0x28617f8200813f 0x14da100c3cb0bc5 0x38c2c4419f833e) (w 0xbb41a985ae869b 0x522091c0870246 0xbb41154149840a 0xc4422f4205810e))) (q (q (w 0x8bc029422b8866 0x17840d8813a80a7 0x125c35b80b68363 0x20404c422f891e) (w 0x170c12d40818126 0x1b5417582e70416 0x50e17681428417 0x19ca12dc1df0325)) (q (w 0xb4431a42e787ee 0xb340ea832285d7 0xc4623f86e683ab 0x1a6a017c15f005d) (w 0x4ac31741238246 0xf8408c81e48257 0x21c03a415f87ba 0xae125802a80eb)))) (q (q (q (w 0xc620e0c1c10a6d 0x154a0f2c6ad0732 0x5d429681e50e1e 0xb740ed82a883cb) (w 0x1ab40f2816d03d2 0x91c1b6837e83b7 0x52c13186e307d6 0x5940a383110426)) (q (w 0x22c1cf83fd085e 0x1a242d984e5039a 0x6740e482dd0c52 0xdbc1ce408b8a6e) (w 0x10cc22f41478672 0x1b2407b414b8826 0x160c22a823d0b6a 0x72600a8540833b))) (q (q (w 0x12fa096c17b0259 0x46437f81a7006e 0x144c2ef860701fe 0x17e2065c0e30196) (w 0x90c10940ff862e 0xb6417083e707da 0xdec00d82210732 0x150200dc4830146)) (q (w 0x151200dc01b05c6 0xdd41bd85470196 0x3fc2e586a68197 0x66403e80870a82) (w 0x32c2a3854f01c6 0x14ac20d8375083a 0x68400d81750342 0x15240cf860b0a9a))))))) (q (q (q (q (q (q (w 0x39c098813e8037 0x32e0e98137076e 0x4fa073c00f0a31 0xad414b40ff8cba) (w 0x4c603486ea8233 0x18240de82d10ba5 0x1560b78054827f 0x154a0b7c0150aa9)) (q (w 0xbf40a541a7802a 0x206040820a8297 0x1502002c0050a6d 0x5fc19341bd8df2) (w 0x3d607a819882ff 0x7360fe831504c9 0x82e13b82a70509 0x3b4089804106c9))) (q (q (w 0x65c096819a8083 0x91e1e48306825b 0x92e16e86930665 0x1122131c5a50395) (w 0xb6413c8619031a 0xce4131418d885e 0xc4c2e3426386e2 0x198c24742658792)) (q (w 0x4b41c686e085c7 0xaf4109412d832e 0x10b4233822d088e 0x6640e780ae857b) (w 0x8a2057c1750b36 0x14b42a981750636 0x67c0c181090342 0x41433480f085fb)))) (q (q (q (w 0x3c612483cd0c22 0x17640e58213074a 0x17414182d905c2 0x60c08482ab0aa2) (w 0x3c2141c2fd033e 0x522078c19f0306 0x1e19c800701aa 0xaf41d181af0465)) (q (w 0x44c1e984af035a 0xdc419c85ef081e 0x9e4217861881ab 0x6b43858348835b) (w 0x2406a81110302 0x1c06d810506d2 0x60c20785ef01e2 0x11ec1b88339033e))) (q (q (w 0xaac2a8812900ba 0x67c0c1810905fa 0x5cc05740078506 0xf34308811301ba) (w 0x103c1268249049e 0x424155855100ba 0xdc42fa819f0306 0x1c0e582810672)) (q (w 0x70c22340af85fa 0x524004818108f6 0xce40cf8183081e 0xaf41e940d586e2) (w 0x10206dc111035e 0x35406d80ed004e 0x10bc0d680630586 0x17d414080af0426))))) (q (q (q (q (w 0xa0c00382630396 0xaac2a8805d0252 0x103c17e833906e2 0xa9c0cf81830212) (w 0x131c366844a800f 0xe54105801900ce 0xcf40ba81cd0b56 0x9dc003847b033e)) (q (w 0xa62d58028804f 0x60c08480270a81 0xd842a24027833e 0x1e013800708f6) (w 0x156a013c0bf03d5 0x18242a640418c12 0x1e0cf8175000e 0x14aa02ec06b0125))) (q (q (w 0x2d42a140af8342 0xa44342821281ab 0x120c15580bf0142 0x37627c828481b7) (w 0x3b62d584f90415 0xc4c2c382490b8d 0x74c12240f1882a 0x18ec048821905e6)) (q (w 0x24621183410c42 0x416108830d040d 0x5a2084c2c70649 0x33410f411188fe) (w 0x60c0c040cd89aa 0x5260e385368253 0x14da0b4c1910a6d 0x1e429b407780ee)))) (q (q (q (w 0x5ce0c7853680f3 0x14da0bec17d0a6d 0x36429b40d781ae 0x18e0c1806281b3) (w 0x5a0c0c5bb0a6d 0x9429b40178306 0x63e0c185c0804b 0x14da0c8c27b0a6d)) (q (w 0x60c03d41ad8662 0x6be1a5853680f7 0x6f20bfc17f0a6d 0x51c29b41838306) (w 0x6360c68536828f 0x155c24381db0081 0x2fc296812102ea 0x5d40f28040837b))) (q (q (w 0x6f60de80f30aae 0x12ba04fc09f012d 0x1b2a0e3c45d0b56 0x72e0ba81990dfe) (w 0x194c22e82bd08bd 0x11ec2ae85a7085a 0x67c0ba80c8839b 0x72a064c1a10a5a)) (q (w 0x1c2aa80e3036e 0x8a42a981cd018a 0x684296819f02ea 0xe8c0e340c58192) (w 0x18c032840b0676 0x18e40e1814d0152 0x8ac109822d03ce 0x77c03e845d0bf6)))))) (q (q (q (q (q (w 0x38c0cf81750332 0x1c2aa81a10a5a 0x157421685a708f6 0x62c0da80c480c7) (w 0x166c0e886db00e2 0x664041807f00c6 0x14b4071819f02ea 0x10400385550342)) (q (w 0x45a020c19f02ea 0xf7c36981a507b6 0x188431d861d0c2a 0x84a031c4230432) (w 0x196240862d0c02 0x2a621a817d0815 0x316152827701b9 0x3ea064c1270381))) (q (q (w 0xb400540fb882a 0x9dc358863700b6 0xa942e78303082a 0x1a6c1b38296805b) (w 0x38c03a849a80b7 0xd0c228805a822f 0xb9c0ca4127810e 0x1ac433785f6829b)) (q (w 0x38c0a6418b8632 0x73c1e2861e829b 0x1042ac414d829a 0x4e409e859a832b) (w 0x6dc0dd86ca8273 0x45e0438116834b 0x3240b1804500a5 0x16ba029c0bb0382)))) (q (q (q (w 0x2ac21b40c985da 0x58e09c84548157 0xe2076c0f101d9 0x3942cd403984d6) (w 0x8c2cb40e583a6 0x47c16a40238b36 0xb7405f860081e3 0xaac2a541bb8902)) (q (w 0x6ec15281c90376 0x70e10e835a8377 0x101c21784f9002d 0xe6434b86e9080a) (w 0x6ec0ca82dd0146 0x75c15081e8802f 0x120418e81a10b42 0x44400b816d02ea))) (q (q (w 0x13bc0c2401785ba 0x1a341cf86b307d2 0x594109807b031e 0xa9415480bd0c6e) (w 0x120416f86b104ee 0x9a00bc0170376 0x2f434581f30902 0x540de8277054a)) (q (w 0x6ec24083d5002e 0x84c0a280ce802f 0xa9431b80bd00ce 0x1a1a013c5f704ee) (w 0x1b3c10981610182 0xa8422381570862 0x5d42408419017e 0x156205ec2dd0376))))) (q (q (q (q (w 0xe8c02482ab0146 0xb7405e8629019e 0x1a2c12540498902 0x12040f3854b0556) (w 0x83c05e80170376 0x2f42a540178092 0xaac0f380a08093 0x84c21784470092)) (q (w 0xb740dd8481002e 0x5e0dd8481004e 0x1bf2013c00f0b15 0xee4197816f0486) (w 0x15642ab855d0612 0x28c2a983810426 0x139423483a50182 0x14ac1fe86290706))) (q (q (w 0x19415582a50242 0x6042178241017e 0x126240801705ba 0x84c1d180a30a81) (w 0x7a4287805f0612 0x194152804903ae 0x60421782410c52 0x2fc090848105ba)) (q (w 0x67c0454049802e 0x5c24080bf0092 0x1260118592802f 0x13a02fc1d302c5) (w 0x74c364404f8be6 0x22e13e810880cb 0x1af2050c1210a55 0x9ac02a40a3800e)))) (q (q (q (w 0x2f6106822480ab 0x412060c41304c9 0x10b413740cf882a 0x4261bb852a820b) (w 0xdf2088c0f30701 0x1fc02e40f381e6 0x77c0c981dc80bb 0x75411d80aa8243)) (q (w 0xbb40a186a90bca 0xb4c31840ab8846 0x117a0a2c38f0287 0x3420abc4610402) (w 0x9dc07640118022 0x5860f885e881db 0x58e14d802b0159 0xa4a0b2c2770b59))) (q (q (w 0x5aa0b6c2950472 0xf4246416b847e 0x7a428580b1001a 0x5ec0e7811d0776) (w 0x66c1d6823b027a 0xf541a6806d0332 0x177407d400d81c6 0x77c115808f086a)) (q (w 0x105400483910996 0x1f426581208013 0x3ee1208444811f 0x1a42014c0c10051) (w 0x30620a83030562 0xefc17a83e50281 0x118412480c0823b 0xc0c13b82a5024a)))))))) (q (q (q (q (q (q (q (w 0x48614484fe8183 0x4f6123814b0425 0xcb20a0c60b0aed 0x139c14c414b854a) (w 0x117c23084070d02 0xacc11a417b882a 0x77c18b817a8303 0x6560598096830b)) (q (w 0x272073c0e70125 0x59c133409d816a 0xc0c3258405023a 0x117a08ec23108e2) (w 0x73c03e81f50d4a 0x105433686c1029a 0x19140a980fc82cf 0x2a408940fd8dde))) (q (q (w 0x68611b825e8153 0x14220abc1df02ad 0x5e408641bb859a 0x4ca0bcc19b0332) (w 0x97a081c0350206 0x47c21d41bd86d6 0x1f4156411f887e 0x9dc20a817b053a)) (q (w 0x71e23584a082f7 0x5ee152847502f5 0x72e2a1813f0a99 0x18409441c7838e) (w 0x764124840b0546 0x11ac33c85c70676 0x9dc20a842d04d2 0x1860bd81c70396)))) (q (q (q (w 0x11ac01441298142 0x4a40bdc54d0053 0x182c2b3413f827e 0xa60948029027e) (w 0xb6c28282230655 0x165c0e78475027a 0x4a413b82a5051e 0x28401485cf00fa)) (q (w 0x24047863c8053 0x10842e48473089a 0x11cc02c81df08be 0x262a18029082a) (w 0x282047c5190bcd 0x29c06040098012 0x29c084811c814f 0x2423885cf03c6))) (q (q (w 0x182004c4150052 0x502014c60b02f6 0x11cc02c800902ce 0x1532014c02904b6) (w 0x241468005020a 0x6b405440598052 0x11427c82130672 0xa8c05681b30056)) (q (w 0x34a015c277082a 0x4b424f80fd0952 0x22c015807d0126 0x13c1af80bb055e) (w 0xbe407481bf04aa 0xf40ef82d105d6 0xcf42a4844d0376 0x2d4004828d000a))))) (q (q (q (q (w 0x532015c0590052 0x51c2a3800d0812 0x1423981010292 0x1054226828d0056) (w 0x150c014800904ee 0xa3c1a68546801b 0x182c2dc82870a06 0x9dc15880090a9a)) (q (w 0x7d42e7807d054a 0x340168415024a 0x4e422c4009862e 0x1ec0b2400d83a6) (w 0xc5416b4029831e 0xe5400c80288057 0x10440038277054e 0xf82016c2c50053))) (q (q (w 0xb42a5403d82aa 0x11620b8202805b 0x13e17d83010189 0x3fa02cc4870295) (w 0x1860e98137025e 0x37203dc60b0afd 0x9dc14f828b0b56 0x24e153854a8117)) (q (w 0x3b2053c0af0a95 0x3cc2ea40a988ce 0x66403e808a815b 0x61203ec17501c6) (w 0x1f2045c00708de 0x29c049807d8822 0x2b42a580070a8e 0x29c00380930822)))) (q (q (q (w 0x2a407940ad8a96 0x1532054c0cf081a 0x2b4045854f0582 0x28a045c0930a96) (w 0x152c0148257062e 0x1c03e85608053 0xb7402782ca80fb 0x9dc03e86370d62)) (q (w 0x13c305854c809f 0x29c2a5808b0126 0x157c2de859c809f 0x107c24285630ad2) (w 0x1044016804f01e6 0x1c053808b0126 0x1c054402d8a96 0x24c053802d0052))) (q (q (w 0x24c01680950a96 0x20c0fc40078a96 0x152c1ea801a8053 0xbcc3104007800e) (w 0x18f42b2402d8766 0x1564043807b002e 0x1c04020404f800e 0x150c05a804f000e)) (q (w 0x10600b854c800f 0x48a003c60b000e 0x180c047404f85da 0xe1c0a8407b896e) (w 0x197415c81f70dca 0x6dc03d8065001a 0x4e4030407b8236 0x1aac13a406182ea)))))) (q (q (q (q (q (w 0x344252833707f6 0xecc177845280fb 0x23e0b785768117 0x1812049c0170ab5) (w 0x114005409588ea 0x29e05e82128147 0x2a62c080090ab5 0x4ea056c2b707f5)) (q (w 0x1732057c5cd0236 0x122a008c5e10022 0xf8c2e181750302 0x68c1ac867f02ba) (w 0x130425e84df0976 0x6a205ec09d092a 0x12b425884e109ae 0x198c2cd802301d6))) (q (q (w 0x4540e8865505d2 0x6841f140bd817a 0x1b140af40c18346 0x82426e83fb089e) (w 0x574301859b0182 0x34405980030002 0x5d4038813b01ce 0x130425e84df09d6)) (q (w 0x2f425b84a7092a 0x100427080ac8003 0x166c01180eb095a 0x5dc08a81d10cc6) (w 0x1962000c0010856 0x10a417783df04b2 0x17c006865d00c2 0x542001c001076a)))) (q (q (q (w 0x1841ef81f70436 0x10a422c83b50cba 0xc011c06503a6 0x1732000c001076a) (w 0x1c431e8677034a 0x1242cd400382ea 0x5dc0db81868093 0x12ec1ac80b680c3)) (q (w 0x2d404e8061097a 0xc000406580e2 0x20c00f85e6815b 0x19dc09d85cd00f6) (w 0x26200fc17500e2 0x7603885a3003a 0x7a03dc0930aa1 0xe4a00fc001015a))) (q (q (w 0x74c072805705c6 0xf202bc175001a 0x71402b403d84ba 0xed40118071076a) (w 0x2da000c001003e 0x18425e83bd047a 0x9740ae401f816a 0x12541ee83df0982)) (q (w 0x7c04e80610346 0x5741cb83d8803f 0x96427685070986 0x12ac253825d04aa) (w 0x442f0807d094a 0x12408686450356 0x5d400f807300d6 0x5c2b440118006))))) (q (q (q (q (w 0x7e054807b0012 0x8e04c800f0911 0xb24041807f016a 0x5d409c85cd007a) (w 0x4038801f0022 0x15cc00485528003 0x3c02e858a8023 0x2d40018061003a)) (q (w 0x292007c13b02ea 0xe4c04d82cf0076 0x2d407380230946 0x74c07284290cc6) (w 0x3c085805f001a 0x62c2a1400d80e2 0x153403885cd036a 0x42a4800d00f6))) (q (q (w 0x1504004854e8003 0x23a000c001001b 0x4146800f8306 0x1c40574001800e) (w 0x1522000c001003f 0x151406185bf00ca 0x5c2a183ff0276 0x242a780710dfe)) (q (w 0x600f80010a8e 0x153200fc3150cb5 0x6003800f0002 0x6c4057807f004d) (w 0x18f405a801d00c2 0x5d406580710006 0x42a080090a9e 0x150a000c007002a)))) (q (q (q (w 0x5403d4003802e 0x15340008002800f 0x3e05080018c16 0xc540ff83350545) (w 0x10142d5802502d6 0x90407d85b307fa 0x9dc1cc847f0442 0xc3c028401d8002)) (q (w 0xac05140238112 0x942012c27703e2 0xc5402583cd04a6 0x16ac089832903fa) (w 0x5a40be8013058a 0xc5413640278002 0xc402280bb0086 0x264005812b0a3e))) (q (q (w 0x9c03380790172 0x19ac012834f035e 0x3a401185470672 0x9dc0bf80b5013a) (w 0x540068241063a 0x7c10940278002 0xd1c012818d011a 0x96000841703de)) (q (w 0xc5400f80450669 0x16ac0b98012803f 0x8c2a38025003e 0x2ec05a809d01d2) (w 0x36428081d70a3e 0x3401380c301ae 0x7413b80150a92 0x3c2a680030002))))))) (q (q (q (q (q (q (w 0xc0e4854c8007 0x4e03c81608007 0x40cf80030a95 0x56000819e8007) (w 0x7618482ff014d 0x1b6200fc3af0121 0x8e0cd819701be 0x96043804f0155)) (q (w 0x25c0348021045d 0x2d404e85b700de 0x40094021810e 0x176c0b681fa8027) (w 0x134c24782730966 0x86c07b4027810e 0xbac3328631023e 0x1642a1804d05a2))) (q (q (w 0xc2a48423067a 0x352015c541001a 0x15242a0802b00b2 0xee15282608057) (w 0x47c33e869f0339 0x6ec16886650c62 0xc211833d009a 0xfdc15f403d8056)) (q (w 0x10e0e7835702c6 0x16341d78305017e 0x150c152854701c6 0x126001802b007a) (w 0x12540cc84d10051 0xd5c1c682b507ee 0x7440e9806306b6 0x1554071858d075e)))) (q (q (q (w 0xebc18280428053 0xa942a380e30b1a 0x12405880b50a86 0x34001802b0052) (w 0x6440b8800a8053 0xa3c0098503021e 0x105c01e8543054a 0x4e000802904ee)) (q (w 0x4c05a803b0a85 0x3400780290a82 0xa604f81328027 0x11c281402b810e) (w 0xc430b80550072 0x150c00e8029090e 0x21c2a485470156 0x1aea00ec1170006))) (q (q (w 0x1794176807503aa 0xa621180870192 0x9c26d838b0285 0xbc40158033006a) (w 0xc00e802d010e 0x1aba00ec013001e 0x38c266806d0d32 0x153c01784730a8e)) (q (w 0x3c043828d0a92 0x4a016c01d0026 0x5e2017c02d0042 0xec41f981890bd6) (w 0x38c036819b0332 0x7bc0d64031810e 0x77c185813d02ae 0x150c2a7841308ea))))) (q (q (q (q (w 0xbc01885470672 0xb400e80030026 0x8a001c001001e 0x202009c4b905ee) (w 0x27407480850262 0x1da00ec0b505f2 0x403c40238002 0xbe00081c0805b)) (q (w 0x14a002c0010009 0x54c25d40018002 0x70c24d403982b2 0x8c016800a8077) (w 0x3c00180048017 0x41c2a640058a86 0x940024023800a 0x15c2012c0150046))) (q (q (w 0xb6001856f034e 0x3242f2808b0199 0xfc41fa827104e6 0xa4c070813503a2) (w 0xa3401686af0b2a 0x3c01282ed010e 0xa201ec015000a 0x122c04882c70766)) (q (w 0xf4007820505da 0x962a18005004a 0xc2a2402980b2 0xa60148540807b) (w 0xa3c00581210031 0x9dc182804504fe 0xa42a4400b854a 0xc74003854c8033)))) (q (q (q (w 0x1e00c8025051a 0x9c26d82f30231 0xac0a28033006a 0x6401e808705e2) (w 0x36c2a5800f000e 0x92003c549004a 0x5c2b840198016 0x2c2bb40278006)) (q (w 0x3a00bc093002e 0x9401380070b22 0x9c00b8024804f 0x6600c856a802f) (w 0x38c17282a50075 0x9400383af00a2 0x89c001800f0032 0x154a00cc007002e))) (q (q (w 0x5c0038019044e 0x3bc00740178006 0xd0a00cc017000e 0x6404783d50222) (w 0xa3420c8007001e 0x3d2013c003002e 0x85c19f834507ee 0xf740ac82f30026)) (q (w 0x9418e83df0b5e 0x4e00b82f1000e 0xf54228811100b5 0x21c0078019011e) (w 0x106400b828d000e 0xe2200cc003004e 0x642d7801305e6 0xbc401381d303a2)))))) (q (q (q (q (w 0xa34016800f010e 0x4e0038419002e 0x49a00cc007044e 0x7c048856b0222) (w 0x1c007841907aa 0x640018013002e 0x153c003c0150a96 0x3c41fb82c88027)) (q (w 0x1c1c280f90bfa 0x660dc8426802f 0xaec01781e105f1 0x34248851f08e6) (w 0x7242a68007001e 0x150c2a480130012 0x3400d854a801b 0xeb43268546801b))) (q (q (w 0xc2c04a81df0326 0x4c001800f0a8a 0x42006c549001a 0xf72008c0070006) (w 0xe41de84e9037a 0x1c1c2815302b6 0x742af4013801e 0x3c0018005001a)) (q (w 0x3c01b81948007 0x43419083f88037 0xe140ac81530026 0x4e0078007001a) (w 0xf8c081836b03d9 0x6c00b8013046e 0x8401880190027 0x8c0068003070a)))) (q (q (w 0x1c0078005010e 0x5e2002c0410007 0xec406381f5063e 0x15e4071864d0cea) (w 0x157415283050016 0x1c0088003001a 0x410a400b801e 0x56c12981e90a42)) (q (w 0xeb401f83dd029e 0x2423a809503be 0x441c280bf0016 0x3c0028003001a) (w 0x21c01880128003 0x400c8003063a 0x14006803d070a 0xa8007001e))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2742652 : (runProg 5 (evenMask 217) (s2742652,get4 s2742652 0) p2742652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u14 := (R (R (R Z3949 u36 36) u78 78) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1810,(R u121 Z2937 121),(R u1 Z3 1)⟩,⟨(R u12 Z516 12),(R u106 Z2145 106),(R u96 Z3306 96),(R u12 Z516 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2413,Z3811,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2699 u100 100),Z4167,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1913 37),Z3105,(R u1 Z92 1)⟩,⟨(R u14 Z684 14),Z2221,Z3384,(R u14 Z684 14)⟩,⟨(R u85 Z1106 85),Z2439,Z3908,(R u85 Z1106 85)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z2794,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u101 Z1986 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z326 u5 5) u15 15)⟩,⟨(R u96 Z823 96),(R u101 Z2316 101),Z3546,(R u96 Z823 96)⟩,⟨(R u85 Z1156 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z4104 u36 36) u100 100),(R u85 Z1156 85)⟩,⟨(R u96 Z1527 96),Z2838,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2034 u36 36),Z3261,(R u65 Z446 65)⟩,⟨(R u27 Z944 27),(R u106 Z2372 106),Z3670,(R u27 Z944 27)⟩,⟨(R u96 Z1213 96),Z2636,Z4134,(R u96 Z1213 96)⟩,⟨(R u79 Z1599 79),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1875 37),(R u121 Z2941 121),(R u65 Z25 65)⟩,⟨(R u27 Z528 27),(R (R u106 Z2167 106) u122 122),Z3317,(R u27 Z528 27)⟩,⟨(R u21 Z1046 21),(R u79 Z2417 79),Z3818,(R u21 Z1046 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2766,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1936 101),(R u57 Z3117 57),(R u65 Z118 65)⟩,⟨(R u79 Z771 79),Z2255,Z3495,(R u79 Z771 79)⟩,⟨(R u85 Z1111 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4017,(R u85 Z1111 85)⟩,⟨(R u21 Z1456 21),Z2799,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z336,(R u101 Z1996 101),(R Z3209 u122 122),Z336⟩,⟨Z897,(R u14 Z2333 14),Z3613,Z897⟩,⟨(R u85 Z1168 85),(R Z2588 u122 122),(R (R Z4110 u36 36) u100 100),(R u85 Z1168 85)⟩,⟨(R u96 Z1539 96),Z2849,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z2052,Z3293,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u27 Z956 27),Z2385,Z3694,(R u27 Z956 27)⟩,⟨(R u96 Z1222 96),Z2644,Z4140,(R u96 Z1222 96)⟩,⟨(R u96 Z1656 96),Z2909,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1895 101),(R u121 Z3028 121),(R u1 Z43 1)⟩,⟨(R u12 Z567 12),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322,(R u12 Z567 12)⟩,⟨(R u85 Z1066 85),(R u79 Z2424 79),Z3824,(R u85 Z1066 85)⟩,⟨(R Z1339 u122 122),Z2771,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z141,(R u101 Z1941 101),(R u121 Z3138 121),Z141⟩,⟨Z777,(R u37 Z2278 37),Z3505,Z777⟩,⟨(R u21 Z1131 21),Z2486,Z4027,(R u21 Z1131 21)⟩,⟨(R u85 Z1490 85),Z2813,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z401,Z2009,Z3231,Z401⟩,⟨(R Z906 u17 17),(R u14 Z2345 14),Z3644,(R Z906 u17 17)⟩,⟨Z1188,Z2594,Z4124,Z1188⟩,⟨(R u27 Z1566 27),(R Z2855 u117 117),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u57 Z2076 57),Z3298,(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z983 u81 81) u91 91),Z2394,Z3704,(R (R Z983 u81 81) u91 91)⟩,⟨Z1231,Z2675,Z4146,Z1231⟩,⟨(R u106 Z1758 106),(R u57 Z2924 57),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1907 37),Z3052,(R u65 Z70 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2217,Z3328,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),(R u79 Z2428 79),Z3868,(R u21 Z1080 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2790,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z164 u36 36),(R u37 Z1969 37),Z3158,(R Z164 u36 36)⟩,⟨(R u12 Z795 12),(R u37 Z2290 37),Z3522,(R u12 Z795 12)⟩,⟨(R u21 Z1142 21),(R u121 Z2516 121),Z4040,(R u21 Z1142 21)⟩,⟨(R u14 Z1510 14),(R Z2829 u53 53),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u1 Z414 1),Z2025,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z414 1)⟩,⟨Z929,(R u106 Z2361 106),Z3663,Z929⟩,⟨Z1195,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4130,Z1195⟩,⟨(R u96 Z1583 96),Z2869,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u106 Z505 106),(R u121 (R u106 Z2096 106) 121),Z3302,(R u106 Z505 106)⟩,⟨Z995,(R Z2408 u15 15),Z3765,Z995⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2682,Z4153,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1787 u33 33) u36 36),(R u57 Z2928 57),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1811,(R u121 Z2938 121),(R u1 Z5 1)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u106 Z2154 106),(R u96 Z3308 96),(R u27 (R u12 Z520 12) 27)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2414,Z3813,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1288,Z2753,Z1288,Z1288⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1932 101),(R u57 Z3106 57),(R u1 Z102 1)⟩,⟨(R u14 Z689 14),Z2222,Z3445,(R u14 Z689 14)⟩,⟨(R u85 Z1107 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911,(R u85 Z1107 85)⟩,⟨(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2796,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u92 (R (R Z1444 u76 76) u91 91) 92)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1987 101),(R Z3205 u122 122),(R u79 Z331 79)⟩,⟨Z883,Z2325,Z3547,Z883⟩,⟨(R u85 Z1158 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4105 u36 36) u100 100),(R u85 Z1158 85)⟩,⟨(R u96 Z1530 96),Z2840,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2045,Z3262,(R u65 Z449 65)⟩,⟨(R u27 Z945 27),(R Z2379 u78 78),Z3689,(R u27 Z945 27)⟩,⟨(R u96 Z1216 96),Z2641,Z4137,(R u96 Z1216 96)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u121 Z2945 121) u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u27 Z532 27),(R (R u106 Z2168 106) u122 122),Z3318,(R u27 Z532 27)⟩,⟨(R u21 Z1050 21),(R u79 Z2418 79),Z3820,(R u21 Z1050 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2767,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1937 101),(R u57 Z3118 57),(R u65 Z127 65)⟩,⟨(R u79 Z774 79),(R u106 Z2261 106),Z3496,(R u79 Z774 79)⟩,⟨(R u85 Z1112 85),Z2482,(R (R Z4022 u36 36) u100 100),(R u85 Z1112 85)⟩,⟨(R u21 Z1462 21),(R Z2802 u117 117),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1997 101),(R Z3210 u122 122),(R u79 Z346 79)⟩,⟨Z898,(R u14 Z2339 14),Z3632,Z898⟩,⟨(R u85 Z1170 85),(R Z2589 u122 122),(R (R Z4111 u36 36) u100 100),(R u85 Z1170 85)⟩,⟨(R u96 Z1541 96),Z2850,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u12 Z462 12),Z2057,(R u96 Z3294 96),(R u12 Z462 12)⟩,⟨(R Z959 u17 17),Z2387,Z3696,(R Z959 u17 17)⟩,⟨(R u96 Z1223 96),Z2645,Z4141,(R u96 Z1223 96)⟩,⟨Z1712,Z2910,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3036 121),(R u1 Z44 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2425,Z3825,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u27 Z1358 27),(R Z2776 u53 53),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u12 Z149 12),(R u37 Z1959 37),(R u121 Z3143 121),(R u12 Z149 12)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 Z2281 37),Z3517,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1133 21),Z2487,Z4030,(R u21 Z1133 21)⟩,⟨(R u85 Z1493 85),Z2814,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z403,Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),Z403⟩,⟨(R Z908 u17 17),(R u14 Z2349 14),Z3645,(R Z908 u17 17)⟩,⟨Z1189,Z2613,Z4125,Z1189⟩,⟨(R u27 Z1571 27),(R Z2856 u117 117),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R u12 Z473 12),(R u57 Z2080 57),(R u96 Z3299 96),(R u12 Z473 12)⟩,⟨Z989,Z2399,Z3706,Z989⟩,⟨Z1235,Z2677,Z4147,Z1235⟩,⟨(R (R Z1761 u97 97) u100 100),(R u57 Z2925 57),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1908 37),(R u92 Z3087 92),(R u65 Z71 65)⟩,⟨(R (R Z644 u5 5) u15 15),Z2218,Z3351,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1081 21),Z2429,Z3900,(R u21 Z1081 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2791,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u14 Z262 14),(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u14 Z262 14)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z2291 37),Z3524,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u21 Z1143 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4043,(R u21 Z1143 21)⟩,⟨(R u14 Z1517 14),(R Z2830 u53 53),(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R u65 Z434 65),Z2026,Z3258,(R u65 Z434 65)⟩,⟨(R Z930 u81 81),(R u106 Z2366 106),Z3665,(R Z930 u81 81)⟩,⟨Z1201,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4131,Z1201⟩,⟨(R u96 (R u79 Z1587 79) 96),Z2875,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u121 (R u106 Z2100 106) 121),(R u96 Z3303 96),(R (R Z506 u76 76) u78 78)⟩,⟨Z1001,Z2409,Z3767,Z1001⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2684,Z4163,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1813 u97 97) u100 100),(R u121 Z2939 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z521 12),(R (R u106 Z2164 106) u122 122),(R u96 Z3309 96),(R u12 Z521 12)⟩,⟨(R u92 Z1017 92),(R u79 Z2415 79),Z3816,(R u92 Z1017 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2764,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1933 101),(R u57 Z3111 57),(R u1 Z103 1)⟩,⟨(R (R u14 Z693 14) u142 142),(R u106 Z2250 106),Z3488,(R (R u14 Z693 14) u142 142)⟩,⟨(R u85 Z1109 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3914,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z2797,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1988 101),(R Z3206 u122 122),(R u79 Z334 79)⟩,⟨Z894,Z2329,Z3551,Z894⟩,⟨(R u85 Z1159 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z4106 u36 36) u100 100),(R u85 Z1159 85)⟩,⟨Z1533,Z2841,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z450 65),Z2046,Z3263,(R u65 Z450 65)⟩,⟨(R u27 Z953 27),Z2382,Z3690,(R u27 Z953 27)⟩,⟨(R u96 Z1217 96),Z2642,Z4138,(R u96 Z1217 96)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z2906,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1889 101),(R u121 Z3026 121),(R u1 Z37 1)⟩,⟨(R u79 Z551 79),Z2170,Z3319,(R u79 Z551 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2420,Z3821,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1319,Z2768,Z1319,Z1319⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1939 101),(R u121 Z3132 121),(R u65 Z129 65)⟩,⟨(R u79 Z775 79),(R (R Z2274 u76 76) u100 100),Z3500,(R u79 Z775 79)⟩,⟨Z1129,Z2484,Z4024,Z1129⟩,⟨(R u85 Z1475 85),Z2806,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z353,(R u101 Z1998 101),Z3211,Z353⟩,⟨Z899,Z2343,Z3633,Z899⟩,⟨(R u85 Z1171 85),(R Z2591 u122 122),(R (R Z4112 u36 36) u100 100),(R u85 Z1171 85)⟩,⟨Z1544,Z2851,Z1544,Z1544⟩⟩,⟨⟨(R u14 Z465 14),(R Z2058 u100 100),Z3296,(R u14 Z465 14)⟩,⟨Z969,Z2388,Z3697,Z969⟩,⟨(R u96 Z1226 96),Z2646,Z4144,(R u96 Z1226 96)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),Z2911,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1905,(R u121 Z3037 121),(R u65 Z62 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),(R u79 Z2426 79),Z3854,(R u21 Z1077 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2777 u53 53),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z1960 37),(R u121 Z3144 121),(R u12 Z155 12)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 Z2284 37),Z3519,(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),Z4033,(R u21 Z1140 21)⟩,⟨Z1500,Z2815,Z1500,Z1500⟩⟩,⟨⟨Z404,Z2019,(R (R (R Z3233 u59 59) u64 64) u191 191),Z404⟩,⟨Z925,(R u106 Z2356 106),Z3651,Z925⟩,⟨Z1192,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4126,Z1192⟩,⟨(R (R Z1577 u15 15) u32 32),Z2859,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z2086 u33 33) u42 42),(R u96 Z3300 96),(R u14 Z476 14)⟩,⟨Z990,(R Z2404 u15 15),Z3752,Z990⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2678,Z4150,(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1765,(R u57 Z2926 57),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u37 Z1910 37),(R u92 Z3098 92),(R u1 Z90 1)⟩,⟨(R (R Z669 u69 69) u78 78),Z2219,Z3352,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1083 21),Z2435,Z3901,(R u21 Z1083 21)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2792,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1972 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z270 u5 5)⟩,⟨(R u79 Z812 79),(R u101 Z2304 101),Z3525,(R u79 Z812 79)⟩,⟨(R u21 Z1144 21),Z2541,Z4046,(R u21 Z1144 21)⟩,⟨(R u14 Z1519 14),(R Z2832 u53 53),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u65 Z440 65),Z2031,Z3259,(R u65 Z440 65)⟩,⟨Z936,(R u106 Z2367 106),Z3666,Z936⟩,⟨(R Z1203 u32 32),Z2626,Z4132,(R Z1203 u32 32)⟩,⟨(R u96 Z1588 96),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨Z512,(R u121 Z2102 121),Z3304,Z512⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2411,Z3774,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),(R Z2696 u100 100),Z4164,(R u121 Z1268 121)⟩,⟨Z1808,(R u121 Z2935 121),Z1808,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1814 u97 97) u100 100),(R u121 Z2940 121),(R u65 Z19 65)⟩,⟨(R u27 (R u12 Z522 12) 27),(R (R u106 Z2166 106) u122 122),(R u96 Z3310 96),(R u27 (R u12 Z522 12) 27)⟩,⟨Z1038,Z2416,Z3817,Z1038⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2765,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1934 101),(R u57 Z3112 57),(R u65 Z117 65)⟩,⟨(R u79 Z756 79),(R u106 Z2252 106),Z3491,(R u79 Z756 79)⟩,⟨(R u85 Z1110 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917,(R u85 Z1110 85)⟩,⟨(R u21 Z1452 21),Z2798,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1995 101),(R Z3207 u122 122),(R u79 Z335 79)⟩,⟨Z896,Z2332,Z3610,Z896⟩,⟨(R u85 Z1166 85),Z2586,(R (R Z4107 u36 36) u100 100),(R u85 Z1166 85)⟩,⟨(R u96 Z1537 96),Z2842,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z459,Z2051,Z3291,Z459⟩,⟨(R u27 Z954 27),Z2383,Z3691,(R u27 Z954 27)⟩,⟨(R u96 Z1219 96),Z2643,Z4139,(R u96 Z1219 96)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z2907,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1891 101),(R u121 Z3027 121),(R u1 Z38 1)⟩,⟨(R u79 Z556 79),Z2188,Z3321,(R u79 Z556 79)⟩,⟨(R u85 Z1062 85),(R u79 Z2421 79),Z3823,(R u85 Z1062 85)⟩,⟨(R u92 Z1328 92),Z2770,(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1940 101),(R u121 Z3137 121),(R u65 Z130 65)⟩,⟨(R u79 Z776 79),Z2276,Z3503,(R u79 Z776 79)⟩,⟨(R u21 Z1130 21),Z2485,Z4026,(R u21 Z1130 21)⟩,⟨(R u85 Z1478 85),Z2811,(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨(R Z375 u136 136),(R u101 Z2000 101),Z3226,(R Z375 u136 136)⟩,⟨Z903,(R u14 Z2344 14),Z3641,Z903⟩,⟨Z1182,(R Z2592 u122 122),(R (R Z4113 u36 36) u100 100),Z1182⟩,⟨Z1553,Z2852,Z1553,Z1553⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z2060 u100 100),(R u96 Z3297 96),(R u14 (R u12 Z470 12) 14)⟩,⟨Z981,Z2390,Z3703,Z981⟩,⟨(R u96 Z1228 96),Z2674,Z4145,(R u96 Z1228 96)⟩,⟨(R u106 Z1755 106),(R u57 Z2923 57),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1906 37),(R u121 Z3039 121),(R u65 Z69 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R u79 Z2427 79),Z3866,(R u21 Z1078 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2778 u53 53),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u12 Z158 12),(R u37 Z1961 37),(R Z3155 u117 117),(R u12 Z158 12)⟩,⟨(R u14 Z792 14),(R u37 Z2287 37),Z3521,(R u14 Z792 14)⟩,⟨(R u21 Z1141 21),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4038 u36 36) u100 100),(R u21 Z1141 21)⟩,⟨(R u14 Z1506 14),Z2824,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨(R u1 Z408 1),Z2020,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z408 1)⟩,⟨Z927,Z2358,Z3661,Z927⟩,⟨Z1194,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4129,Z1194⟩,⟨(R u96 (R u79 Z1582 79) 96),Z2862,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩⟩,⟨⟨(R u106 Z495 106),(R u121 (R u106 Z2093 106) 121),Z3301,(R u106 Z495 106)⟩,⟨Z992,(R Z2406 u15 15),Z3756,Z992⟩,⟨(R u57 Z1242 57),Z2680,Z4152,(R u57 Z1242 57)⟩,⟨Z1785,(R u57 Z2927 57),Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u37 Z1911 37),(R Z3099 u122 122),(R u1 Z91 1)⟩,⟨(R u14 Z683 14),Z2220,Z3373,(R u14 Z683 14)⟩,⟨(R u21 Z1085 21),Z2437,(R (R Z3906 u36 36) u100 100),(R u21 Z1085 21)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2793,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 Z1985 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z298 u69 69) u78 78)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z2310 101),Z3545,(R u96 (R u79 Z813 79) 96)⟩,⟨(R Z1154 u151 151),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4049,(R Z1154 u151 151)⟩,⟨(R u14 Z1520 14),Z2837,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2033 u36 36),Z3260,(R u65 Z443 65)⟩,⟨(R u27 Z941 27),Z2369,Z3668,(R u27 Z941 27)⟩,⟨(R Z1206 u32 32),Z2630,Z4133,(R Z1206 u32 32)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R u121 Z2106 121),(R u96 Z3305 96),(R u27 (R u12 Z515 12) 27)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u79 Z2412 79),Z3810,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),(R Z2697 u100 100),Z4165,(R u121 Z1271 121)⟩,⟨Z1809,(R u121 Z2936 121),Z1809,Z1809⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2742652 ok2742652)
