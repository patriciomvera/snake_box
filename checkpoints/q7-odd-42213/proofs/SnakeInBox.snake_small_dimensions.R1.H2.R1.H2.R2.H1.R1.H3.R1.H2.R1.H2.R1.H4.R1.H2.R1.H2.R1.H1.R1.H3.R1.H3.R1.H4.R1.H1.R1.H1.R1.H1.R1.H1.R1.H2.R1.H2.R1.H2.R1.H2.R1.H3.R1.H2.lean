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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044892) (lf 57349) (lf 57349)) (lf 7315267629) (lf 6510223377) (lf 140203773255855)) (node (node (lf 79174032212100) (lf 16643981379) (lf 79174032212100) (lf 79174032212100)) (lf 12550840499) (lf 8255168603) (lf 8523833403)) (node (lf 14429642887) (lf 1432213954964701230) (lf 53332488618016) (lf 3260675)) (node (lf 125906229502117) (lf 876621) (lf 136904835915945) (lf 3342667))) (node (node (node (lf 2483101701) (lf 15436374118) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 5839151123) (lf 141303419363565)) (node (node (lf 13892968591) (lf 126458870415456) (lf 13892968591) (lf 13892968591)) (lf 846776247694688404) (lf 68725987057693) (lf 141304224653533)) (node (lf 119859250946194) (lf 1153025970829394080) (lf 1859683) (lf 3277083)) (node (lf 127005338443943) (lf 5436448837) (lf 1925347) (lf 3162467))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 120960776290452) (lf 811059)) (node (node (lf 5570207763) (lf 131956831289446) (lf 5570207763) (lf 5570207763)) (lf 8254890043) (lf 69825498701911) (lf 9445881521099734106334)) (node (lf 999903581216882830) (lf 13758931077) (lf 128108474179749) (lf 3309867)) (node (lf 128104984289447) (lf 15906480269) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318390276241) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 3557007381) (lf 139654620758136) (lf 3557007381) (lf 3557007381)) (lf 68723570810925) (lf 140202699612375) (lf 141304224751857)) (node (lf 1368227) (lf 127008023044231) (lf 60480052314150) (lf 3277119)) (node (lf 876603) (lf 14966972615) (lf 69826572574767) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 11274616867) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 132506252353743) (lf 9372026984762365821102)) (node (node (lf 9887797121271134789636) (lf 17046683715) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 16846135515) (lf 16980598971)) (node (lf 2214780937) (lf 17114325167) (lf 123709890961617) (lf 3178765)) (node (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 136905372803241) (lf 3227987))) (node (node (node (lf 4630814725) (lf 16644333688) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 1794259) (lf 132507057660081)) (node (node (lf 44533509529617) (lf 136354475212896) (lf 44533509529617) (lf 44533509529617)) (lf 4161159206) (lf 15101305051) (lf 1153060609606779068)) (node (lf 51129505521685) (lf 680003) (lf 8634112179769926238370) (lf 3178789)) (node (lf 1384489) (lf 7315497029) (lf 62129722662989) (lf 3178861))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 62125695672361) (lf 1761367) (lf 2023651)) (node (node (lf 10403094675) (lf 16107044971) (lf 10403094675) (lf 10403094675)) (lf 4501284810151336230938) (lf 12913153249393756520526) (lf 9445881518900173848766)) (node (lf 53328528777233) (lf 1630279) (lf 1044961022799544484) (lf 3244337)) (node (lf 11342749833) (lf 6376005711) (lf 139104127590605) (lf 9663905808))) (node (node (node (lf 73735) (lf 15033172035) (lf 73735) (lf 73735)) (lf 132503030833297) (lf 9076798001593970114710) (lf 1144050661371723990)) (node (lf 12147925139) (lf 11658900734477227884572) (lf 14967038159) (lf 17249050865)) (node (lf 29140078370853) (lf 5436399685) (lf 131407143297191) (lf 3293509)) (node (lf 1532077) (lf 16040714383) (lf 110620845065368920025317422) (lf 286748)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 123709085556881) (lf 62129856946225)) (node (node (lf 112161729912964) (lf 126458199326806) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012692) (lf 14698569883) (lf 9372081034554964132026)) (node (lf 2147663880) (lf 1564861) (lf 141302345441489) (lf 3211535)) (node (lf 56628003282983) (lf 1925325) (lf 1117024664621449384) (lf 3195229))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 14832836819) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 15301697636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482921) (lf 16980386013) (lf 69827243663455)) (node (lf 12819112087) (lf 1728707) (lf 55531981545509) (lf 3211559)) (node (lf 26940786647049) (lf 14832771277) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 11216124826914660876304) (lf 51682885648454) (lf 2056403)) (node (node (lf 12013756563) (lf 16912449643) (lf 12013756563) (lf 12013756563)) (lf 12550824091) (lf 140202833862875) (lf 141304359002337)) (node (lf 15100813457) (lf 5839052807) (lf 61029808365639) (lf 3178813)) (node (lf 15637749897) (lf 5302181903) (lf 8855504637150434525356) (lf 9664225296))) (node (node (node (lf 73733) (lf 15435874371) (lf 73733) (lf 73733)) (lf 16174686353) (lf 16711950553) (lf 17249018089)) (node (lf 188435) (lf 139100906021045) (lf 1843297) (lf 17249018081)) (node (lf 55528088969221) (lf 5369282628) (lf 9076843046387410583718) (lf 3227975)) (node (lf 1925295) (lf 7583965263) (lf 132507192058063) (lf 548892)))) (node (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 1008921229322190992) (lf 62129789829168)) (node (node (lf 11745239183) (lf 136353804124246) (lf 11745239183) (lf 11745239183)) (lf 12148170901) (lf 53332555816989) (lf 68727664902236)) (node (lf 1270064576834273307) (lf 12819243169) (lf 9445746397716005191840) (lf 3227925)) (node (lf 3154436103) (lf 1794243) (lf 876643) (lf 3211615))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 14832836757) (lf 1007715)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 16644473000) (lf 1826911) (lf 69827176546398)) (node (lf 999887088542466190) (lf 5167947781) (lf 55531914428452) (lf 3162411)) (node (lf 26391030824968) (lf 15906480325) (lf 110016824881924623630434348) (lf 3244399))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 11879702673) (lf 122610110881991) (lf 1728691)) (node (node (lf 1946329107) (lf 136355548954736) (lf 1946329107) (lf 1946329107)) (lf 33539064504349) (lf 15101321431) (lf 17249067257)) (node (lf 319523) (lf 98531217821735768159698950) (lf 60480052543558) (lf 3309885)) (node (lf 876589) (lf 14027448519) (lf 69826572574823) (lf 125353990062096))) (node (node (node (lf 2751602697) (lf 1597547) (lf 2751602697) (lf 2751602697)) (lf 3959857203) (lf 6241869907) (lf 8523849851)) (node (lf 712727) (lf 139100905971885) (lf 53332555735073) (lf 3187075)) (node (lf 88255274414894044026257412) (lf 5369266184) (lf 136904835916005) (lf 3195211)) (node (lf 1417261) (lf 7583965261) (lf 132507191861423) (lf 15301640220))))) (node (node (node (node (node (lf 155653) (lf 16643981340) (lf 155653) (lf 155653)) (lf 4094009381) (lf 7583965201) (lf 9372026984762366017742)) (node (node (lf 92368171745412) (lf 16644595832) (lf 92368171745412) (lf 92368171745412)) (lf 12148170899) (lf 6376087579) (lf 8255135803)) (node (lf 117657878806662) (lf 1564859) (lf 123710025212121) (lf 3293443)) (node (lf 125906229436549) (lf 745551) (lf 136905372803301) (lf 3178833))) (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 6107586579) (lf 132507192107217)) (node (node (lf 927837190414786694) (lf 15033262176) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228276247) (lf 68725718491165) (lf 139104127525053)) (node (lf 18143888236565) (lf 1597507) (lf 6913040483) (lf 3326235)) (node (lf 127004935774343) (lf 6241787981) (lf 2056427) (lf 3195235))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 118761350267028) (lf 679987)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 4228341811) (lf 69825498701903) (lf 9445881521099734106302)) (node (lf 1318945) (lf 125907840311429) (lf 130307497435301) (lf 3326251)) (node (lf 15637749927) (lf 8707854109071898083468) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 3556941829) (lf 139654889193596) (lf 3556941829) (lf 3556941829)) (lf 68723570810909) (lf 14967070935) (lf 141304224751841)) (node (lf 1466531) (lf 963883583311200390) (lf 131407277777095) (lf 3350935)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 69826438291535) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 11275624488) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 123709085573265) (lf 9372022478413690945710)) (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (lf 29140480991253) (lf 14832853147) (lf 17114816731)) (node (lf 2214764553) (lf 2089151) (lf 141302345474265) (lf 3195149)) (node (lf 8412526040113556504708) (lf 1695949) (lf 1080992019110461608) (lf 3277139))) (node (node (node (lf 2508919334607006007301) (lf 16912449571) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4228243471) (lf 1728659) (lf 132506789224625)) (node (node (lf 2951623176328392572936) (lf 138553498501216) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4161159190) (lf 139103322218715) (lf 1139548160517701820)) (node (lf 51131384602653) (lf 811075) (lf 1876069) (lf 3195173)) (node (lf 26940786663461) (lf 7315628109) (lf 62129722662957) (lf 3195245))) (node (node (node (lf 4764917767) (lf 139649252048936) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 52232641470535) (lf 2023635)) (node (node (lf 12013707411) (lf 16108052592) (lf 12013707411) (lf 12013707411)) (lf 12819341499) (lf 12913288357932669026382) (lf 9408965512754617893054)) (node (lf 6509830161) (lf 5839118407) (lf 1062975421309026468) (lf 3260721)) (node (lf 15637749925) (lf 7449747535) (lf 139104127590573) (lf 10939924496))) (node (node (node (lf 2751537159) (lf 15033983072) (lf 2751537159) (lf 2751537159)) (lf 11879653521) (lf 15101272279) (lf 2039929)) (node (lf 12147925125) (lf 11658900734476825231388) (lf 17114587351) (lf 17249050849)) (node (lf 55528357437477) (lf 4765294601) (lf 9076870068535266394310) (lf 3342661)) (node (lf 1925293) (lf 8781650092566125265038) (lf 110621361578709332567638062) (lf 1335324)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 132505178579089) (lf 62129856716849)) (node (node (lf 1216014781417381894) (lf 14362173526) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 29140413874196) (lf 9224371956933029675162) (lf 2072701)) (node (lf 2147647496) (lf 1564849) (lf 123709622460577) (lf 3244303)) (node (lf 2751782919) (lf 1695939) (lf 1925227) (lf 3277149))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 14564352197) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 15772450916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2039989) (lf 139103322218701) (lf 69827243663423)) (node (lf 14966595727) (lf 1859779) (lf 59930162274341) (lf 3227943)) (node (lf 26391030841380) (lf 15906513101) (lf 68726792429645) (lf 3342701))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 51682885648406) (lf 2056371)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 15101321435) (lf 17249067261)) (node (lf 1843361) (lf 6912794631) (lf 61029808365607) (lf 3195197)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 9298240007368015970476) (lf 13087408144))) (node (node (node (lf 2751537157) (lf 15436636262) (lf 2751537157) (lf 2751537157)) (lf 8855234388183685070992) (lf 136354476007638) (lf 16712016089)) (node (lf 5838659603) (lf 12685058221) (lf 53332690051153) (lf 17248952545)) (node (lf 55528894341157) (lf 43985163288584) (lf 9076870068535266164902) (lf 3293511)) (node (lf 1532067) (lf 62128917192783) (lf 132507192058031) (lf 1597468)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 1080978823360118928) (lf 508967238280806448)) (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 12685058213) (lf 68725718605853) (lf 68727664902204)) (node (lf 1270064576834265106) (lf 1548465) (lf 9445746397716005126304) (lf 3277077)) (node (lf 6912598055) (lf 1925339) (lf 1007723) (lf 3244383))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 14564237461) (lf 1007699)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 53332690034775) (lf 69827176546366)) (node (lf 999903581619568790) (lf 6778560517) (lf 59380406452260) (lf 3195179)) (node (lf 11342766245) (lf 13758931085) (lf 110016824868412175078228012) (lf 3260783))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 16174686383) (lf 119311441649815) (lf 1126035161941164210)) (node (node (lf 3556941843) (lf 138554572243056) (lf 3556941843) (lf 3556941843)) (lf 68723570860085) (lf 140202833862863) (lf 141304358904033)) (node (lf 417827) (lf 127008023109831) (lf 60480052543526) (lf 3326269)) (node (lf 385059) (lf 14966989007) (lf 62129856897103) (lf 126453501706256))) (node (node (node (lf 335881) (lf 1925315) (lf 335881) (lf 335881)) (lf 3557187603) (lf 8255152219) (lf 8389615707)) (node (lf 5838659603) (lf 1564735) (lf 53332622934096) (lf 3195139)) (node (lf 125905692598437) (lf 647245) (lf 128108608659625) (lf 3244363)) (node (lf 3288703013) (lf 5436448785) (lf 140203773452495) (lf 15435874332))))) (node (node (node (node (node (lf 155655) (lf 16912449564) (lf 155655) (lf 155655)) (lf 7315234853) (lf 62128917192721) (lf 9372026984762366017710)) (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 4501428942933745877018) (lf 17114833147)) (node (lf 2214780949) (lf 17114325179) (lf 123710025212065) (lf 3326211)) (node (lf 6641602578041397330052) (lf 876623) (lf 132506789388457) (lf 3211601))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 12470404365078690807826) (lf 132507192107185)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 3422871575) (lf 12839366271999406604316) (lf 1153060609606910172)) (node (lf 33537319477275) (lf 565315) (lf 106993846205060452603936802) (lf 3211553)) (node (lf 127005338427527) (lf 7315529805) (lf 1941613) (lf 3228003))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 120960373522580) (lf 67076786634802)) (node (node (lf 3025491222364862709779) (lf 138553901154406) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228341787) (lf 69825364451415) (lf 9445881521099733975230)) (node (lf 2214830097) (lf 15369543813) (lf 1062977070778040516) (lf 3178801)) (node (lf 11879653541) (lf 1695823) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 11879686289) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 29139004465157) (lf 68723570745373) (lf 17114587355) (lf 17249050873)) (node (lf 1859747) (lf 1035941177349128326) (lf 128108608413863) (lf 3178821)) (node (lf 1433773) (lf 13893165199) (lf 69826438291503) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 12080021539) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 132505178595473) (lf 1974385)) (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 16846151899) (lf 17114816699)) (node (lf 2147663892) (lf 17114325179) (lf 141302345474257) (lf 3244301)) (node (lf 1368103) (lf 1679555) (lf 1117020816129425576) (lf 3342675))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 14698602707) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3355754518) (lf 16980353243) (lf 1153060608667254972)) (node (lf 51129237020685) (lf 1614019) (lf 59930162520133) (lf 3227941)) (node (lf 22542605918217) (lf 6241755149) (lf 68727060930637) (lf 3244397))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 52232641470487) (lf 2023603)) (node (node (lf 10403111059) (lf 16643981419) (lf 10403111059) (lf 10403111059)) (lf 12685107379) (lf 12913288357382577635406) (lf 141304359002361)) (node (lf 1297089471455658000) (lf 6912860231) (lf 1062977070777794724) (lf 3309873)) (node (lf 128104447385737) (lf 6375989319) (lf 130307497500845) (lf 92368640737296))) (node (node (node (lf 1140924421) (lf 15301640259) (lf 1140924421) (lf 1140924421)) (lf 16174686377) (lf 16711885015) (lf 16712130793)) (node (lf 98966046916740) (lf 12685107381) (lf 17114587343) (lf 141303956250849)) (node (lf 29139809902597) (lf 5436399625) (lf 9076870068535266394278) (lf 3162439)) (node (lf 1433763) (lf 1712209) (lf 110621361574202983892762670) (lf 11274616860)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 1216014783430647814) (lf 15772336214) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 270245118056103956) (lf 1810525) (lf 68727732019293)) (node (lf 50031738724379) (lf 1564833) (lf 9445746397716005191888) (lf 3178773)) (node (lf 6912548903) (lf 1794255) (lf 893035) (lf 3293533))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 14832787653) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 131956697071716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711590057) (lf 16980353229) (lf 69827243532351)) (node (lf 14966513807) (lf 1613893) (lf 59380406698052) (lf 3309863)) (node (lf 22542538801160) (lf 14027432077) (lf 68726792429613) (lf 3162479))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 47834259308566) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 123710025162959) (lf 141304358969585)) (node (lf 15100813457) (lf 56630687948871) (lf 56631493189671) (lf 3244349)) (node (lf 385069) (lf 7449731087) (lf 9298226494919463764140) (lf 117657408552976))) (node (node (node (lf 2751602697) (lf 876611) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 1794139) (lf 1153058410315186392)) (node (lf 188423) (lf 16980091061) (lf 53332690051105) (lf 9482770506747171700960)) (node (lf 55528894275589) (lf 4698177544) (lf 9076870067985174806694) (lf 3342663)) (node (lf 1925307) (lf 53331750412305) (lf 140203907735759) (lf 14362001436)))) (node (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 1728595) (lf 62129789599792)) (node (node (lf 113811198713999) (lf 139652339056726) (lf 113811198713999) (lf 113811198713999)) (lf 12685058197) (lf 68725987057741) (lf 68727664771132)) (node (lf 12550627475) (lf 1548449) (lf 9445746397715736690848) (lf 3195163)) (node (lf 6912532487) (lf 1053962173398220994) (lf 1941739) (lf 3277151))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 14832672917) (lf 1007667)) (node (node (lf 1812111379) (lf 15435915366) (lf 1812111379) (lf 1812111379)) (lf 4228358203) (lf 69825498701915) (lf 69827176415294)) (node (lf 999903581619568782) (lf 11953940561512599404548) (lf 130307766132933) (lf 3244331)) (node (lf 92919941079177) (lf 15906611405) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 13355901063) (lf 131953475846196) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 135804250415255) (lf 17114800375)) (node (node (lf 29139004465171) (lf 139654083887216) (lf 29139004465171) (lf 29139004465171)) (lf 68723570860061) (lf 15101321423) (lf 17249067249)) (node (lf 811043) (lf 118211393151111) (lf 495452590436827174) (lf 3211583)) (node (lf 483375) (lf 16040730831) (lf 62129856897071) (lf 9664552976))) (node (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 483379) (lf 6241869851) (lf 8389615675)) (node (lf 5838659591) (lf 8523341883) (lf 53332622934048) (lf 3227907)) (node (lf 125906229469349) (lf 630851) (lf 136905372803303) (lf 3260747)) (node (lf 4094042157) (lf 62128917192781) (lf 140203773452463) (lf 876572))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 101553901350691461298487312) (lf 8855513644349823500462)) (node (node (lf 9887797121271134814221) (lf 16913031292) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 837768498751226002) (lf 14967087323) (lf 16980599003)) (node (lf 1543675913) (lf 1564847) (lf 123710025179345) (lf 3350935)) (node (lf 8412490009117514285188) (lf 876635) (lf 136904835899561) (lf 3162451))) (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 1761491) (lf 141303419347177)) (node (node (lf 26940249612297) (lf 131956428636256) (lf 26940249612297) (lf 26940249612297)) (lf 4228177943) (lf 12839492372788972978204) (lf 1153060609606910140)) (node (lf 33537319477269) (lf 581699) (lf 15504023779) (lf 3293473)) (node (lf 783718705347707014) (lf 6241755205) (lf 68727060930661) (lf 3309923))) (node (node (node (lf 1543626759) (lf 136350717116456) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 120960776175764) (lf 2056439)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 8254906427) (lf 69825364418639) (lf 9445881521099197104318)) (node (lf 6509830173) (lf 1026932878448541828) (lf 1062977070778040484) (lf 3211569)) (node (lf 128104984289445) (lf 5436465223) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 16174686381) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 10182836931262867980292) (lf 11658617006051033448476) (lf 140202699579599) (lf 141304224686305)) (node (lf 1351717) (lf 1035945575395639430) (lf 127008828350631) (lf 3227973)) (node (lf 1417379) (lf 16040845519) (lf 110621361578709332567834702) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 94567664820356) (lf 125358687682646) (lf 94567664820356) (lf 94567664820356)) (lf 32988906012708) (lf 14967070875) (lf 16846119099)) (node (lf 1476558856) (lf 17114325167) (lf 123709890896033) (lf 3260685)) (node (lf 3154452519) (lf 1794253) (lf 1117024664621465768) (lf 3178845))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4161060886) (lf 15101305037) (lf 2089087)) (node (lf 3394471143134332141580) (lf 1630403) (lf 59930162520101) (lf 3309861)) (node (lf 26940786663433) (lf 14027432133) (lf 68727060930605) (lf 3260781))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126800) (lf 52232641372183) (lf 2056419)) (node (node (lf 12013723795) (lf 16644923512) (lf 12013723795) (lf 12013723795)) (lf 12819325083) (lf 123710025195735) (lf 141304359002353)) (node (lf 1319057) (lf 6912925767) (lf 1892455) (lf 3326257)) (node (lf 15637815465) (lf 7449731143) (lf 139104127393965) (lf 98965710602256))) (node (node (node (lf 2751537157) (lf 15302418532) (lf 2751537157) (lf 2751537157)) (lf 132503030800529) (lf 136904298930391) (lf 16712130777)) (node (lf 1237015) (lf 16980091067) (lf 9371954918371161194702) (lf 17249018097)) (node (lf 55528894308389) (lf 5436383241) (lf 8781695141208057757862) (lf 3211591)) (node (lf 1532079) (lf 6510223439) (lf 140203907735783) (lf 12080021532)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 1080987069898670284) (lf 62129789829200)) (node (node (lf 9731956871) (lf 131955757547606) (lf 9731956871) (lf 9731956871)) (lf 32988905898004) (lf 68725987057755) (lf 68726792364093)) (node (lf 1270064574820999186) (lf 2105535) (lf 8302034753247350751392) (lf 3195157)) (node (lf 56627600613383) (lf 1925327) (lf 909419) (lf 3342685))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 14832836805) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039977) (lf 1135030266232520908) (lf 69826438225983)) (node (lf 855771900466610318) (lf 6778626117) (lf 59380406698020) (lf 3326247)) (node (lf 26391030841352) (lf 14832738501) (lf 110016382146554406048989228) (lf 3211631))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 132503030849705) (lf 51682885550102) (lf 1859763)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 140202833862871) (lf 141304358969569)) (node (lf 303139) (lf 56630687883271) (lf 61029808136231) (lf 3277117)) (node (lf 483373) (lf 4058707078566841466894) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 139273) (lf 1925187) (lf 139273) (lf 139273)) (lf 434227) (lf 6376104027) (lf 2056315)) (node (lf 5838659591) (lf 16980091053) (lf 53332689952801) (lf 3162371)) (node (lf 88255274378863047984037892) (lf 5369282568) (lf 132506789404901) (lf 3162443)) (node (lf 1053944579064430754) (lf 6510223437) (lf 140203907735727) (lf 15033171996)))) (node (node (node (node (lf 1409359877) (lf 15302156388) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 6107619411) (lf 62129655382064)) (node (node (lf 113811198697607) (lf 125359358771296) (lf 113811198697607) (lf 113811198697607)) (lf 12148056213) (lf 53332555702301) (lf 68726725247036)) (node (lf 14698111123) (lf 2105521) (lf 9445746396616225063072) (lf 3244315)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 1958123) (lf 3318163))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 120960776290500) (lf 811091)) (node (node (lf 3422724115) (lf 15772467302) (lf 3422724115) (lf 3422724115)) (lf 4094124083) (lf 53332690001999) (lf 69826371108926)) (node (lf 999903581619536014) (lf 15369609413) (lf 130307766132901) (lf 3260715)) (node (lf 11879653543) (lf 14832738445) (lf 132507057823949) (lf 3309935))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (lf 11879686313) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 1946329093) (lf 138555109113976) (lf 1946329093) (lf 1946329093)) (lf 33538661785629) (lf 17114603743) (lf 17249067233)) (node (lf 1351843) (lf 127007486173319) (lf 56631426072614) (lf 3244351)) (node (lf 876591) (lf 14027448463) (lf 69826572574799) (lf 15771762704))) (node (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (lf 417811) (lf 6376087635) (lf 8523833435)) (node (lf 14429642899) (lf 8523341871) (lf 53332622835744) (lf 3252619)) (node (lf 125905424130181) (lf 745549) (lf 132506789404841) (lf 3293515)) (node (lf 3288702989) (lf 7584096337) (lf 131407143362735) (lf 1925148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1142472c34f08a1 0x1af2473c355097e 0xc240fb48e98cf2 0x1af2476c30511d7) (w 0x1b7c28f48ef8c76 0x1994273845e91e3 0x157c32082ac91e7 0x23de1a7845691eb)) (q (w 0x78c17f818f0551 0x1bfc394873d02ee 0x1c37b86fd0df2 0x23ee2ec86ba91f3) (w 0x23f632586510d81 0x11042de803d068d 0x10a434386a5087e 0x240603b811091ff))) (q (q (w 0xe72481c63d0555 0x114a482c4dd09a6 0x194422049078c86 0x9dc15549098d4a) (w 0x243634286a49217 0xd92487c66508c5 0x244623084630cce 0x1186230864b08cd)) (q (w 0x2432233c0e10521 0x16f442a49138d9a 0x22aa48ac85d10c2 0x1a9248bc6e50de2) (w 0x54c45549198c8e 0xc0c18381f69237 0x247e2918558923b 0x248634286d30d51)))) (q (q (q (w 0x238a491c1531151 0x902492c6d90dca 0x1f1c3bc49278bee 0x1e4c3de87ae9253) (w 0x24ae34286a88f5f 0x1462496c2f51241 0x24be0a984df0dbe 0x243a498c6cd0ce9)) (q (w 0x2144431842709d6 0x24ce18586c4921f 0x249446f86d311c1 0x24de31f8538926b) (w 0x1ae249cc4d908c5 0x24f6228893b8c76 0x18249fc6850d4d 0x1b4449540618346))) (q (q (w 0x1c763e3871c9257 0xaa24a0c25f03ed 0xa4a113c22b044e 0x198444e422b84ee) (w 0x16f435649438cba 0x251e32986a6928b 0xe243a0879f0efd 0x17dc0fb494983c6)) (q (w 0x252e17782f70b3e 0x24f24a6c0e90035 0x1aa21eac3d107aa 0x1c1c3a1493d85ea) (w 0x109c220474383c6 0x2546185813e929f 0x7da4a9c6410a71 0x220c00d49558d12))))) (q (q (q (q (w 0x170c35648839052 0x25662d286ac92af 0x124a4adc67f0d79 0x12cc28a495d8d0e) (w 0x1d063a081e292bf 0x1afa4b0c4b11255 0x122c28c49638bb2 0x121c1db839c92cb)) (q (w 0x54c26f895092cf 0x69c0f7828692a3 0x25a60b082b70566 0x25ae25082e30d39) (w 0x25324b6c16f052d 0x9dc148494d81d6 0x25c6213846292df 0x259e22189670881))) (q (q (w 0x24424b9c6790d39 0x5bc147491192ce 0x25d6347865a92cf 0xaa24bbc63d0d39) (w 0x1304228497985f6 0x25f61ff84fe92f7 0x1b9433a497f8982 0xf4063801a9303)) (q (w 0x123421f844108c6 0x24424c1c4270912 0x109c4b480cf0196 0x1b640f786909223) (w 0x1eda4b4c161034e 0x17a44c2c3891252 0x262619a8370930f 0x1b024c5c2770551)))) (q (q (q (w 0x1f0c37e498d8d0a 0x2646003873d131f 0x15142a482130ba5 0x265617c81f69327) (w 0x11124cbc16f0365 0xbc44ca4999892a 0x1c4c7877a85e3 0xa40da498f8712)) (q (w 0x266e0908140932b 0x264a4cec18d0559 0x169c30f499f868a 0x268e13b828e9343) (w 0x1a6a4d2c6390a6d 0x5bc29c49a785ae 0x1c1638387049353 0x40a383c60f0d71))) (q (q (w 0x1a1c32d49ab819a 0x26be16b8320935b 0xe724d8c3ff0a01 0x18d431783d90b8e) (w 0x83431645c7865e 0x11b433a49b38c6a 0xf8418586c8936b 0x17c19789b506c6)) (q (w 0x26de32f85650ad2 0x6fe11881bf034d 0x69a4dcc68d03ed 0xdda4ddc161056e) (w 0x225c4dec07b07fe 0x8c40d086351072 0xcbc1b183d91376 0x15942b4805f0692)))))) (q (q (q (q (q (w 0x26fe03d83769377 0x115a4e0c3491379 0x271626089c381f2 0x3e44e3c2770559) (w 0x27244e088329393 0x18d44e288dc9393 0x8c44e4836307b2 0xd2419782b3034e)) (q (w 0x15a402f818d02c2 0x26d415b89bb0aca 0x26de4db85650cbe 0x13fa4ddc0ef0221) (w 0x1bf400349cb880a 0x106431646fd8dfe 0x8dc11883208dff 0x18d41d985d4939b))) (q (q (w 0x1d408849cf8c5e 0x25d6216897493a3 0x1f024e9c07b06e9 0x3bc08649d58e86) (w 0x27661d4869893af 0x7da4edc07b0fd9 0x1bbc42e49dd8342 0x78a4efc8550b4e)) (q (w 0x100428049919322 0x59c19a854893c3 0x1a34142865a93c7 0x279e1ff837093cb) (w 0xaa239ec73d03c5 0x18e429a49e98c82 0x1dee3bd838893d7 0x44a176c2ed03ed)))) (q (q (q (w 0xc404149ed80c6 0x346068828693df 0x1f324f8c2750541 0x151a4f9c07b00ee) (w 0x18f435e49f58b96 0x1be437b800693ef 0x1be60a384fc8def 0x26e24fcc0f908a9)) (q (w 0x1d43ea49b98b46 0x27f607a811093f7 0x6fa4ffc6850d85 0xbec15741bf82c2) (w 0x280e0a787d49403 0x44a502c0e30225 0x3844004a0780e2 0x18d41ec83629413))) (q (q (w 0x130446e4a0b865e 0xd8c1f089c3131a 0x11245058349065e 0x28345058896941b) (w 0x27244de88389417 0x19d41a4846d1416 0x197c15b82b3037e 0x15a42b2805f031a)) (q (w 0x35c24a84408ad3 0x282e07c82ac9393 0xab22b4c6e50ad1 0x3e4506c4550c86) (w 0x28461a28548941f 0x442509c1210279 0x5bc0da4a1580f6 0x1fb44de8800942f))))) (q (q (q (q (w 0x28661a482b70dde 0x1bbc42489bd11b5 0xd2450c896b056e 0x196c4c189689433) (w 0x24424b4c2b71222 0x19dc33c865b11a6 0xd6c23684271432 0x159c02f865f065e)) (q (w 0x271444d49118ad2 0x27144b587f49307 0x15a448889830cf2 0x25dc14849118692) (w 0x286617182909307 0x287613b8a1b81c2 0x1b644928a1f900e 0x130427d49119222))) (q (q (w 0x2886070810c924b 0x13f2511c67912d5 0x100427f4a258982 0x28a603d8112944f) (w 0x1112515c0ef027d 0x1ec50b4a2d81ae 0x20e4260884a945f 0x28ce20f897a9463)) (q (w 0x4fa51ac4a10fdd 0x1b2a4d5c13d1356 0x283c4284a37861a 0xacc1a4818d1222) (w 0xd8a4dbc9b706b6 0x25a251cc32f136a 0x109c236891110b6 0x159c197816106c6)))) (q (q (q (w 0x26dc51c82b30ad2 0x159e32f805f0aca 0x2d405683b5082d 0x244606481388ad3) (w 0x196a4b4c5a70d31 0x1a6a169c2d305a2 0x1e624dbc5af05c2 0x1334494c3891252)) (q (w 0x28de3468a369473 0x1ae2176c2f305d9 0x1d43eb4a3b8bc2 0x11c4507888c947b) (w 0x159c0c686750692 0x197c4da865f0aca 0x197c33a45658aca 0x29062388674947f))) (q (q (w 0x201a521c07b036d 0x291e1488a4581c2 0x1524524c3b90a8d 0x293619a84469497) (w 0x22b2527c3d90a2d 0x29462b285670de2 0x1fda529c5a50a8d 0x109c2214a5581c2)) (q (w 0x159436c8a5094af 0x294632085368acb 0xecc3174a598526 0x18fc2ac4a5b8c6a) (w 0xdda52fc45514bb 0x26405a4a618806 0x29962ec86b894c7 0x197c2bc85270ae1))))))) (q (q (q (q (q (q (w 0x29a62fe81f694cf 0x295a535c4d508bd 0x133c22f4a6d88d6 0x109c2324a6f885a) (w 0x29ce214812094e3 0x29d617a88d305d9 0x152a53bc4df0d89 0x148c2ad4a79866a)) (q (w 0x29f61f1860894f7 0x29fe2f185e51291 0x2532540c63f0abd 0x6542b0494d865e) (w 0x1562542c5d91507 0x19e435c4a878c72 0x213c42d89049513 0x2a2e204851c920b))) (q (q (w 0x1472546c4d90a39 0x1a6a547c40909aa 0xd242ba4a918b4e 0x2a5624a84469527) (w 0x1e454bc40306f1 0x2a6e04c82409533 0x2a760c683490ae1 0x1ab254fca8108a9)) (q (w 0x11ac4b84aa18962 0x2a8e2de86a692e3 0x15c2552c34f112d 0x17645444aa780aa) (w 0x2aae32786c29553 0x147a556c33506f1 0xf040484aaf8766 0x1c1638280069563)))) (q (q (q (w 0x1a62559c6630ad9 0x199c2b84ab58cf2 0xde255bc5270aee 0x92c3f34ab980f2) (w 0x176430c4abb91ba 0x2afe201861e957b 0xd3c560c5230abd 0x2b164dc86c29587)) (q (w 0x2b1e460824b0fb5 0x7da564c4b10881 0x15aa565c2f705de 0x14f43524acd8a4e) (w 0x2b4633c86ba959f 0x1b2436285f71371 0xaac17d86c495a7 0x2b4a56ac63d0cee))) (q (q (w 0x198c2f78a3711d6 0x1a94327854a91d7 0x7dc18686c495af 0x191c3644ad99372) (w 0x8440c346c78d8e 0xa1a364c15f006e 0x168c348428782c6 0x182e2cf860a8d23)) (q (w 0x181a301c59f0c05 0x167c30246078b3e 0xd9619783648c0b 0xd8a294c3330a51) (w 0xcb41a34363865e 0x69e0b081a6868f 0x18221b3c32f06cd 0x16742e846098b3e))))) (q (q (q (q (w 0x174e2ce85d28ba3 0x61a2eac59d0ba9 0x57c0c2418782be 0x6260af8188830b) (w 0x26d20c5c15f0315 0xb4406849b58cc2 0xb462cf8a7c81a3 0x16e22ddc5950b75)) (q (w 0x16542db45b98b2a 0x67e0ac819e8b6f 0xcf2212c3290849 0xc9c1ac433d864a) (w 0x17ae2cb85ea86b3 0x179a2f6c5970bd9 0x165c2f445e78b2e 0x14962cc85248bd3))) (q (q (w 0x5e20bbc15702ed 0x7ac2e3417982ae 0x23fe1cc88fe8b8f 0x29fa1eac4c707a9) (w 0x55c47c4a7d8b2e 0x1c0e381800691f3 0x1a37dc6fb000d 0x1ce40f140078e02)) (q (w 0x1ce639d81e28e03 0xe220f1c73f03c5 0x1de41c4473b8eee 0x1dde3be83888e7f) (w 0xe223bcc77f0711 0x1e2421243898f02 0x1dfe3c584248efb 0x10923c0c78d0849)))) (q (q (q (w 0x1e9429244258f0e 0x1e263d185248f0f 0x14923c5c7a70a49 0x1f143b645258f42) (w 0x1e363e287b48edb 0x1cea380c7c50e01 0x1f14212473b8f8a 0x14963e28524884b)) (q (w 0x1c5a385c7c70e15 0x1f1c39547178f8e 0x1d4e3e387528e57 0x1eaa3c8c7c70f21) (w 0x1f1c37d47a18f8e 0x1ce63e387388df7 0x1e2239fc7c70e7d 0x1f0c38c47898f8e))) (q (q (w 0x1cb63e1872c8e33 0x1d9a399c7c30e65 0x1f0c3b847678f86 0x1df63e1877c8ee3) (w 0x1eea3c3c7c30f0d 0x1ef438747a38f7a 0x1d2e3de874a8e1f 0x78a003c7bd000d)) (q (w 0x1ef43bb41e38f7a 0x1c9e3cf87268eef 0x1dca3b4c79f0ed1 0x1e7c3ca47738f3e) (w 0x1c0e3cf87028f2b 0x1c8a3bcc79f0ef1 0x1d8c39b47238ec6 0x1d6e3b1875a8e6f)))))) (q (q (q (q (q (w 0x6a3a7c7630e9d 0xe4c00d476390f6 0xcc6198801a8727 0x6a196c32d0035) (w 0xc8c00d479f90f2 0xcbe197801a8647 0x6a199c3330035 0xe6400d438d871a)) (q (w 0x1e9641b801a8733 0x6a3d3c86f0035 0x222c00d47ab910e 0x1eee43f801a8f6b) (w 0x6a3dec8670035 0x21ac00d47c390e6 0x1f1e427801a8f8b 0x6a3e9c7d30035))) (q (q (w 0x641ce401b8fe6 0x1fce40a839c8033 0xe72007c00f0739 0x20943f94015802a) (w 0x1d8e4128762873b 0x342294c1650a51 0x208c3cf40d182c6 0xc8e40983228f3f)) (q (w 0x1e2a199c1650665 0x574292478b82ba 0x1e260ae87888a4b 0x1e923c3c15d0f0d) (w 0x207c3d347a59016 0x1eae41687aa8f4f 0x1eea3dac8310f69 0x20643de47bb904e)))) (q (q (q (w 0x1f0e41087c28f7b 0x1f1a3e2c81b0f89 0x1f2c3e947c7901e 0x1f4e3f5801a8f97) (w 0x29623f9c38f11fd 0x16942a5481582de 0x213e0b7853a906f 0x219e0b78953051d)) (q (w 0x21ae13d82791321 0x21be14b829102da 0x3c00a80191105 0x29441474873919e) (w 0x21ee10b86a890f3 0xee4328887f8ba2 0x12c44848441088e 0x8041d48948910f))) (q (q (w 0x222e29b85390b2a 0x1bf2467c34f10ad 0x114c22b842106a2 0x21742ec885691ff) (w 0x21fe43f86a494b3 0x136c53fc4090a29 0x92c03a81b895b7 0x2b7e19a844495bb)) (q (w 0x2b86548863d12cd 0xaaa571c5d70d75 0x18e434c4ae584ea 0xffc1bc4ae78a6e) (w 0x1aa4106895495d3 0x65c4c849558d5a 0x1a143624aeb8322 0x99412c81f695db))))) (q (q (q (q (w 0x2bc607886fc95df 0x2bce320827d1115 0x148c2ec81950ab5 0x256e25e895a95eb) (w 0x2bde1f983fd0711 0x2bdc242c67f0909 0x191257cc4f909ee 0x187c30e852f0d66)) (q (w 0x1c0c05e80c115f2 0xaac17e87430e82 0x64c0c782a104ea 0x6dc0b3816b02e2) (w 0x35c08581050372 0x6dc153810e817b 0x11f413f80c48d67 0x13ec1c4870308f2))) (q (q (w 0x1d0403780670212 0xbf435986b70e86 0x2bee33f86b895f3 0x2bf627b861315ee) (w 0x1de457fc5a90c2d 0x13ec26184bd0d6e 0xbf43a1874115fa 0x2c06328846495fb)) (q (w 0x2c0e27b86130d7d 0x184c57b84bd15f5 0x1adc57f8388960b 0x2c1427f84c3097a) (w 0x1d0a57fc2fd0e86 0x184c57b86bb0d02 0x37c0894b0792b6 0x29ea585c6fd1613)))) (q (q (q (w 0xa9c0db4b0d832a 0x3c44c74b0f8222 0x2c462c8856c931f 0x6340d585370a42) (w 0x18342eb86110352 0x2be62ef8af89627 0x2c562ca85970c31 0x2c5e0ac81570365)) (q (w 0x2c6621780ff01a9 0x35c0828ae50541 0x1de43d885ba95cb 0x2c7607a87049637) (w 0x2c7e03780670e09 0x18742d485df0711 0x3c41554b218c3e 0x63c3a1870504fa))) (q (q (w 0x6dc0b8816b0326 0x9fc1554b238372 0x2c8a593c0f1164b 0x13f258fcb27163e) (w 0x19945764b23897a 0x1a9c1de85d09653 0x2cb627088729657 0x1aa2597c6430555)) (q (w 0x26c0594b318d12 0x201c05e8af89667 0x18742d585a9045a 0x51c3fc83ff0c3e) (w 0x256c57b8b20817b 0x201c3fc80bd163e 0xc2c59440bd828e 0x2c863698af989d6)))))))) (q (q (q (q (q (q (q (w 0x1fc458a8b17017a 0x1c6a05ec1470fea 0x39c07a8b35800e 0x6e45938025166f) (w 0x2ce658781130222 0x2c8a59dc28900f6 0xeec0484b238932 0x2cfe03d8b0e967b)) (q (w 0x6e40c9806f0e09 0x2c7c58d82050366 0x126424f83d30712 0x187c30e850109fe) (w 0x1a4c59f8b2707fe 0x2f458a8b171676 0x2cee01f8346817b 0x2d0607880d90219))) (q (q (w 0x148c5a1c1950abd 0x2f419389bc968b 0x2d1e18586c6817b 0xef43544b498972) (w 0xef425688729697 0x2d36342893f0d52 0x2d3e27484e310e5 0x15625a8c0d90e05)) (q (w 0x187a5a9c5230bb2 0xffc1bc81b90a66 0xbd405e4b5580f6 0x13e457e8b02817b) (w 0x2d5e31e82a89607 0x2d6635f86bd1626 0xabc15581ab15e5 0x12e4261846901de)))) (q (q (q (w 0xab408481b495e7 0x2d6e0ac815b02ae 0x1ed25aec1930559 0x2d7e46b800f002a) (w 0x2bb25b0c6d30641 0x2d844034b638da6 0x185a5b0c1470286 0xc2c5b04b658b4a)) (q (w 0xc825b0c147100e 0x165c30b4b678616 0x14dc40e4b698b2a 0x2bca0aec15702ba) (w 0x2bf427d895b1382 0x1fc43f487fd1606 0x1fec33382450492 0x51c1218b6115ea))) (q (q (w 0x2bc607a8af095fb 0x19040b88b6b855a 0x185c29a853b1626 0x2db633385a9074e) (w 0xa8c13f80e7021d 0x1c640da817116d6 0x199c589807b0e33 0x2c4c57d84a69627)) (q (w 0x1cf4380878f16da 0x2bf427a8b5905fa 0x2bd458187fb0cce 0x1fc45b087e90ffa) (w 0x51c3fc87f5084e 0x91412186930512 0x1d0a57dc0bd0492 0x2c1458386b9058e))))) (q (q (q (q (w 0x266257ec4ff0c26 0x44c280833501ae 0x2c0e03d83ff06f2 0xaa40d781931615) (w 0xe243bd874304fa 0xbf43a14b0b893e 0x2c0a582cb05160e 0x176430b4b07884e)) (q (w 0x2bfc58585009627 0x2c8c2618b41160a 0x205c124824515fa 0x2d9a57ec89310ca) (w 0x1fd457e889d0da6 0x2f41218b07111e 0x2c1c5014afd95f6 0x2f41258afb15fa))) (q (q (w 0x37c58e40bd85ea 0x280e0898b410222 0x21b444285a70a69 0x234257dc3250656) (w 0x2bf62ca859b0d36 0xb9a57fc6791521 0xb043808b058ea2 0xb043a18af6960f)) (q (w 0x1a7c34c85010cf6 0x1cf438c82a89617 0x19f429b81b10356 0x1d8258ec63d0c72) (w 0x2d6615e830103c6 0x11025b5c1471009 0x2dac5814b6d81ae 0x166c5834b6f884e)))) (q (q (q (w 0xc82583c69f0d32 0x23a437a8b7185f6 0xd4c3fd46f58d5e 0x193c2b583890e0a) (w 0x1b2c1a483cf0676 0xc2c27589bd06f2 0x164440389db0cca 0x13c437a8b59164e)) (q (w 0x50c121860d0352 0x175c27a8497093a 0x165c58e8a9105ae 0x51c58384f90c2e) (w 0x91412485a702ba 0x1bd65b7828915f6 0x2c2c5b9c59b0d31 0x109c37a8b029617))) (q (q (w 0x1a7433d8a388deb 0x51c3fc4b7592e6 0x2c2c30a850096ef 0x2de625087f89617) (w 0x1bd440e8b771616 0x2bec122824916de 0x9f432246f5817a 0x2dee33e869c96df)) (q (w 0x19943654b7d85ba 0x109c5bb8b0296ff 0x2c1a37ac6f516aa 0x1fd2581cb0b028e) (w 0x9245818b0b8942 0x169c40b8289048a 0x223c44d8b55111e 0x2f605e8afb0dea)))))) (q (q (q (q (q (w 0x156a37ac30b0d95 0x220a57dc5dd0322 0x1aea581c0ff0202 0x1afa5aac2210446) (w 0x24fa5c0c2210446 0x77c1274b838da6 0x35c0894b8583b2 0x44402481b4970f)) (q (w 0x1e843a34b8980ce 0xe943d0c24f0b72 0x1ea42dc4b8b8402 0x1bc0da4b8d8e76) (w 0x2e362ca8b8c971f 0xdda5c8c91d0641 0x13dc5798b938692 0x191c33b86bd16aa))) (q (q (w 0x24744ad85c50d4e 0x109c374832105f6 0x276c40087eb0ffe 0xbd43f887e916c2) (w 0x51c0a182430352 0x2bce1008b8c93b7 0x88410f8b5716a9 0x148c026835896af)) (q (w 0x75c0fd888b036a 0x1d1c3b78b57049e 0x222e1e684bd0e7e 0x1ae25b0c6dd16cd) (w 0x1c043a24b8d8bd2 0x9c29d4b95849e 0x51c4ed8804972f 0x1cec3c149db817a)))) (q (q (q (w 0x2e6617e82a88f07 0x2e625cdc2010b71 0x1b3c4c64b9984fa 0x4440d782ac973b) (w 0x2e860138112973f 0x7ec37b8745049d 0x14d429b83250676 0x1c1419d89d29747)) (q (w 0x166419583891116 0x44405d80f51746 0x12f41e4807b0226 0x222e1fb8b571716) (w 0x10045ab8b8b02ba 0x6d40b887049747 0x76c10f87b31112 0x8045c585b91706))) (q (q (w 0xc944e94ba58b4a 0x1d2c5c24ba7864e 0x2e162668a390f3a 0x14dc322816713e1) (w 0x7fc0fe812e9753 0x14c40da821f049e 0x1c3a3871b01ce 0x1dd20ffc33b0df6)) (q (w 0x274c0b883590e0a 0x2ea429181ff0a76 0x2e1423f84830902 0x3d45d2815d174e) (w 0x44c08880d70176 0xbd41e4828900f6 0x14045d1840107ee 0x166429b41ff89fa))))) (q (q (q (q (w 0x2e8e19d86fa970b 0x13342cc87990a6a 0x2f40ff4ba59472 0x100444541ff93b6) (w 0x1aea5d5c82b1117 0xbcc5b04bad8bd2 0x1f94185814f15a6 0x20b412186dd0802)) (q (w 0x236c5d588e30cca 0x140427e84b903fe 0xe220ffc0bd13b6 0x16542d9824f0e9e) (w 0x130c34c8b5503fa 0x2eae33c8973097a 0x2ebe110821f055d 0xcac5ca82bf0c89))) (q (q (w 0x7f4194881110ea 0x19e44b98bab16aa 0x3d401586fc9023 0x14b42978109020a) (w 0x1c2c32282ab010e 0x2c9c3a38749057e 0x8045ac824f172a 0x1c0b881b490eb)) (q (w 0xabc3ab810901ea 0x88410f82e7164e 0x19ec23f887503ba 0x8042d98a3916ea) (w 0x8841544b7596b6 0x18f458e81ab1757 0x1a7c34c8ae703fa 0x2d645938424963b)))) (q (q (q (w 0x1d1433e869d10ea 0x16cc100824f172a 0xb9c37e87549763 0x18f40da869d02e2) (w 0xabc154810901ea 0x88410f8b270eab 0x2dd41c18bb103ba 0x2c765ad8b1d0402)) (q (w 0x2c725b9c59516e5 0x51c0a588110fe2 0x6d258ecb730512 0x20420acc15902ae) (w 0x204628080bd0802 0x2dd62da81fd0d3d 0xcec4e98b0d06b1 0x44405d80e70002))) (q (q (w 0x1e342f5807b0226 0x1d145be87170eda 0x2dcc1278b950e8e 0x628083c916ea) (w 0x1c143ba835913a5 0x5c429980f5161a 0x1ec08881b501e2 0x2dcc51c867b0d32)) (q (w 0x53c5b047178792 0x1f4444482ed0edb 0x1c5c409887710fa 0x16942f786328e2f) (w 0x157429a86dd10e2 0xc94195887d1112 0x1c5c280455d864e 0xe844f586988e2f))))))) (q (q (q (q (q (q (w 0x87c38b4bb18b66 0xa24000821d0446 0x2c742808bb10486 0x56603d81588e2f) (w 0x14bc32247178e2e 0x2cd659a80e69767 0x140440884010e2d 0x1c5e0ff80bd163a)) (q (w 0x2e0415e8b5b1729 0x1d5258ec97311d2 0x88c10f8b270aba 0x2dd412181dd0442) (w 0x64c5d185388abb 0x18fc21182a90356 0x1a7443a873f16b2 0x19f413e83ef174e))) (q (q (w 0x93c5838b950e8e 0x51c5ba8b730aba 0x2d6c5d883ed0296 0x13f427d814b163a) (w 0x7fc5b98b750e2e 0x157a0ffc0bd0512 0x3d45cf455d8096 0x2e543a3827d0df6)) (q (w 0x148c29b4717849e 0xf341e985588eab 0x2c7659a8a2890eb 0x1c125bac06f1741) (w 0x5c408981110176 0xbd44024ba18362 0x1576024855c9747 0x6c43208b8b0a6d)))) (q (q (q (w 0x2ed60888b9f175e 0x93c11089f10551 0x6ac0b886fd0e92 0x238a4f8c16703f6) (w 0x53c5c84bb789d6 0x2e4641888d70fce 0x76e0ed8b8b02b9 0x14d25dcc5ef0c69)) (q (w 0x1ec0da4bbb8a46 0x2e5e0b88b96977b 0x1ecc37b8ba1171d 0xfbc3bd4b8f8f52) (w 0x2efe17a893e9743 0x2f061d383ab0a75 0x1bf43c980d9094d 0x21f25e1c77b0eee))) (q (q (w 0x10925e2c8850dd2 0x1e825e3c4790182 0x3c437d47a18402 0x4443a38bc981ea) (w 0x7ec0d88171049e 0x263c5cf4bcb82ae 0x14ec320859916ea 0x2f04579815d0a6e)) (q (w 0x4b4044415d9712 0x25405583ad131f 0x1bec37b87110e12 0x44408980f501e2) (w 0x7ec0d881711796 0x11dc261815d02ae 0xaba04ac4f509e6 0x1d240d581b10e32))))) (q (q (q (q (w 0x1d1c5e481fb049e 0xeb60fd8171049e 0x1dcc388c35906ed 0xdda38cc5e90f7e) (w 0x6bc0c98719079e 0xa9c0da4719855a 0x1af435c87190212 0x1d5429b86410c72)) (q (w 0x2d6c1d68bc10f42 0x2d5c0a3814b09f2 0x1ee41e585e8875b 0x18e45ba86fd0d72) (w 0x14dc29d8b8901e2 0x76c5e58bb50eaa 0x13fc2008b571716 0x2d5c04a83ad03b7))) (q (q (w 0x7fc05e8289178a 0x2f414483ac8e33 0x14d21d6c1ff09ea 0xc94195837d0f42) (w 0x52c27a8b81075a 0x2521bec1ff017a 0x194c354409596ae 0x1dce17a83ad8542)) (q (w 0x7fc05e809503b5 0xbd44ac409586fa 0xcac44281db8a6a 0x125438c8095064a) (w 0x1d0c3d9409583fe 0x1ae21bec5951736 0x39a38cc59b0b2e 0x1a0435e47a18932)))) (q (q (q (w 0x234449688d495e7 0x1b4c37488dc9703 0x2ac386898e9717 0x2ec07a87170dfa) (w 0x28e24c7c1110226 0x2f241564b9f88ee 0x2e54127827d0e8e 0x1c143ba8710976b)) (q (w 0x236c36e88e28e23 0x6bc0874b8b9716 0xeac29a4bc9855a 0xe2424f8b349797) (w 0x1c14003871b0f42 0x44408980f101ea 0x2f362f786c68f43 0x236c47188c5176e))) (q (q (w 0x1b1c2eb8b0c979f 0x238c5db830b179e 0x44c06b877317a3 0x2e2c24a81670362) (w 0xb243ad82ea97a7 0x8045cd837d0f66 0x2e5c06f847d08f6 0x44c5e087a102ba)) (q (w 0x6d415282a7043e 0x23b45e7415d942a 0xdf641688d311c6 0xdf417a89211721) (w 0xf44055898f03f2 0x2c741f78377025a 0x12545c082430512 0x3c45e08b891716)))))) (q (q (q (q (q (w 0x65410f8113142a 0x1ebc253412d836a 0x4b45cb80df1736 0xa24089815d0706) (w 0x4b65e084951702 0x88418081d70e2d 0x2e6c29b86410552 0x6bc0038b8f0ec2)) (q (w 0x3c4096806f00ea 0x2f4c5c48bc1142a 0x25424a8b8113b6 0x20ba096c0bd03fe) (w 0x22220aec82b125a 0x5740968885125a 0x25604a81ff092a 0x1112096c5230ab9))) (q (q (w 0x30c087415d884e 0x14bc3228425178e 0x2e5416182bd0d36 0x93c47487190e8a) (w 0x2d5424b814b09ea 0x2e32061c1fb0cf2 0x93c05584f307ea 0x1e34387874b0112)) (q (w 0x11c09687150e36 0x44c05d8b3501ce 0x6c40b880c30222 0x2d54250849d03f6) (w 0xf2c35c40478cf2 0x2e12044c4c309fe 0x7f434d40ab8b2a 0xbf447440c38b6a)))) (q (q (q (w 0x2d540a584f5172a 0xa9c5d640e78cf2 0x1d40da8111032a 0x1cfc3a287b7049e) (w 0x2ac07380890e76 0x125c24e8289008e 0x11e33c80c316aa 0x78457e875305cd)) (q (w 0x39e1278bb50e8e 0xb9c34d853306f1 0x3d4003863d0eae 0x8845d78b270552) (w 0x52c27c80e703ba 0x1fc43f486930512 0x6ac0d881fb0942 0x1a545d940e782e2))) (q (q (w 0xdf61f78376835f 0x44408980bb166d 0x1fc43f4828901ce 0x39e0b881b10942) (w 0xcb21e8c0bb1669 0xf4451443f5807e 0x1d1c38e81168d2b 0x1a5c5ca824f0592)) (q (w 0xa9415386390402 0x6d429c853b043e 0x2ac34a806f16ea 0x10041bc469581e2) (w 0x44c1e88b750e1f 0x2e2450a869500ea 0x1fa43f884970512 0x269406146958942))))) (q (q (q (q (w 0xcec01540c38b6a 0x1d1c38586fb010e 0x3d40da821f049e 0xae084810501e2) (w 0x191434d852d06f1 0xaac5e3810b16b2 0x19f413e87451792 0xac5d78b95049e)) (q (w 0x1a540a584f90186 0x1fa402380e70156 0x25424e84a10fe2 0x2de4015c0bd03fe) (w 0x1bf40378a02808f 0x22407a877b0712 0x126424f8a151682 0x1aa445d87f90cee))) (q (q (w 0x22c417a86e91242 0x21e24a886d103a 0x27f204ac0d70541 0x21c45c40e780ce) (w 0xac45a804716ee 0x2dd419e4047817a 0xd2403d83f706ea 0x6d2043c42708d2)) (q (w 0xe941c441ff804a 0x22ec33c84bd0d32 0x22c43b580870cca 0x14b61e484b910da) (w 0x1c140378a030ff1 0x3c4073886d103a 0x1c2e1fb83888d2b 0x21c33288bb097a)))) (q (q (q (w 0x22c407786950ed6 0x21e1e484b910da 0x1a5627e8501142a 0x3c00c80150f4d) (w 0x11c5bb86948e2b 0x16dc34c402b8056 0x5c403781b8808f 0x6b60d682ac8e2f)) (q (w 0x444089804907a1 0x1eaa38dcb17036e 0x59c0dc475381d6 0xbd44168a748eb7) (w 0x1fc403d871a8ec3 0x12843c6c2890e2e 0x22145e281da8f5f 0xd620edc3250656))) (q (q (w 0xcd41bc837507de 0x6dc06b819502ba 0x1bec3b7807b0226 0x1ebc3c68b4103b6) (w 0x2f40738b170e2e 0x201a0edc4950056 0x11a41e784eb0d7e 0x43c59380ef0e22)) (q (w 0x1fec06b86670d66 0x13d40ca8427088a 0xd241bc8335162e 0x1ec0db8377009a) (w 0xac24a814709f2 0x76c38b81470fe2 0x57c1fa41db8056 0x1ace077846087eb))))))))) (q (q (q (q (q (q (q (q (w 0x4ba388c4b908c1 0xe243868483010a 0xfbc20086fd0e0a 0x12405d816b07ee) (w 0x6e40db850109fa 0x1ec08881130e2e 0x1e360b3853a8e1b 0x24ca388c3490e21)) (q (w 0x1a723d7c8e3176e 0x1ce458f868316b2 0xd643b787750e7e 0x16cc1ba837907de) (w 0x63c0c98b070a66 0x6dc58b8147032a 0x2dcc03d81b902d6 0x27523bac2890d07))) (q (q (w 0x8b42ab85e9057a 0x13dc1f786b90d7a 0x1a64299837506f2 0x2dcc3ba89730cf2) (w 0x6e40b581b7162e 0x1ee42f4477580f6 0x1f9c13888dc9057 0x16542cc8534905f)) (q (w 0x263e34086ba9267 0x2dcc5be818f0e81 0x2ea24eac1b7162e 0x1cf416b82c108fe) (w 0x13f41e4870d0712 0x5ac06b850107ee 0x2ec37e87050372 0x6dc08880490226)))) (q (q (q (w 0x2c5c38b8ba700f6 0xe1c35d8ba48e1b 0x274c298870d0b36 0x6540c783590bd2) (w 0x1bec3db876f161e 0xf2438189d50b72 0x2ec37b87a909fa 0x6dc08880490226)) (q (w 0xfdc38b8b17174e 0x1ec0dc816b0a02 0x1ec5d385318e36 0xac05e82890e2e) (w 0x46c097470d83b6 0x110c1db84b68237 0x1c6e2e2893e825f 0x2e9c34149d585f2))) (q (q (w 0xac38681db0512 0x2f4457c88068d07 0x51c05e86831716 0x103405946838e1a) (w 0x25cc5d149db8136 0xd6c1f54a7585ae 0x13a404d840d0be2 0xbac08b82c895f3)) (q (w 0x1c7c39e82a50cee 0x1bf408786a70ea2 0x256c57285c50dee 0xc8417d891d164e) (w 0x1fac40287fd0dd2 0x50c14482710ffe 0x52c0a387c9028e 0x5ac0c9818f1002))))) (q (q (q (q (w 0x6e40db877502ce 0x1c5c53a807b174e 0x1c340a3868316b6 0x76e01580bd03b6) (w 0x1284280852d09f9 0x3c40128b390e0a 0x1ec08981b901ce 0x24b445c8a1501de)) (q (w 0xbae436881d0512 0xbac296c4950d29 0x140404384fc85d7 0x21e50a87f90942) (w 0x1a0e3bc87b10b6d 0x65434ac7c10bd1 0x2c3c0db8a030d76 0x21b440e87f900f6))) (q (q (w 0x1a2404481f7043a 0x1ab435485c50cee 0x22d437488b3103e 0x21c45c852d05ea) (w 0x76c5bb82eb1176 0x1a72015c0bd0056 0x2c3444840878cf6 0x26342eb85ef03b7)) (q (w 0x2c2c44d42eb8d9e 0x27c2296c495125a 0x87c17681b501ce 0x406b80bb043a) (w 0x1ec20081110226 0x205c40c88950512 0x140427e86af10ca 0x14c2000c88f0a5a)))) (q (q (q (w 0x219438b828900f6 0x223c000852d0a63 0x198c2eb81da8003 0x1ef20edc2eb0d8e) (w 0x225400c800f002a 0x14b624384ed05d7 0x1b744ea88ed03b5 0xef429688951032)) (q (w 0x226c17a892d1706 0x644788970002 0x1bf417e8b4105cd 0x1d6438b80e7163e) (w 0x16d43bd87790712 0x1a6425e88111762 0x2c2c27e850112e6 0x205c14486790112))) (q (q (w 0x444e889310ca 0x76e015888f017a 0x1ec0898b970f41 0x1aa42d286770112) (w 0x205c14484950d5a 0xbd4447889310ca 0x205c445452d8dd2 0x226c29684fd0a02)) (q (w 0x444e888f112e 0x76c44d852d0a62 0x2f444b8001113a 0x1fd2000c02b111e) (w 0xac00080bd828e 0xae03d83788003 0x193c36541db866a 0x14c608084608a5b)))))) (q (q (q (q (q (w 0x6d2386c42708d1 0x23b45694775831a 0x23b456247a18dba 0x204636e826704b6) (w 0xdd240bc651087d 0x148c29c481d8676 0x1dd60b387749117 0x6d24eac4b510e5)) (q (w 0xe9434c49f1832a 0x9c40a783209407 0x2b161a4846094eb 0xedc1a34b0b81de) (w 0x3a4587c4410886 0xe5425b4b178016 0x2c7e34486a6963b 0x7dc17885c50d4d))) (q (q (w 0x2ce619a8374966f 0x13f25adc01507e9 0x3c1a34b758942 0x110422183b716ef) (w 0x1b04327856a96f3 0x2b4e1878ad2970b 0x2e2626184bd0ef1 0x2e3626184bd0ef5)) (q (w 0x2d7a5c7c3f706f1 0x11025afc8d70032 0x22225cdc42708da 0x1b3449f4ba389d6) (w 0x2ea625c84fe974b 0xf6420b4bad87fe 0x99c12d81f69767 0x1dbe3b78358976b)))) (q (q (q (w 0x3bc5e3c34908d1 0x2f3e24a8ab49793 0x25e8c2a30c89 0x3ac3e940018566) (w 0x1eea5eac10117a7 0x2f5e4658019002a 0x117a5ecc67b0d31 0x3a45e94bdb89d2)) (q (w 0x58c4d6839c97a7 0x69a4d6c333065e 0x2f762b8856b0476 0x181a294c5a10a51) (w 0x2ca44c68bdf847a 0x2d2e5a58ba497c3 0x2f8e23080ef055d 0x18625f2c4890d21))) (q (q (w 0x2f9e29b8a7b0356 0x1ed25f4c42f0661 0x12d44864beb8202 0x2640594bed8b86) (w 0xa825f8c25d17df 0x17645f34bf3887a 0xf743044be78a46 0x1c3e03b870e97eb)) (q (w 0xfbc1b883cd09fd 0x2fe625087ec97ef 0x2fee19b85b30a69 0xdc25fec3b9068d) (w 0x21d427f4bff879a 0x300e3b487b09803 0xaa2602c06303a5 0x6741564c078336))))) (q (q (q (q (w 0x1cf43818af11813 0xf1c2ac4c0b8e82 0x1912600cc010796 0xb40594c0d84ea) (w 0x109c32d4c0f816a 0x304e270845e9823 0x15b260ac63b0d39 0x1abc2b585658aca)) (q (w 0xf8c1b24c178cba 0xcba60dc5631833 0x12bc25480c7001e 0x307602e843f0886) (w 0x289a60fc14716e9 0x150c2224a278296 0x2d401680909843 0xefc048402d8166))) (q (q (w 0x2bc05a820b006a 0x82e2d38618806b 0x111a611c6e70d49 0x16f43524c258962) (w 0x198c2f78810984f 0x30ae60d86c09853 0x14d2029c053154d 0x1b4c4ff4aa78b4a)) (q (w 0x30be202861e985b 0xd92618c4050a01 0x30ce232846307c2 0x156261ac661085e) (w 0x30e62ed8c37869a 0x30ee01f8541030d 0x239261ec4290889 0x6042a34a819502)))) (q (q (q (w 0x169c55a4c3f8b82 0x15ac2b3856c9883 0x310e29385468acf 0x31162bc85270a89) (w 0x311e07580e90f49 0x159a624c2430c31 0x312e32f85790a4e 0x1c12626c5df0d71)) (q (w 0xe2447f80f301ee 0xf541eb4c4f8ef6 0x10fa1eac5df0696 0xd3c1bb43d7866a) (w 0x314e32e8aec98a3 0x2a5a62ac6d90d89 0x12ec27e4c5780ee 0xc9c4fc4c59892e))) (q (q (w 0x19e44424c5b8652 0x317636f86eb1112 0x118a62fc5270cb5 0x1bc428c4c6188da) (w 0x10fc01e844098c7 0x319e0a3850098cb 0x2192510c1471441 0x9dc3224c6998b6)) (q (w 0x312a635c32b0652 0x17dc3634c6d8bae 0x31a62358c6898df 0x279e192832713cd) (w 0x146a638c1510a2d 0x1b02639c6e7082a 0x25ea63ac6630bde 0x2dba63bc329064e))))))) (q (q (q (q (q (q (w 0x135452742c18582 0xca41938454949f 0x31ee26d86c698f3 0x3c1914c7d8bea) (w 0xc9c1ba4c7f8032 0xc944d44c81864a 0x1bcc28d4c838656 0xcac1938b42990b)) (q (w 0x12c46108aa0990f 0xac45d388349913 0x322e26f86c6974f 0x17d4646c4ed0d8d) (w 0x1a1417b86a6991f 0x9dc2334c918b96 0x3256205851c9927 0x325e23183e108c9))) (q (q (w 0x2b22630c66118c1 0x11bc49c4c9988e2 0x314e3668c529273 0x326e22083b70885) (w 0x1f42097c12f0881 0x321c41a47d193c2 0x15f452049e190e2 0x197c2be8674993b)) (q (w 0x32862bc8a3e993f 0x19d2651c4d910c9 0x117a652c6d70cba 0x1742314ca7884e) (w 0xd742304ca988be 0x32a2656c1011957 0x32be330842708da 0x32c6031826f03a5)))) (q (q (q (w 0x19d2659c10108d1 0x32d6330846f0dda 0x119265bc5bd0a8d 0x440904cb980b6) (w 0x32f62e681849977 0x32fe194832708a1 0x145214dc29b0a8d 0x14f433a4cc189ba)) (q (w 0x30964848c250c96 0x330e2de85c3068d 0x1b12662c3ed06e1 0xaaa5efc6c117be) (w 0x3e40884cc781f2 0x332e1ae84689993 0x1246248848b0881 0x196a666cba71099))) (q (q (w 0x19446544ccf84ea 0x2abc3564cd18c8e 0x286613b8a18955f 0x146a247c48f12c9) (w 0x9b431b496589be 0x15dc2c289e099a7 0x335626b851493c3 0x2c7a63fc01518fd)) (q (w 0x21dc63f4b1f8b7a 0x335e26e851c98ff 0x152266cc2190ba5 0x1bac49e4cdb8a4e) (w 0xf6c1ee86c699bb 0x31fc2148ac899bf 0x23b41488cdf01ae 0x24ac10b83b305ae))))) (q (q (q (q (w 0x338643b8813121a 0x3384671ca1b1109 0xb5c2334ce184ee 0x19e444286a908cf) (w 0x19dc13b8ce11112 0x316c6514ce198d6 0x31a462e8ce10a2a 0x2e9c4268c6b0fe2)) (q (w 0x31742588ce298bb 0x2e9c42682770fe2 0x317632886a4974f 0x31a61d783b3087e) (w 0x31a2651c42d1951 0x9b43194c698762 0x15642d288350bae 0xc941938535190e))) (q (q (w 0x2be43e843278656 0x2c7c5da8636990f 0xc9c43689e10b7a 0x14041f68c8710e2) (w 0x12b463f87f1028e 0x21dc4098495096a 0x2e9c4348c5b10ca 0x1ab4553886c864f)) (q (w 0xcac1928327128a 0xc9e1ee862e864b 0x21c64268c930fe1 0x2f1419282d705ea) (w 0x1e82192c60d110a 0x21dc40981e51746 0x21c24f0c8890cca 0x204c16b89e105da)))) (q (q (q (w 0x21c662d886510ee 0x99c438876d0fa1 0x128427e84b90f42 0x199443b87f1028e) (w 0x21a462d88651112 0x1f464098325174e 0x1f4433c8c6b1999 0x279c43e4325864a)) (q (w 0xc965d38869064a 0x117a3e8c5f90c5d 0x69c2b647f186ca 0x2786216846290e3) (w 0x1a92553c6e71289 0x2e8e34285bd0d9e 0x10fa5d3c2290bd5 0x1b444864c5b8962))) (q (q (w 0x135c3604c7f8962 0x333608e82d4990f 0xab2670c14f016d 0xd845f44ce3920e) (w 0x2fa6333846108c6 0x1861b0809700c1 0x2502672c2350c11 0x198c2b5494184a6)) (q (w 0x15bc333836299cf 0x11dc1c44ce98ada 0x198c2b94ceb8756 0xbfc4a44ced8bde) (w 0xfc0c24cef85fa 0x33ce2a2820f19e3 0x1a943278cf58a8e 0x33de37085bd128a)))))) (q (q (q (q (q (w 0xfe434c83a706e1 0x42427f4cf98b5a 0x31c4884cfb86ee 0xb3e16781209223) (w 0x3e467ec9070555 0x85c16581f699ff 0x2f5a165c6a90d4a 0xa1a5ebc8cb001e)) (q (w 0xa4214cc0cb0532 0x10b4609486b90d6 0xb3c09c4c138cca 0xb3e170869c8273) (w 0x5da680c5cd0a95 0x1c0c39680fd16ba 0x1a7a681c7410e7a 0xfa43034d05840a))) (q (q (w 0x34141474d07847e 0x13422a4d0585c2 0x1912684c0fd055a 0x12544b94d0b8cf6) (w 0x343e2d38ae69a1b 0x14da688c4b908a5 0x24ec2294d138b4a 0x345625886a49277)) (q (w 0x5660ac82b11011 0x20262f7866313fd 0xdc2030c07d00c1 0x1ddc3bf4d178752) (w 0x175c25c86c69a33 0x347632884689a37 0x130435c4d1f8d96 0x198c3624d218cf2)))) (q (q (q (w 0x13ac33289709a47 0x349e07784689a4b 0x34a62b783d919d1 0xd8a695c1450225) (w 0x34be2b68d2d87c6 0x1fa2698c5d70c2d 0x3e467147e981c2 0x34d62f78c169a67)) (q (w 0x17424acc2d712b1 0x270a69bc3c10432 0x34ee2608d39869e 0x293269ec6510889) (w 0xb5c1474a4d81ae 0x35062fb8aca9a7f 0x147a6a1c25514c5 0x18ec4bd4d4587b6))) (q (q (w 0x34d24bdc089078e 0x1d9c5c64d358afa 0x18dc1ee860a9a8f 0x103c31b4d498c5e) (w 0x12cc5574d4b8b86 0x109c2358ac8955f 0x353e24a8c649a9b 0xa4a6a8c0d70455)) (q (w 0x20340ab815b0fd2 0xcac3c5415782b2 0x56e195878682b3 0x1e22292c32b0a49) (w 0xf0466c432b8656 0x1e262138c608f0f 0x20223c5c6d31921 0x1b6c56d47e98d9e))))) (q (q (q (q (w 0x1db6138876c9013 0x24e22b3c65f0acd 0x197462a480d8cc2 0x2b6e32f8c5e9273) (w 0x33aa030c10100c1 0x12b43f94c558b2a 0x30d60088c348fe7 0x2f525a5c6851695)) (q (w 0x165458d4bd5818e 0x2f863328be09637 0x2c72061c1fb0185 0x131c1ea4b1d8716) (w 0x15bc324857287ab 0x15ce2158b168adf 0x33da58bc6cd1695 0xe8c5d84b4b8b06))) (q (q (w 0xf561f883d49763 0x26a2630c16f0455 0xb845ca49a98a46 0x2d42648c15705b6) (w 0x30825a8c15701be 0x1aa435683ad0ca2 0x2d6e00c8b5a9843 0xaf405d855d1321)) (q (w 0x6cc149828f0442 0x65413b898b055a 0x7f4147499182ae 0x65413b89910366) (w 0x264400f82929323 0x6540da832504ee 0x2c342cb816f0a46 0x1cf42d585ea9323)))) (q (q (q (w 0x33660ab87b90b2e 0x6d2675c1750525 0x263267bc19700ce 0x9a431b4d538da2) (w 0xee435642698b8a 0x355e1f683769aab 0x338a6acc1951585 0x3cc22a4d5b832a)) (q (w 0x357e1a78d5d8842 0xaac0cd82bd1815 0xaa26b0c157055a 0x156a6b1c2bd057e) (w 0x88c11089e993d2 0xfc2a083469acb 0x35a61a785589acf 0x3e40874d6b8a46))) (q (q (w 0x1a143698d229adb 0x1c5645987149a47 0xbe62e282f90d59 0x35be39f87990995) (w 0x14d26b8c34f08a9 0x35ce31f83370b52 0x35d607d827f0559 0x5e26bbc2290bd9)) (q (w 0x5242804d7983f6 0x35f625084011af7 0x2a426bfc4a10d3d 0x29a24d2c5a7134a) (w 0x29a633185750b3e 0x1c4087802706f1 0x3e422b834b189e 0x643e54d8182ae)))))))) (q (q (q (q (q (q (q (w 0x360e3ef8015001e 0x26326a2cd450a31 0x11fc27d4d858d9a 0x8a430e4d8788f2) (w 0x18ec6264d89843e 0x362e2358c5a989b 0x2c6a53bc30b14ed 0x363630b861d0402)) (q (w 0x11826c7c47f0efd 0x11826c8c05b00be 0x2fa26c9c05100aa 0x5c00584d901fe) (w 0xea42d589489b2b 0x365e0ab85390a6e 0x366633f84c50d71 0x25226cdc9030d75))) (q (q (w 0x36760ab84c5098e 0x13f26cfc6550889 0x29f26d0c4ff0746 0x55c4374a7d82ae) (w 0x2bae0ab8aea90df 0x1a37bc1570ded 0x55c37d400782ae 0x1c160ab87048df7)) (q (w 0x1c0a37ec1570df9 0x55c3a0470382ae 0x1d0e0ab87428e83 0x1c0239ec1570e79) (w 0x55c39c470182ae 0x78e0ab81e28e73 0x2c1a47fc15711fd 0x55c4a44b0782ae)))) (q (q (q (w 0x2e560ab8b949293 0x2cd25e1c1571785 0x55c1e84b3582ae 0x2d660ab8b5887a3) (w 0x302a578c15715e1 0x55c6274c0b82ae 0x33be0ab8cee989f 0x340a435c15710d5)) (q (w 0x1cd40cf415782ae 0x1ddc3c94d038e06 0x368e38187408f27 0x2c26d2c3530abd) (w 0x1c0c3974da787d2 0x36126d5c1771b53 0xffc30e4d858cba 0x197432f88c69b5b))) (q (q (w 0x3c00a87c49b5f 0xe226d8c8a50032 0x19042ad4db38e0a 0xbfc4c54db5855a) (w 0xedc6aa4db78336 0x36e60b782929aab 0x27726a0cd411859 0x34c53949dd82c2)) (q (w 0x1cec3c784a481a7 0x118223ec47d14e7 0x36aa6ddcbe906ca 0x36ae1478291004a) (w 0x36f610b820d0641 0x177c35c83c90c2d 0x37060b9828e9b7f 0x199c0d183610ae1))))) (q (q (q (q (w 0x12fc25d877a9b87 0x371e33c88fa9b8b 0x235a549c18d1525 0x9dc6634dc98616) (w 0x372e0b781b8998f 0x37362ce85a30d4d 0x290a6e7c18d0ae9 0x16842cf89bf1526)) (q (w 0x374626088e89527 0xffc3ef82711195 0x12843ff4dd38802 0x375e17187fe9bab) (w 0x15b26ecc05506c5 0x17c2b54ddb8aee 0x37762d0859f0ada 0x69a6efc07b1ad9))) (q (q (w 0xd846594de18382 0x9dc0ca82a89967 0x37966e688d29bc7 0x1bfa6f3ca7d0d75) (w 0xe5c1c8859f04e2 0x6540db46ff8b3a 0x37ae0ca8a429bd3 0xde453cc16714f1)) (q (w 0x37b62d0859d0372 0x198465784270fe1 0x16742c785469bdf 0x16bc4a44df18b42) (w 0x210c1218dea9be7 0x37de0ca89c69beb 0x19743614df981f2 0x6546994dfb8db2)))) (q (q (q (w 0x265e0ca89969bfb 0x7c446987611b99 0x380635b82ae9bff 0x18726a7cd4f12e5) (w 0x1862701c5d90806 0x169c67184570aae 0x2254469871501f2 0x199425c86a70a8e)) (q (w 0x380c46b86c30d8e 0xc7c0e781c50636 0x16742cf85a30486 0x9ac6c183130b42) (w 0x232c1c8839b072e 0x1ffa0e2cdf504da 0x37326fac29101c2 0x7c446987610da6))) (q (q (w 0x381616d896e9c07 0x2932703c34f06e1 0x372c42d4a4d892a 0x15e438a82430566) (w 0x1ec1cb83910736 0x71445f85811086 0x382e0aa851e9c13 0x38242b68ddd037d)) (q (w 0x22fc32f85a10b3e 0x198c36141bf838a 0x9ac05189aa9c13 0xc4c1cb81f1034e) (w 0x15c02d813e9357 0x26ae25c81531356 0x34ca706c3490add 0x63433388950982)))))) (q (q (q (q (q (w 0x16842cf856f0ad6 0x1dc13587de9c1f 0x38464df83771086 0xffc70883491c1d) (w 0xe446d886ff1196 0x382446b839b072e 0x167c18981c5117e 0x290c42146ff8b46)) (q (w 0x16404880ae9c27 0x634674800900aa 0x9ac0aa88431486 0x18b446584030fbe) (w 0x90c37f8e1107da 0x16741cb839103d6 0x167c0e288bf0b42 0x26ac45246ff8692))) (q (q (w 0x225407c8e0f19c6 0x15bc2b5818d0cce 0x382446b85a10dfe 0x167c18981c5117e) (w 0x54c09f46ff8b46 0x69c25c805b00ae 0x7c40c681c119c6 0xa8202bc0f90626)) (q (w 0x55a4d5c64d0636 0x5bc0b480db05fa 0x26ac42d8277198e 0x35b40b380d7004a) (w 0x210c0c7807b0372 0x21dc2c9824304d6 0x71445f8e0911ae 0x26ae2d1859f0626)))) (q (q (q (w 0x385608881450ffd 0xe5c1cd8d8300ee 0x26ac7094e178722 0x15c2ba8e1704d6) (w 0x22fc2d0824301f2 0x15e37f859f038a 0x7060c681c11c25 0x15c17586670aea)) (q (w 0x71445f85a10486 0xe5c1cd86ff0b3e 0x90c0e040578722 0x15d433384728383) (w 0x22fc2d080570382 0x6fc37f859f038a 0x10840a28b3480af 0x3e44fc8d6d0222))) (q (q (w 0x64c0b7846b112a 0x1dc38b81b70372 0x15dc6c188430e2a 0xe44121827104da) (w 0x22fc43b839b072e 0x29e41ba4717838a 0x26ae2c8807b0372 0x100c3ef826b1086)) (q (w 0x229438b8a799196 0x15c1a48e111ba6 0x1bfc2d0859d0486 0x90c53c4057837e) (w 0x1bfc70885a10b3a 0x2ad44694717837e 0x225253cc4950962 0x107421384b908a2))))) (q (q (q (q (w 0x14cc53c843f0a2a 0x1dc4e981b9066a 0x15dc6c188430e2a 0xfb438b827104da) (w 0x382446b82431c22 0x167c18981c5117e 0xe5c1cd86ff0b46 0xd2438bc0570722)) (q (w 0x1d0c2d686949c27 0x25cc49d820719de 0x29e4258849511a6 0xbf417f841f0a3e) (w 0x12e467f845302a6 0x3e446b88770b26 0x44403b8d8294f3 0xe5c1c8814302aa))) (q (q (w 0x29e428e4d838736 0x37b253cc0f91b06 0x210c2c88d8380f6 0xfb4315841b04d6) (w 0xe44121834b14f2 0x71445f8e09072e 0x6fc2d1859f0626 0x15d46c88de0837f)) (q (w 0x6fc175866709b2 0x16840f88e130e2e 0x1bfc2cf81c5117e 0x15c1c883970736) (w 0xd246e98e1080af 0x16842cf86670aea 0x234a0dfc1c5117e 0x360424a849d0d4a)))) (q (q (q (w 0x16742c98dd309f6 0x3e4229841f10ee 0x22fc70488d70982 0x168c2cf8313038a) (w 0x36c40e081bf112a 0xe441cb839b00ae 0x16744d540578dfe 0x15a0dfc8430b42)) (q (w 0x5bc42d4057863e 0x16842ce85448383 0x151c6788544838b 0x16842ce81eb0737) (w 0x1bfe35a86448c57 0x114a38bc3450a95 0x198c61649ab81f6 0x266e02c899a94f3))) (q (q (w 0x33c601e80c9065d 0xaa2438c36110e1 0x2cbc4fc49f793ee 0x362a6e9c0f91b23) (w 0x109c6324d8b884e 0x135c3654de18962 0x11426f6c59f0b46 0x81c29b4e11883e)) (q (w 0x19946434e138406 0x26c2643c59f0b46 0x1b5c52049999332 0x2a061a78a809c2f) (w 0x2a7e1ab80fd153d 0x6e2396c72d0e79 0x17c65c4e1980f6 0x386e3a187c09973))))))) (q (q (q (q (q (q (w 0x69a70ec5dd1291 0x377632f856d1bba 0x1ffc45980e112d9 0xadc42d862b1086) (w 0x234c6e682d71bfe 0x387e0b7875492db 0x16840f8859f1bb9 0x38862d38e1e9bbb)) (q (w 0x377445f862b1166 0xacc15b885b1086 0x18bc465896d0c57 0x25b62ce859f00ae) (w 0x297a6eec6790d35 0x33ec22b4e2381f2 0x232a67dc3ff069e 0x1b9446986ef0c56))) (q (q (w 0xd3c4df462b92da 0x38960b3829692db 0x37ea713c34f16a5 0x167c2d188d71b92) (w 0x37ee6ea86989b93 0x2522714c1470ffd 0xffc4924e2b857a 0x12de25b843e9c5b)) (q (w 0x38be0b8833b0a71 0x13f2718c77b0dfa 0x16a44a44e339baa 0x29345734e358b56) (w 0x5bc2d38293109e 0x216c0ca8a16949b 0x22fc459807b0566 0x16242be85831086)))) (q (q (q (w 0x373271bc62b1196 0x9dc31586711a7e 0x216c15b884302de 0x29344694d3f8566) (w 0x38dc31586731a7e 0x216c13b82b71086 0x51c4d84a4d8566 0x168c35284950ffe)) (q (w 0x18ac71b86710b3a 0xa1c0678c349a7f 0x234c69088951822 0x16840fa85a31a7e) (w 0x1764159866d0ce6 0x15e445f8dc91c6e 0x19b63158a4d1166 0x282c44a84d91bdd))) (q (q (w 0x22fc0ca866d114a 0x9dc52688b30af2 0xacc15b885b1086 0x18ae3158673072e) (w 0x3822336c05906c9 0x167c36e85a30616 0x293616b8df49417 0x37542804c119b9a)) (q (w 0x34fe1f688a51c52 0x199425c8d391129 0x168c18586c30d8e 0x1b7450588bf0b3e) (w 0x13ec24b8d809417 0x164c6ff80010982 0x1ec1bc833710ee 0x32446f24d399166))))) (q (q (q (q (w 0xa3c0dc818f05ae 0x216c0b78277142e 0x235c03d85931a72 0x15fc42183ed1416) (w 0x29445285771166 0xe4431983970832 0x16742cf80570c5e 0x34fc6ff4d399196)) (q (w 0x360623584609a7f 0x3bc07c889509b2 0x373617d8cc69b93 0x37261a48dc91c29) (w 0x210c03d83ed137e 0x167c31984150fbe 0x15fc69c80570b3a 0x1674465859f0c5e))) (q (q (w 0x1c45784d3980ae 0x155c5c683771bcb 0x262c56888ef0556 0x37d613b88770b26) (w 0x37fe07180db1815 0xc8416b82911b82 0x53c6fa82fb05fa 0x19e45fd8db70c8a)) (q (w 0x216c13b8c1111a6 0x161445985231a7e 0x10641f688770b26 0x22fc4528a0b11ae) (w 0x167c31983970c5e 0x30461c880570b3a 0x1d1c17e8b270df5 0x35941278029172a)))) (q (q (q (w 0x6d41bc835303f6 0x65403d89bf036e 0x10640528c111086 0x21dc2c983970722) (w 0x15c45f863307da 0x282c46b859d0b3e 0x288c3ff424f9196 0xfb46e483768723)) (q (w 0x18cc20a87df00ee 0x10662ce859f00ae 0x6123efcaf10e79 0xb5c1484c118076) (w 0x34e420c824e9a7f 0x80c39e424f9196 0x41c578822b0522 0x9dc43b859300e2))) (q (q (w 0xbfc17e83770833 0x33a40c6898b055a 0xac442d82771b86 0xfb42d083970b3e) (w 0x225433388710692 0x7c47078349138a 0x167c02b86310b42 0xe5e50588d70b3a)) (q (w 0x432438c49709f5 0xb846e04ce981e2 0x252453e8c369a73 0x361c6fa82fd1a72) (w 0x164c291864517f6 0x19e46db827710ee 0x41c7028418986f 0x36c1708d608833)))))) (q (q (q (q (q (w 0x74c0b3822b051e 0x1c420c82ad031a 0x71419a837900c6 0x9dc6db8c371166) (w 0x21dc2c982b110b6 0x167c02b863107da 0x22fc50588d70b3a 0x40e041c5872e)) (q (w 0xcd40b3854d1166 0x34ec03d8379036a 0x22fc0e28843032a 0xfb450588d7072e) (w 0x16742cf80570c62 0x7061c8885a80af 0x234c37980571149 0x1e0202bc8cb0dd2))) (q (q (w 0xe4446b41c58e0a 0xe5e158885a8723 0x282c37488d30722 0x36ca1c8c6f3114a) (w 0x704469441981b6 0x229450588d70dd2 0xa3a0e0c8cb0de6 0x32445ca8c3784f2)) (q (w 0x34e63b883589923 0x1c3c5cccb991729 0x59c0fd854b066a 0x6546f48d65036a) (w 0x16742c9854f0b1a 0x232c50588d70b42 0x3586421807b0c56 0x107c2f48bfb1309)))) (q (q (q (w 0x2714229834b0c7e 0x3484474822d01f2 0x15dc45980010982 0x210c0e08d61117e) (w 0x15c43b85930722 0x282c46b86e911a6 0x93c46586f3114a 0x1c143b5833c80af)) (q (w 0x136423585168383 0xe460618da2849f 0xd3c20f84c508a1 0x1ea638087a89197) (w 0x2b023c1c783080d 0x14021abc19706ae 0x282e1fb8379074e 0xfdc19b8bcb0a01))) (q (q (w 0x168c3758d149797 0x4ac3ff4d158b3a 0x169c33c86991522 0x15c4528d1511a6) (w 0x370623b8a729ac3 0x1d046e4c7270299 0x1ec55f81b90406 0x1a6434d812b057a)) (q (w 0x1ae42f08d830c1e 0x234c33c859311d2 0x210c02b88a51a2a 0x19126facd611166) (w 0xe24382815904fe 0x131422580250ef2 0x15d433388951ada 0x151c0df8349009a))))) (q (q (q (q (w 0xfe40c681b902ce 0x360c1e48a4300f6 0x164c2cf88bf1bea 0x183443b85a10b3a) (w 0x229468a88d30cf2 0x22cc42180570c56 0x59c70c41bf9ac2 0x18340df854f1be2)) (q (w 0x22cc42180570c56 0xf344df41bf9ac2 0x25cc09387fe9beb 0x35b406b8445092a) (w 0x15d43258667112a 0x152c0b381b5031a 0x26fc1bc8349066a 0x16742cf88bf00f6))) (q (q (w 0x229468a88d30b42 0x6545de4e0f9166 0x37c442181671c2b 0x18ac3068e0f0a9e) (w 0x15c4218d611166 0x4ac1d18dc09ac3 0x1ae46df86990d36 0x6fc6b086130c2a)) (q (w 0x234c33c88770b26 0x6fe02b88a51a2a 0x35861e485df0c39 0x169c3078d831165) (w 0x126c3ff4d8380ae 0x370643b85931292 0xe8c6e082e50ffd 0x1a6434d861f057a)))) (q (q (q (w 0x1ae42f085df1b06 0x3454469867911d2 0x2b426e0c84300ae 0x34544698d83167e) (w 0x2cfe42188a5037e 0x29cc16e82e51291 0x187c23b85e10746 0x2cfc34c869b0c32)) (q (w 0x21dc2c98dc11ac2 0x229468a88d30cf2 0x112c4df4b3f80ae 0x13244b681590c8a) (w 0x1cfc4a487990586 0x164c4b984770ef2 0x1854124824510ee 0x1ae456885a70b5a))) (q (q (w 0x234c33c8b3f0c22 0x15c42188a51a2a 0x44c037870292db 0xa241738b511682) (w 0x1c043a880e70572 0x164c4b682bd0e82 0x92412281bf10ee 0x234c59f861115a2)) (q (w 0x210c02b88a51a2a 0x185435c8df50c56 0x345446986790c22 0x210c59f8057114a) (w 0x25b614482b8837f 0x1d4434c849b05ce 0x19e434d82bd0e02 0x164c3158d1511a6)))))))))) (w 0x1683 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,729663412976517148),(21,5369266217),(22,62871669684270893737582734),(26,66800826099900788803485832),(35,901258132033129809413424119852),(41,9076843046387410083975),(43,1925232),(48,1040449722765156487),(67,68725651497020),(68,572024229395554336),(74,846776247694688277),(85,7181475876),(94,117654254436385),(97,68726255132717),(104,12081062043),(105,14161494171),(115,2751725575),(141,5719867316400044381368080398434316),(150,56631627014151),(151,9298167939327409668244),(156,67103426629303556386209934),(171,144296340689158281091032394228289358675972),(172,222108194734179),(173,218259904036963),(174,120960709066900),(187,10773348923201055662084),(188,10773348927599370608644),(194,810742502202318980),(195,1026915284316102788),(196,1026919682362613892),(197,1026919682631049348),(207,10847144907794660253702),(211,95668787273862),(214,225202523840102409),(215,37782953708079925550268453),(223,1058438279932518496),(224,30225949706249592599789572),(226,27204004155144888637243396),(237,13221101609),(241,1806001728584532012),(255,184668476852469765),(261,563012083211083824),(275,3355828239),(277,3557064724),(295,1013430876867526816),(308,77380587593332631719485585),(323,102266662445202),(332,12483715221),(333,8707908163813707849909),(352,53881573187643),(357,633901773896631326170330546338),(359,563017029805056045),(360,1144046262788087982),(361,1108009767241474203),(373,981902380337037398),(374,1053946228801650850),(376,9335106447525834768546),(380,9445872508950931742893),(401,80273342496835),(402,67),(403,77380144848956864620781744),(405,216060880781411),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(414,1459221259950268420),(419,125358017388676),(427,463926292795170823),(428,12027736550504854511622),(433,117661570228358),(434,126457663250566),(435,126458200121478),(446,53331616120840),(452,15053020595190753755202),(454,923326993851793540),(456,20771337619641134942900394858547036164),(457,932334193106534532),(459,15771967540),(460,986377388634980484),(461,71335183677961894102401192),(462,119860593524899),(470,77380587498732848476881044),(488,19949194611138482535448580),(490,69826572378191),(491,120960776290373),(506,108312969494662),(524,2150158270771006118239077111218180),(530,1751949738842415122),(560,999917878962077846),(563,103907406004253),(574,262472305979617089645590052891),(578,4685896383670841393178),(583,9445746396066468855963),(584,120411020026004),(603,76170591758970140002713796),(658,213861857525859),(660,15436906723),(662,9408947493957323702462),(664,999917878962077831),(686,56631425687559),(690,616568497283720817802066059390),(691,9187550532977523703905),(692,594278926303732231058777817224),(695,1071984270166769830),(697,125358822563987),(731,13429734148748914294828),(732,13429788193594314162220),(733,13429788191944442740780),(739,633898146676441616215547707565),(744,1080994217999302828),(745,1135039063399170220),(746,1135037413527748780),(755,13503584177088541540430),(756,13503521126143398363182),(757,13503584177088541343790),(758,13503584176538181550126),(769,1144046262788341966),(770,1144046262788341934),(771,1080995317645164718),(772,1144046262788145326),(773,1144045712428351662),(789,2040043),(822,126457663250575),(833,2271899778577775274351287710793772),(840,1144052860663316666),(842,15053047628335000698926),(857,999917878962077719),(867,1153061708313116862),(868,125355601207437),(890,1148555360443678942),(891,1751936540138848260),(892,53332622934045),(893,1769950938648330244),(894,1787965337157812228),(895,4685914399718014181426),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,4686022496006487916625),(901,123314344747334449559617602),(902,1108007568553853078),(903,6510116881),(904,972895727079120967),(906,1026940575633997924),(907,1062975421308764293),(908,8523702366),(909,9445881522748665594029),(910,3219739),(913,3350811),(915,3318049),(917,3219749),(918,1319612968828518444),(921,3252519),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(933,3285297),(935,3350833),(937,9297974246605583335548),(938,59380540940324),(941,90712930852872),(944,103915996954748),(945,129202415255684),(947,3252549),(948,3318085),(950,140203907317905),(951,14462706768234515324934),(952,3252551),(953,9445872497403442266260),(954,91820294217736),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,1801489334743490578),(960,1837518131762454546),(961,2271892347914856037619194541916176),(963,138554573168781),(964,136904097587350),(965,140204712960173),(966,90716957876292),(968,3219805),(969,12876304794493026664514),(970,3318109),(975,80273342496875),(976,77078097884013042943230114),(977,3285359),(978,756685010740740136),(979,1026900988382969956),(980,1643872141999194156),(981,1134987379439861884),(983,77380550740384577997488252),(986,1143994578694602878),(989,1080944183911415920),(990,963850593599782998),(993,1035908187637710950),(994,1008886589873487968),(995,810728206269186100),(997,657604719426961424),(1000,77380144848956864486310063),(1001,80273342496796),(1007,32038969451239472898433028),(1012,1148557009375518910),(1016,609136020754362200886062203014),(1017,1153060609002791128),(1028,9408924968811891458255),(1030,1121520016703504534),(1032,77078097884015242771832994),(1034,486444288650321940),(1035,138003475005636),(1038,55530034888709),(1045,14610325770565971460142),(1047,1144011620587798544),(1051,1031448572636463213),(1063,486444289657053225),(1075,454900949786730537),(1077,2150098844208105591415719610859524),(1079,2150098844208105591415721020260358),(1080,563003286044237904),(1081,1117012568181407864),(1082,56631426277455),(1084,486444289120182308),(1085,9445872513899875238061),(1087,77380587633869427754893516),(1089,1116972980930379896),(1091,77380587588826834210062484),(1093,56631627382820),(1125,69825901322327),(1127,1035926876180766772),(1138,56631157776466),(1139,463924093772251215),(1140,69827377741886),(1141,633902378027499746207540281506),(1142,1148546560659128482),(1143,69825297276990),(1144,9408852908468805959840),(1145,9408812373322977894598),(1146,56629546762262),(1147,56631157776406),(1148,172881056695185275556332245608118544809988),(1149,572024230469492798),(1150,1153061708313116883),(1151,14647138180723541983236),(1152,2147663889),(1153,8254898198),(1154,1013432525396541492),(1155,51682885394454),(1156,9445872506202152960148),(1157,4161183766),(1158,1153061709319864540),(1159,7969804170247281492020),(1160,999887088206897294),(1161,1148557009912430812),(1162,8744567407048492089396),(1163,141303955292256),(1164,1153060609405583580),(1165,138549270642784),(1166,128655679652002),(1167,60480052568134),(1168,140204712886460),(1169,136350247354464),(1170,572010485164728400),(1171,77077913186856835860447374),(1172,12950091770787864870978),(1173,1148557008301686972),(1174,140204712886453),(1175,140202833838296),(1176,9408979025203304399064),(1177,7181475908),(1178,141295700902008),(1179,55530907795492),(1180,1148555360644874430),(1181,572017632124526614),(1182,1153060609606779061),(1183,1153061709319864508),(1184,1053944579265732770),(1185,136905774579798),(1186,9445872508951536042172),(1187,1153060608666992819),(1188,262470492037476332793191841836),(1189,9408979020804787773602),(1190,896315842521899142),(1191,120960776331412),(1192,140202833264782),(1193,55529901023268),(1194,633901773306272447823716139170),(1195,9445872508950931939516),(1196,1153060607592603709),(1197,69825498669118),(1198,9335052421375286984858),(1199,77380587521269540660576461),(1200,140204712927420),(1201,572019281996005438),(1202,9445881507354093682848),(1203,454896551270432809),(1204,563017031214735452),(1205,563017030140600349),(1206,16644374581),(1207,4026966036),(1208,1108009218291196054),(1209,69827377725500),(1210,9076816018191838306482),(1211,68725651243059),(1212,12818202662),(1213,4685909891720273322016),(1214,62128917299232),(1215,572019281593294880),(1216,1139547611433074904),(1217,563000534983155732),(1218,13540387581146570522690),(1219,2271904730338006202848682145497134),(1220,13221101638),(1221,4161183782),(1222,9445881522749001547998),(1223,69826370846779),(1224,56631627259945),(1225,623994323983129723818510745796),(1226,310770916827136005),(1227,463926290513526825),(1228,7748515297856420847648),(1229,549711271242537766875483488391),(1230,11207589910),(1231,623994323983129723818510745733),(1232,563012082606932016),(1233,4026966052),(1234,563012082606768164),(1235,103912238432364),(1236,463926291520200745),(1237,51682885648403),(1238,5132058759699407531524040141357188),(1239,1153025970023956541),(1240,62128917282848),(1241,9445818464106941382829),(1242,140754200363223),(1243,563017031214342189),(1244,1148555905367113890),(1245,10133700616),(1246,62128917102633),(1247,5369282601),(1248,109408991060009),(1249,6308945990),(1250,69825498636358),(1251,3557081110),(1252,118761349423125),(1253,508960090515308561),(1254,1153024870445277344),(1255,5192920853161189796119410466226348),(1256,22542136033297),(1257,4698177577),(1258,9335169515515287289976),(1259,10133700628),(1260,563017029805252677),(1261,8892262985418631422092),(1262,8634116660276118233255),(1263,77682671415708311308050484),(1264,9076798003793396162710),(1265,1044961022798503973),(1266,9408947487359112798355),(1267,7584096323),(1268,60480052248614),(1269,67627213692996),(1270,9194176532),(1271,92370050818182),(1272,56627600588808),(1273,11275468809),(1274,9335097462319832473764),(1275,69825297104934),(1276,5839142982),(1277,963849490866184201),(1278,2147549191),(1279,9445881522749001547966),(1280,12818104342),(1281,563017029805285453),(1282,29139205685253),(1283,2147647493),(1284,131948911960085),(1285,53331481591816),(1286,47833453740054),(1287,5839044646),(1288,1044961022799282309),(1289,67103426624814251081089166),(1290,2751725590),(1291,454892702174330888),(1292,68723033743380),(1293,68723033915421),(1294,8389042205),(1295,139646433468469),(1296,53329870954518),(1297,572025878662783005),(1298,572010485164728352),(1299,6510329873),(1300,2751725588),(1301,999903581619470359),(1302,120960373522453),(1303,55528894308390),(1304,9371909852130196578344),(1305,572010485097619526),(1306,810716658913746996),(1307,1148553160883421371),(1308,311992929939422362203222278210),(1309,572024230469419055),(1310,1008885487810977801),(1311,1153058409375654104),(1312,1153058410315186401),(1313,3221561382),(1314,139646432878613),(1315,1143983578611621938),(1316,8560320698774472663204),(1317,1044961022799618212),(1318,129205300273202),(1319,68010194893611054185111712),(1320,59380406312996),(1321,1044961022799282285),(1322,123151745196053),(1323,118761685811348),(1324,8855473082259450224692),(1325,9445818464106941358256),(1326,60480052420678),(1327,495452589698629654),(1328,62127104729096),(1329,7674638264415596716168),(1330,572024230469492830),(1331,1121523316177813670),(1332,631419243840446821342454792354),(1333,74357239914028594649227462),(1334,123709488136340),(1335,9076811514592278274246),(1336,1108004270018969750),(1337,262472305979671133941301526556),(1338,1153054008510218385),(1339,1153061709118619873),(1340,1148557009174192318),(1341,60480052568102),(1342,314470321470415540720478142508),(1343,77380144799411771899838671),(1344,56631157776422),(1345,60480052314153),(1346,572019281995808809),(1347,67627347927110),(1348,69827377872990),(1349,77380144799411771631329440),(1350,9445746394417134698656),(1351,77380144799408473029337248),(1352,563017031214735420),(1353,9076856557176493572137),(1354,118760410349661),(1355,62126970511368),(1356,62126970707985),(1357,8781505959783715618961),(1358,9076843046387409543207),(1359,56630687612935),(1360,1153060608667295932),(1361,9445872513900143747260),(1362,1080981565830127687),(1363,9335137994716412084412),(1364,572025879736934494),(1365,9445881518900173889726),(1366,13221101576),(1367,77380587521266241387331744),(1368,130303671771268),(1369,9408911461862038323366),(1370,69827377856604),(1371,8892371100950437871782),(1372,43985028849681),(1373,9372026932528314458153),(1374,572019282331623472),(1375,62129655119889),(1376,56631627399206),(1377,56631627538470),(1378,999917878961684551),(1379,8855473062466562695209),(1380,1139534415280095380),(1381,1139539361270186146),(1382,9076870068535266418886),(1383,77380587633865579531305157),(1384,69827377872958),(1385,633902378211998707191070949538),(1386,9445881518899099295766),(1387,77380587570812985120686244),(1388,633902378211967181993612247202),(1389,9224493560170953719986),(1390,62125158727697),(1391,120960373129285),(1392,4612194980714644938793),(1393,131400163344446),(1394,6936791013411459964949),(1395,563009333827960868),(1396,62128917086216),(1397,2150190453584585897409895756611588),(1398,9445881522749001416894),(1399,1053944579265675409),(1400,218257487486980),(1401,69825297104955),(1402,572019281996062761),(1403,123314603042287727034376258),(1404,1085494518219399313),(1405,508963389318750249),(1406,16912310332),(1407,572025879736918076),(1408,9261373529272213880982),(1409,1117010915222388856),(1410,14314948152665208881180),(1411,37782916774036839080493084),(1412,17594132267013),(1413,999917878961037335),(1414,60480052568105),(1415,1026939476390346884),(1416,5030646720749273539747878333120678),(1417,572019282331623504),(1418,7584178224),(1419,1148557009912176828),(1420,968371786755506323),(1421,307042076661112988414421516332),(1422,138553499295951),(1423,9445872508951535780027),(1424,17114833111),(1425,572010485097168925),(1426,4160929811),(1427,507923),(1428,9445881522747390746814),(1429,633901773896658352168154661036),(1430,77078171589914098054824056),(1431,5570543638),(1432,1153060607593251003),(1433,7674777876553801015436),(1434,19949194611137382822494212),(1435,5192923331761462141452026243301538),(1436,13221019656),(1437,125358017388709),(1438,108313439215748),(1439,1058438279932411952),(1440,4766923380655391353999247985197100),(1441,56631426072617),(1442,56631627399209),(1443,140754603065566),(1444,140754603065439),(1445,76473745654667421699965096),(1446,77380661434360918045065336),(1447,1117015317564457080),(1448,1823994134915096582),(1449,572019281996062790),(1450,69827176046639),(1451,8523227183),(1452,4649056922774018572332),(1453,8634058124478226407589),(1454,27490542338055),(1455,1144034165945630846),(1456,1148550408748531872),(1457,1148557009710989502),(1458,130299712094288),(1459,1153061704957296800),(1460,7584178256),(1461,138546787393569),(1462,120960776290325),(1463,67076786634811),(1464,1153024870512328767),(1465,8389484636),(1466,563003286043754525),(1467,8634103167071704154309),(1468,70730573144656898392965268),(1469,68725651243067),(1470,68725651234845),(1471,9408965508355497582782),(1472,990891432280555627),(1473,140204713017532),(1474,633902378211985201893505482950),(1475,9999482888),(1476,122408425186410819356295234),(1477,141295700902000),(1478,119688342092277903713206338),(1479,53331481886728),(1480,77380624248099210146070544),(1481,13355319304),(1482,33853833920188962826453008),(1483,486444287844851717),(1484,314470623812366244741155962896),(1485,136903963369620),(1486,9408979023553701462238),(1487,311992929939435873002104389698),(1488,119687567288490562035482690),(1489,1148557009375502556),(1490,1148557009912430780),(1491,13503584177088541343783),(1492,122602056712224),(1493,27491079413798),(1494,122603130593312),(1495,3288719382),(1496,68726255394893),(1497,1080987069898653895),(1498,1085496165540438178),(1499,1135029716073300092),(1500,77380661380308928101482672),(1501,59380540940356),(1502,2751774756),(1503,1153061709319864501),(1504,55531578957860),(1505,20605184100368234123130393486312914948),(1506,141295566585923),(1507,9076798001593969721415),(1508,9076798001593969074199),(1509,454917444944371744),(1510,9445881516150925017278),(1511,121504558719084),(1512,549493036112404503),(1513,99515802632220),(1514,968373435821629468),(1515,1080983771162443888),(1516,68726725247067),(1517,9076770979996205965510),(1518,74357498236005667501834374),(1519,633902378359595187678180262094),(1520,633902378470248625024578281678),(1521,8191327264457340993574),(1522,1144052860663341242),(1523,4685981960860659916841),(1524,69823657410009289765077124),(1525,9371914346387263750270),(1526,1153061709319905485),(1527,7674638264415596716172),(1528,8892267488468502978700),(1529,8154348193072454975652),(1530,1144046262788169902),(1531,53331616104480),(1532,756673463385301032),(1533,68726255534157),(1534,130307430326404),(1535,52232171675716),(1536,463924644199129120),(1537,2990405),(1538,8560081976655523119113),(1539,56629009989679),(1540,56628204453895),(1541,2150190453584585924434242635448324),(1542,98414478770258),(1543,7674638256168252850309),(1544,810742502202318997),(1545,1148538315999994054),(1546,68725651431484),(1547,9408961004756541432034),(1548,131407076188294),(1549,131407277514886),(1550,4746640985561912119879232652591255),(1551,68725987065885),(1552,77380587539282837779161236),(1553,9335178533710866424028),(1554,5192923331458787924176897320837268),(1555,9445872513900143747292),(1556,9408924973760431661218),(1557,633902378359595183829352505478),(1558,1148557009711120574),(1559,508966138030718993),(1560,508960090381090833),(1561,74357424381469331744276614),(1562,9187514495383337353363),(1563,32989308690468),(1564,62129319985231),(1565,1049447026616762533),(1566,120960977502356),(1567,8892375604550803300525),(1568,572025879736918108),(1569,1062977070912282788),(1570,1121526065091354820),(1571,815243901531111464),(1572,97314363261036),(1573,1121527164602982497),(1574,572019281391935567),(1575,262471701406067351385574752260),(1576,56630687957000),(1577,1148557009912316094),(1578,15053034108739421585474),(1579,7583858705),(1580,563003285842878496),(1581,1139534415280095428),(1582,1153060608667254995),(1583,9224480049372071608498),(1584,55528894308372),(1585,9187491980684071469216),(1586,120960776290437),(1587,53332488618013),(1588,1153060607324987597),(1589,8187830325),(1590,1121523316177100897),(1591,9445881516150320775343),(1592,8302034753247350751377),(1593,76473450434700800018350225),(1594,9445881521099398504670),(1595,69825498636355),(1596,5839020054),(1597,9445881514501254799550),(1598,9445881516150522241214),(1599,140204713017569),(1600,548872),(1601,55529833930793),(1602,8892344075504718577824),(1603,1153061708111814871),(1604,633901773121827537180123504788),(1605,1153061708313141438),(1606,1153061708312993982),(1607,1153061708514320574),(1608,2535578531063748523536143618441232),(1609,4026966045),(1610,77379554490087314904318097),(1611,9076770979996205965462),(1612,1139547610023608468),(1613,118761350340756),(1614,9445854497302611026145),(1615,1153058409979633880),(1616,1153058409308528856),(1617,9076798003793396162695),(1618,1148554809748234456),(1619,1108007568621101254),(1620,9076798002144061571207),(1621,8191327264457945694343),(1622,999917878962151559),(1623,136904097587335),(1624,72846340682231216505757705),(1625,9076838537839242788999),(1626,1121528813937500375),(1627,9335137996365948010660),(1628,9076770979996205637767),(1629,119859250946183),(1630,71637304344289428509073540),(1631,6308945987),(1632,9445746396616225063119),(1633,1139543212782297220),(1634,14026326084),(1635,5838979125),(1636,5838733320),(1637,74357129229057803783684231),(1638,9224227824150620029075),(1639,1126035161941164083),(1640,1130525566757953671),(1641,9445818463007429755049),(1642,77380661308244735987212496),(1643,9445746394416664928416),(1644,980486596373007170792585642030),(1645,1044962122512498852),(1646,1139548159779504309),(1647,1153061706366836926),(1648,936845489248239752),(1649,51682885287958),(1650,1144046262788145329),(1651,9408911461862038323398),(1652,2147647507),(1653,454892702778163205),(1654,9408924972660920205478),(1655,314468809833471633322033012780),(1656,7342691439533838475398),(1657,584377824689863841435209760933),(1658,71335183677961894706446504),(1659,56627600588807),(1660,563017031214538822),(1661,508963389252026455),(1662,51682885484566),(1663,6308945982),(1664,8449626711987856973988),(1665,252559716987521837668862312452),(1666,563000534513369133),(1667,131957436235919),(1668,47834259144711),(1669,563003835598651442),(1670,121504558719036),(1671,563012082607030308),(1672,122601385639958),(1673,130298906689572),(1674,16980467937),(1675,59928753053766),(1676,262470492332655769768214151186),(1677,1153061705090981983),(1678,9261373532570748764310),(1679,631423777755100336306609701014),(1680,572025879535558743),(1681,1148557008704356542),(1682,140202833797270),(1683,9076798001593970114583),(1684,71939646596776409890603142),(1685,15944260919304),(1686,131406002446470),(1687,609136625549358436973200851078),(1688,131399223705680),(1689,6308945958),(1690,1148554810352263394),(1691,131957302001805),(1692,14647174208971610841094),(1693,69825901371479),(1694,138003474841748),(1695,103907406004244),(1696,631425893670518145924761886882),(1697,7674633757517434462344),(1698,9445746396616225054880),(1699,98229908794118235862171714),(1700,633902075796053850299794063534),(1701,77380587593332632860598448),(1702,139103322169492),(1703,7969939268890321199164),(1704,9999654948),(1705,9408979023553500029150),(1706,1153060606586691772),(1707,14026326024),(1708,56631627538473),(1709,463922444504473622),(1710,5839044627),(1711,6912925715),(1713,4094124070),(1714,56628137549862),(1715,128106796458149),(1716,60480052543575),(1717,60480052568151),(1718,5838635016),(1719,311992929976338370547801489474),(1720,56630687973398),(1721,62129185644621),(1722,5838782483),(1723,13503584176538181550119),(1724,10773348927599706152964),(1725,436899746758762513),(1726,68725986533393),(1727,563009333559263261),(1728,1013431976379072662),(1729,8670532725627121172521),(1730,1148557009912447198),(1731,53332421533776),(1732,62127776063527),(1733,139103322169540),(1734,2515298598550835422096582739853378),(1735,1801492083522560018),(1736,47833453936662),(1737,999917878961578119),(1738,1040455223477985427),(1739,18777495625973433720823837405930176548),(1740,69826371084375),(1741,69826370846742),(1742,2576128491667288936085707345477676),(1743,124809335308436),(1744,53332622811168),(1745,262463237744553761983627837444),(1746,56631425810439),(1747,72240992499850645983035528),(1748,1319590975911280644),(1749,2028404386586195586886435954900998),(1750,62129789739056),(1751,136905774579814),(1752,1008926177124515936),(1753,262470492037476332790507159556),(1754,60480052051990),(1755,69825901010991),(1756,454892702778335252),(1757,549710667369995814319500083332),(1758,1153051809486839968),(1759,572024230469533775),(1761,8560329705974398263431),(1762,119687567288493311217205314),(1763,572025879736934462),(1764,1824010627858006032),(1765,454892702644117512),(1766,12818505781),(1767,9076870067985174806567),(1768,572025878663061566),(1769,5839044670),(1770,129201005666397),(1771,129201005371445),(1772,117661570228361),(1773,74357830308926942525276326),(1774,69827377856572),(1775,5838807060),(1776,1139534415280136325),(1777,56629010014249),(1778,218257487486985),(1779,2576168108166508387948204992708652),(1780,56628070391816),(1781,6912606249),(1782,9408947492307921985726),(1783,9187514498681939878094),(1785,20771479616327491572077834781940203566),(1787,56628405936150),(1788,56630687735849),(1789,1058414640096968801),(1790,56631157776425),(1791,2150190453584585937947240675246101),(1792,572018181947047958),(1793,140203504607356),(1794,68723436593172),(1795,56630687957060),(1796,9445881521099197178046),(1797,9445746396616225063057),(1798,1071984270166507591),(1800,51683154124870),(1801,55531914371117),(1802,6912548900),(1803,1148554810687815905),(1804,3221561380),(1805,1652879341253935148),(1806,18777597050402363529304283675741339692),(1807,486445391383273513),(1808,4612194981816908029993),(1809,60480052453446),(1810,90713736257556),(1811,572019281996062807),(1812,15771377697),(1813,2150158270771006118244577354039340),(1814,572019281593335895),(1815,55531914207237),(1816,17614319710183555543598510614759227398),(1817,1058414638419132448),(1818,2292182188181463838263381710028846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d043bc83a70055 0x1ae415e86130e82 0x91443b859311d2 0x1a6c34c8dbf0492) (w 0x15c68a88d30cf2 0xb7453946139086 0x2d0643b85931292 0x2d041d383a30055)) (q (w 0x1a6434d861308ee 0x91412481bf1b7e 0x34544698679167e 0x6fe45280571086) (w 0x1bf2309c225036d 0x216a59fc73d0326 0x1ae43b0863d149a 0x13fc24a860f0d56))) (q (q (w 0x16740f885a309fa 0x2d064698e2900ae 0x176445f86671525 0x22541ff80570c3a) (w 0x2a4e02b8b410982 0x263c42d82c31499 0xeac35589490ec2 0x184430a8501092a)) (q (w 0x130c54982450492 0x168c7148b41097a 0x21dc2ce859303e2 0x234c02b8843037e) (w 0x15d43ba854a8587 0x26fc0158349066a 0x176445f866700f6 0x16842ce859f0c2e)))) (q (q (q (w 0x5a43a1477580ae 0x9e457b82971476 0x293459180e10c7a 0xb5c3b0885b0ffe) (w 0x13f427f84950d56 0x16742c981f10b46 0x234c714805710ee 0x199c6678a4c9527)) (q (w 0x445f86ab10b6 0x14043ba85d9092a 0x16842ce85a30c2e 0x109c1ff889500ae) (w 0x38a454984c1112a 0x210c0df88d30586 0x18446c142c380ae 0x1dd633c80570d72))) (q (q (w 0x2a4e02b8d831b59 0x18444a482fd15a1 0x12f42618a93048a 0x164c2d785ad0eea) (w 0x19e46fd805710ee 0x6fe42181bf0586 0x22fa161c6651bd9 0x338c17d81951c12)) (q (w 0x321c44a80f919fe 0x210c2cf85a30dbe 0x22fa3bac1bf11ae 0x2292549c2af032a) (w 0x1b7c36347758eea 0x235c2cf82fb1683 0x22943ba84b9037e 0x19ec23b86989ac3))))) (q (q (q (q (w 0x198c07c8a929b07 0x321c36088951527 0x167c2d18d610dbe 0x1dd425c81bf11ae) (w 0x38a43bac8a51086 0x235c70182b8990f 0x1c12315c62b037e 0x38ca6b0c0f301ee)) (q (w 0x321e3ba862b190e 0x187c11682050e81 0x190413e8af70ab6 0x35d415687030e0a) (w 0x65403780670366 0x22fc25d80f91bd2 0x1b2c3328663112a 0x164c2cf85a305f6))) (q (q (w 0x210c0df88d710ee 0x321c25c80570eea 0xc2c54986ca9b83 0x2a4e25c859f0b46) (w 0x1bd644a86650de9 0x321c25c8dc11526 0x6fc46b859f0b46 0xb6c34d4dc19086)) (q (w 0x37c64a48ded8cfa 0x9f434e849d1291 0x3e40ca82ad0c7a 0xbec3658663117e) (w 0x12fc25d8a9316b2 0x21dc2c9859f0b46 0x18ac37a84b911ae 0x9141248c870972)))) (q (q (q (w 0x6fc46b87751b82 0x15c2cf85a31086 0x234c68a88a4837f 0x1bd62f0873c8c57) (w 0x22ca3bac1fd1291 0x1cc42bd873f1ae6 0x313445f819f0ade 0x21dc2c9859f14ca)) (q (w 0x6340df81a900ae 0x23dc45f48438c76 0x107c42188d714d2 0x634112804d0692) (w 0x3e4671845708a6 0x16840fa882503d6 0x375c42d41eb99fe 0x32a43b18d4f0562))) (q (q (w 0x6fc213846b1b2a 0x299445f866709b2 0x7ac44a88a50cf2 0xb0c46b862b00ae) (w 0x7ac44a88a505f6 0x3bc66782aa83eb 0x16842d1842712e2 0x235c2d0c66509ae)) (q (w 0x225431588a511d2 0x25f20f5c1f503d6 0x7ae02b81eb1c52 0x7d630e82010c2d) (w 0xdda3b1c3510df9 0x2bc4155482586a2 0x21dc2c98b8d19de 0x2832421c1eb0986)))))) (q (q (q (q (q (w 0x22ce07c80450086 0x1aac45fc4951361 0x16740f885a30ec2 0x18ac4698e2900ae) (w 0xb7c010884283e3 0x25bc089822b07fa 0x125407084bd0a02 0x2e0c35587ff11ae)) (q (w 0x7c442d8277149a 0x16742d1862b1c52 0x7c646981eb00ae 0x6fa2cec7390e61) (w 0xe5c0df45a38562 0x1a641d18616837f 0x26dc67743978b5a 0x131c26286b7072e))) (q (q (w 0x7ac43b85930cf2 0x164e663805703e2 0xbec2c98b4111ad 0x167c44a81bf198e) (w 0x6fe45281eb0972 0x67a0f5c3c917fd 0x272414845938b3a 0x9dc6eb81f10d3a)) (q (w 0x7c433c846b084e 0x168c42d81bf114a 0xb0c17d85a08b3b 0x22940df859d11ae) (w 0x38a46ea89b0837f 0x15e02b81f1037e 0x25c20dfc5ad0c2d 0x63415741f18cce)))) (q (q (q (w 0x167620a86328587 0x38b22cfc30b1915 0x18e42ad45a1892a 0x18ae2ec8a650b47) (w 0x18720abc16d02ad 0x3f437e47ff845a 0x216e0ce8a9e9087 0x21de112822d0ab5)) (q (w 0x13ea44ac2070c3d 0x3dc08748a587fe 0xf2430e48d380ce 0x11ec32248d787a6) (w 0x29361e78a8888f7 0x2f0a534c4c708a2 0x1d741804a9388ee 0x2d061858d22953f))) (q (q (w 0x187a5ffc6171191 0x35e40db4c4d83fa 0x7541804c87836a 0x1c0c3ae875905ce) (w 0x78c3ab42e78df6 0x9f43a0475785d2 0xeb42d2878c8eb3 0x7c0ff43ad8d5a)) (q (w 0x7c01281b883ff 0x166c2cc86448f1b 0xf1c1e78616999f 0x348e10081b89a2b) (w 0x353e13b816911f1 0x353a6bcc5cb0a95 0xaf435e4d4f82de 0x149c6734dc18d02))))) (q (q (q (q (w 0x28a6eac5770bde 0x102420a840f002a 0x28e02b851b027e 0x19126ebc77902b1) (w 0x91439e4df582b2 0xb6c61b4dfb8492 0x1a8e351854a986f 0xa8c152822f0e79)) (q (w 0x24b44554e0384fa 0x2162707c8ad10a6 0x18f434c4b819702 0x38ce36f89649c53) (w 0x251416b8e2515ad 0x1bac4564ad78b7a 0xb7c14b4e258da6 0x3ec0624e3782d2))) (q (q (w 0x38ee2f78e089c73 0x198c29385ef1bb5 0x1ac42ec8df49bb7 0x37d63b4872e8d63) (w 0x354a71ec64f0a89 0x15126a9c6630bfa 0x3ec5924e3f8aee 0x215c6ed885c964b)) (q (w 0x612720c85510c6 0x149c71f4e438b96 0x215c48a885d1c7f 0x15c476491590aa) (w 0x7de02b81f691db 0x267a48ec0571239 0x15c4e7499f80ae 0x264e02b8992939f)))) (q (q (q (w 0x23aa176c05705d9 0x15c56548eb80ae 0xbc602b82f09597 0x3a56cc05715b1) (w 0x15c4aa400f80ae 0x2bbe02b8aee92ab 0x6200ac0570029 0x15c408401980ae)) (q (w 0x2cde02b8b369023 0x1e825bcc05716f1 0x15c5bb47a180ae 0x2ed602b8bb496ef) (w 0x30a260ec0571839 0x15c1654c2980ae 0x250602b89408597 0x27725adc05716b5))) (q (q (w 0x15c6a049dd80ae 0x218c5a0885680af 0x35065b988d09683 0x20820bcc20502f1) (w 0x207c41888271bb6 0x91430f4e4582c2 0x2dba723c6170bda 0x3c3e34b6f8cfa)) (q (w 0x2c163808b049c93 0x1eaa725ccef1add 0x543e14e4d8032 0x1f22727c00f0032) (w 0x1b744534e51829e 0x15fc6764e538dbe 0x395e13b8d089cab 0x2c1272cc1530fed))))))) (q (q (q (q (q (q (w 0x547244e5b8cfa 0x17042a34e498032 0x1941bb4e5d82f6 0x3c00c87a480cb) (w 0x39861878c6e9cbf 0xa3a09cc139027d 0x15ec66d4e638c7a 0x3c00a8e4c99b7)) (q (w 0x39961a884549c9b 0x3992733c5d70d8d 0x5f466d4e6581fa 0x6400a87d29cd3) (w 0x83c3564e6b801e 0x102c2088e4c9cdb 0x397e00a8e5e9c9b 0x2c94737c225033d))) (q (q (w 0x31c3e34e719aea 0x39d62f086ba9ce7 0x62a73bc3a306f1 0x188c2b74e798422) (w 0x1b9c204851a9cf7 0x39fe2f086189cfb 0x309c2c285bd1c79 0x3a06399877a9c7b)) (q (w 0xc82741c3a306e1 0x9dc6674e85976a 0x160469785709d0f 0x3a26168856c9a5f) (w 0x8b4745c2071609 0x3a3e683813c9d1b 0x299435c8c6d10ad 0x102c208887298db)))) (q (q (q (w 0x3a4e07c810c9d23 0x39f274ac4dd10e5 0xecc28d4e9789ba 0x1b4426f887f0d4a) (w 0x17e43194e998d0a 0x3a763738c269d37 0x151a543c5d9150d 0x25a274fc5bd0b0a)) (q (w 0x12e447249eb93d6 0x151c1dc85d29d43 0x3a965aa8e7e9d47 0x1aec03885e11a05) (w 0x3aa60fd86189d4f 0x115a6f3ccef1bcd 0x156a755c4bf06aa 0x37ca756c5dd0336))) (q (q (w 0x240c54df38b5a 0x3abe0298d2e8317 0x2d9249cc30b1271 0x36246814eb18bae) (w 0x3ad62b788c29d67 0x73e0e881cf0169 0x21ca569cad315b1 0x24e256cc4d109b6)) (q (w 0x1dc1bb4eb78972 0x3aee034810e9d73 0x175c2b74ebd81ee 0x3b06121861e9d7f) (w 0x3b0e09f8d070d95 0x297a762c3511b65 0x2d62763c5d9069e 0x3b2e1568ec9844a))))) (q (q (q (q (w 0x1ea42db4ecd998e 0x30c60a58c308f53 0x147a747c6631d1d 0x3a3c53b4ecf881e) (w 0x337c439868b091e 0x54c28c851d0762 0x123e18584df0d8e 0x34ba747c2e11d91)) (q (w 0x6746d14d2f8cbe 0x3afe1a48ebe9d93 0x21ca768c72d02ed 0x2552259c4ab0966) (w 0x80c3ab4ed384a6 0xdda76bc2bd1dab 0xb446254ed98802 0x3b760b385489db7))) (q (q (w 0x3b7e0af8e9f104d 0x353a770c6891281 0x160c4574d4f82da 0x1e2c4764ee38afa) (w 0x1b0a773c6c51dcb 0x1fac56588ed0bfa 0x3ba634282f70ff6 0x1a1436183e715d9)) (q (w 0x34b66968bdc9dd7 0x25524e8c14b13a1 0x96413286891656 0xc82595c32115de) (w 0x38dc4374eed923a 0x3bbe1858b2a90df 0x256614b89591029 0x24fc778c5c511d9)))) (q (q (q (w 0x3f42294ef38fd2 0x151472185489deb 0x1fa4778862e9c87 0x15c23f4cc290bde) (w 0x17f453c4ef180b6 0x3bde2fe856c94f3 0x29e2744ce890ae1 0x29e656582f711da)) (q (w 0xc8277cc91d1d09 0x50c5b84ed39da6 0x3bf658f8bb49df7 0x3bda77fc0ef0281) (w 0x3bde33181f713ba 0x2d7a780c5c30c6d 0x7da781c5ef0be2 0x9745314f058b8a))) (q (q (w 0x192467a8aa294c7 0x160c37085bd0c8e 0x3c1e004818499eb 0x8261cd82090a8d) (w 0x310a75fc18d1d7d 0x181c4ff4c438aee 0x1a94327839a9e13 0x3c366a7828e9e17)) (q (w 0x21fa787c0670221 0x3bac7844f118766 0x3c4678886a49e13 0x39b62e58e6d13e9) (w 0x3872107c20f0a95 0x5a41474e1d8bb6 0x1ae03581b69e27 0x378259ec0391679)))))) (q (q (q (q (q (w 0x1b7c53b4de188d6 0x352e3738d4a94ef 0x37ba76fc1651dbd 0x1a4c48a4def88da) (w 0x38e613f8e38922b 0x1fa2774c6d31dd1 0x16546f947e98dba 0x38d62ca8e349be7)) (q (w 0x3872247c6df091d 0x66c6b24e1d8b2e 0x160028e709acb 0x365a173c2bd05cd) (w 0x108471c4d978156 0x2bb46a982ca9c73 0x39c61ec856a9aa7 0x3c561fc80731b65))) (q (q (w 0x1aa435686891e09 0x3c5e03b81129e0b 0x3a5278cc2fb1bc5 0x81c30c4e9589a6) (w 0xdc478a83749e37 0x3c7670d85ec9e2b 0x200278fc16d0525 0x17ec60b4f2187fe)) (q (w 0x146a60bc5270af2 0x13b47244f238816 0x3c9e3708c9e9e4b 0x1462498c65d1261) (w 0x310a794c4ab09a6 0x7da679c52719e6 0x2aca598c2f11662 0x5840b288310bde)))) (q (q (q (w 0x3cae32786a89567 0x3cb6089807b1065 0x29024acc16f12b1 0x211c41d8f2f8dc6) (w 0x31a479487149e63 0x12c40a1851f1a8a 0xf5e32883d69e53 0x3cce25684b51cbd)) (q (w 0x2d0279ac1471001 0x248279bc4b90982 0x51c4014f3994f2 0x284401d84469e77) (w 0x9644aa4f3d868a 0x51440149558642 0x21ec4864f3f8fc6 0x3ce4431487b8d0a))) (q (q (w 0xdb45198c4e9e83 0xc82519c07107de 0x51c3f64f4384b6 0x3d1e04d813e9e8b) (w 0xf6c05a4f4989ba 0x152a7a5c09b027e 0x27527a6c5c9067e 0xf642ba49d5895a)) (q (w 0xfe430b4bf597ea 0x12b425a8e6a9e9f 0x149c0bf8a109ea3 0x131420f84849ea7) (w 0xb6416f8740890b 0x33ac19d89529eab 0x35cc3bd495382ea 0x35ce22988ff083e))))) (q (q (q (q (w 0x354a7abc3af068d 0x1a1433186d109be 0x120c38e81189aa7 0x2c947538d6c8907) (w 0xc946e98351055e 0x374a38ec0f91206 0x3e46cd85d71c1a 0x15fc161c0f90586)) (q (w 0x354a38ec71d10ba 0x4942414d538962 0x108471c873108a6 0x1c415e8d03033e) (w 0x4344b7822500d2 0x9dc66382ad1ada 0x40a092c0f9064a 0x24409f800b0012))) (q (q (w 0x350c0568411120a 0x255417b8acb0132 0x120e375826b101e 0x153c0d481250e39) (w 0x120e25884828e3b 0x114c6a1c4211a05 0x120c4298f3719c6 0x1f3c38e82fb05fe)) (q (w 0x1a403880770286 0x11246b6810d00c6 0x6a409280f9064a 0x51c42944838a9e) (w 0x43479c87ef0962 0x494407848310c6 0x120e0d480f90a9e 0x338c38ecebf1275)))) (q (q (q (w 0xc2c7754e0d938a 0x8ac0d681249d4f 0x20ca0d6c0f904ee 0x120c6b681ad1bbe) (w 0xbfc6a141ad8a9e 0xc9467f8ce308a6 0x3e4706448381f2 0x354c4254d438982)) (q (w 0x8640564e0d9016 0x115a7acc91d012e 0x3f41568f5b809a 0x74c6ec856e9ebb) (w 0x146c73e86290c46 0xf742ba46298afe 0x18a40c583629ebf 0x15fc28d8e7b1cfa))) (q (q (w 0xf8c00a83628317 0x277419f85710ada 0x19443448687088a 0x18a62bd85270c8e) (w 0x19443438b770889 0x21e60b788789cf7 0xe7400a80190659 0x11127b0c345067e)) (q (w 0x3c5bb80190662 0x3b127b1c39d002a 0x3b161bc8377066e 0x3206640810718f1) (w 0x24ec47f83cf1055 0xfe40ed482b88ae 0x107420f877b088a 0xcf247fc45311fe)))))))) (q (q (q (q (q (q (q (w 0xe841ba4f658eca 0x3c3e07b8f0e9ecf 0x24ec229822d11dd 0x64c59a482b9056) (w 0x111419a83729ed3 0x1bac258851b07da 0x115c0a184b90fee 0x13420e8111138a)) (q (w 0x6a46818e570086 0x9dc07c82ad064a 0xae47b5ccc705fe 0x36c07180e101ae) (w 0x120c02689c49edb 0x3dbe26080f919c6 0x3db60d6854f1ed9 0xc1c16181c317e9))) (q (q (w 0x1374769851b05f6 0x11146aa8e4902a6 0x1aa432386510d0e 0x1bac40786af1e56) (w 0x39946814bf58962 0x374c67f844b055e 0x21527b8c32501f2 0x169471a86a50c52)) (q (w 0x1adc28d83ed0c2e 0x12c422484b9098a 0x338c7ad84828c53 0xbf4314448381f2) (w 0xbdc565821d1ee2 0x120c0a984c717ea 0x1bac3f780d901be 0x203c19280d70a9e)))) (q (q (q (w 0x2ba2314c85d0352 0x153c7b78027003e 0x217431488530352 0x308c74e818a8c53) (w 0xbdc177868713ba 0x54c74b8ed31c92 0x120c16184b905f6 0x6a4407854f0892)) (q (w 0x9b46a584b10dd2 0x37c3f7418b8afe 0x15fc6a188530316 0x6b47b682b90c52) (w 0x11c465088868317 0x35c52a86298dc6 0x1fda5fac18b035a 0x3dba7adcf2708e2))) (q (q (w 0x3db6071854f0352 0x130419280f911fd 0x16843f683d50ffa 0x3db407180e101ae) (w 0x3e4071854f1056 0x6b45fa84c1064a 0x15f46a18f5a91ff 0x6b4070818b11fe)) (q (w 0x11c4793862891ff 0x1fbc0a3897e8c53 0x25fe06b862910a6 0x25fc42e857d1a85) (w 0x35c0c5862910a6 0x1fda0c5c8ff035a 0x23fe40387eb1aa6 0x6b4070818b100d))))) (q (q (q (q (w 0x3843f58f3892ff 0x13b46e686ca97eb 0x12b425a8e6b0bf6 0x198c34280e117ea) (w 0x3d6e13b899c97eb 0x6b60d68bf512fd 0x36124bfc3c71785 0x62c7a04bf589da)) (q (w 0x2d026c2c1ad101e 0x12b425a8e4909da 0x62c431854f1b0a 0x12d4724418b835a) (w 0xcc0574b41895a 0x100c0324d858072 0x3d0620f845280cb 0x16c437a4f6d898a))) (q (q (w 0x37ec1fc861f0c3a 0x10844d546f58ef6 0x13fc5918ba09357 0xbf437a4ba19b42) (w 0x3dce09389669ee3 0x3dd617f818f1315 0x3f437e8f731741 0x39413b84c11056)) (q (w 0x25c0574f7381ba 0x2d7607e8b5c815f 0x219c7bbc0d715bd 0x1d0c34a4f7992b2) (w 0x1a242e28ef88d2b 0x1c0a77cc6a90d5a 0x310a7bdc0dd01ca 0x3dfe44f8f7d8b7a)))) (q (q (q (w 0x3d527c0c34718b5 0x9dc4b34f7b9ef6 0x29e47538b4c9f07 0x10fa753c8290cc6) (w 0x2d627c2c4ad0852 0x3847494f8785be 0x3e2e7338a5e9f13 0x20047c6c1471f11)) (q (w 0x3bce53c8ef29f1f 0x16147a885f50c5d 0x17aa7c8cba30b7a 0x1fcc7358d6b078a) (w 0x38c06d87030f7e 0x2fb4357860d021a 0x331c43b885b064a 0x9b47c887f90a46))) (q (q (w 0x2644934f9181f2 0x52c19087c91596 0xab40c68f910286 0x3e4185827704da) (w 0x1fec6fb87eb0fda 0x1b1a493c0f91f1a 0x3ccc27289211296 0xc2c6478bed1cbe)) (q (w 0x2a8c25687149297 0x3e465f686851242 0x5942ba83e106c5 0x3bcc7c9c01302c2) (w 0x198c2f7868518ea 0x249e49384491de7 0x51c7cac0e11451 0x16f42bb8cf29f2f)))))) (q (q (q (q (q (w 0x3e660a38e9299e7 0x12e42728dfd1c9d 0xc2c6478acb1cc2 0x5bc3aa8e4e9f37) (w 0x2e0c7c884ad0b4a 0x323c5f68f9b1242 0x39aa7cdc94b0616 0x2b2c73084e51f1a)) (q (w 0x3d427cec30b191e 0x2fb47ce89211f1a 0x1faa7cec30b191e 0x213a7cecf9d1f1a) (w 0x13947304f779eee 0xbbc4078e4903ee 0xc2c64782f505ee 0xac46ac894a9f3f))) (q (q (w 0x12b47278e49073a 0x323c7cf89211f22 0xc2c2248bed1de6 0x3e7e07c8db49f23) (w 0xac44228fa1832a 0x1b1c33185d71182 0x12d45eb84ed1dd6 0x3e4442e892d095a)) (q (w 0x2fcc2a54fa38616 0x3e960a38a1497e7 0x201c4258fa781f2 0x3ea67d188630562) (w 0x1f8a7d5c4730881 0x23b402b4fad80ee 0x10a432d405785ee 0x58c0b2839d1f5f)))) (q (q (q (w 0x23b42e28ba49f63 0x2ff25d2c65d00ae 0xa6414384450016 0x3e367c687ec8533) (w 0x1112186c30d050d 0x541988fb381da 0x3d841ce8019001e 0x32c1434fb58b92)) (q (w 0xb2a7dbc65b088a 0x10fa187c685061e 0x1a946328fb997fa 0x3ef60708db89f77) (w 0x2e527dfc8af0ff6 0x33d433a4fc1843e 0x3f0e7cb880699eb 0x191c325866f1f75))) (q (q (w 0x38f43438f608cdf 0x1a1c6134e3d984e 0x31142f884371ec2 0x3f1679385bd1896) (w 0x314a7e3c0771db1 0x3b27e4c1951402 0x234c4374fcb8032 0x213a437c21d01c2)) (q (w 0x169422288d3866a 0x2d747bd4fcd8ca2 0x3dee13b8f750456 0x308a75ecebd10d5) (w 0x259c32886411a26 0x344e0b784b11ef2 0xb5c5508fcd0d51 0x12c44ac80d71a26))))) (q (q (q (q (w 0x3d8c0078fca9a27 0x35143f9840f1f97 0x3f36258831d0a3e 0x2b5e22280d715ad) (w 0x30462a58c110889 0xbbc5658bb51d35 0x3f3e2688c749d37 0x5143eb891d14e9)) (q (w 0x31444504fd19036 0x18bc319857707da 0x60440d81f70bf2 0x12d46d8807b17e6) (w 0x251432786530d0e 0xbd45518efd163e 0x39827e9c5bd1036 0x54c74b4e6189da))) (q (q (w 0x3f5649e86871cbe 0x3f5e1ce81531df1 0x19443b98c3b0889 0x2b7c1d64c3b927a) (w 0xeb649e865105ea 0xeb47ecc0d71bbd 0x2a842e18fd51fb7 0x3be27eac4b105ea)) (q (w 0x3c127eec8291246 0xc2c6474f059596 0x331c77d810c991f 0x12d46d84efb81f2) (w 0x3f8671e8fdf895a 0x1f4613687d11595 0x1aa4233c467100d 0x3f961848c7a9fc7)))) (q (q (q (w 0x19a42bf81a10add 0x148414383630cb6 0xd1c29a800b0012 0xa4406b8445066a) (w 0x308c35485a505ae 0x12c41c786870852 0x12c47e54fe783de 0x170c20786329f97)) (q (w 0x3f9e1368fe71f96 0x10a461182990cb5 0x3daa14cc4b10d0e 0x36c07082fd1816) (w 0x111419a8933198e 0xa3c06b817502e6 0x308c16b86510522 0xa647e585c31542))) (q (q (w 0x3f9c2f985290cd2 0x8740f7844904ee 0xc9435784b11e0a 0x19a60a289008533) (w 0x2640e78d4b1209 0x19a43e7841518e6 0x9b407c81530fde 0x324a499c4b11e0a)) (q (w 0x54c77c87f905ae 0xa6625889330532 0xa5c0b989531d79 0xa4407087ea98e7) (w 0xbec0a9832105ae 0x3d8a75ec277198e 0x24263f989090b86 0x148c77ccd030559))))))) (q (q (q (q (q (q (w 0x111419a85350c82 0x35c06f80d91166 0x3d8e07c810d0222 0x3e062588c651f01) (w 0x3ab47e5c27d1b45 0x5c41568d7510b6 0x3f9e0ca85230eaa 0x3c527f4c4b919f9)) (q (w 0x35d406b85db15be 0x6545ae896f1506 0x228c434834f04ee 0xb5c40d8f391142) (w 0x36c421484751242 0x3f7c707890d0b92 0x2b7e41d88ad0d26 0x36d4707c5d71919))) (q (q (w 0x198c450819501f2 0x229c56f883b1dd6 0x2b7e456881b1dca 0x25bc6fc80e10fd9) (w 0x23fc3fd4f1585ae 0xb5c3578f151926 0x3f9a78ac4b11256 0x1d540b58fe781f2)) (q (w 0x215442e8f3910ae 0x2164407884d1066 0x24b463f85a51e2a 0x21e445a4f158962) (w 0x6545074feb908a 0x6541a78a0e9fdb 0x22d450489589fdf 0x3fc47ed885c9fe3)))) (q (q (q (w 0x3fc62588845116a 0x2b2c400886f10b9 0x1a1c3548cdd05ae 0x232443e88450962) (w 0x1944608486f904e 0x1a9417b82f50c9e 0x2f5c7b085c91542 0x3f92437c4b110de)) (q (w 0x3340904fe58c02 0x2847f9c13f027a 0x2b2c0a984dd123a 0x209c1ca82f705de) (w 0x6545528a0e9feb 0x32243b94aa58892 0x322625886a90ca2 0x17fc0d2835f0ae9))) (q (q (w 0x3fdc55288c09fef 0x322407580e90726 0x191c34481f70572 0x2a843548f2b0b96) (w 0x12c442288271fea 0x35ac2eb8c2c954b 0x25bc06b84450c96 0x2004649885c9913)) (q (w 0x1fec20e8d709feb 0x35c070844511fe 0x36ca7fcc0f912de 0x35c46af8c39083e) (w 0x1d5442d85350052 0x203c79c88570a46 0x3fd47fc88551702 0x1abc34980f9064a))))) (q (q (q (q (w 0x24b449582d70b4a 0x12c443f83b9073e 0xdd25c0cc7f0d0a 0xd3c4a0818d180a) (w 0xab419a853d0a86 0x11143f588ff0ff6 0x9dc14880d701c2 0x233c7c548ff81f2)) (q (w 0x203c79c88ed10ae 0x21ec35780f911fe 0x3ed421484d1125a 0x24b416b82ef1702) (w 0x23fe2588c7f1256 0x1faa602c2b110c5 0xb5c565880f1926 0x12c4495892d1fca))) (q (q (w 0x3e2e5228efa9257 0x192c20e8d1115d9 0x25bc17d80d7088a 0x399a7f2c0f9198e) (w 0x3e46e98a5f05f6 0x3fe632584449feb 0xa6a7fdc0c701d9 0x309c4a28b4b0c9e)) (q (w 0x3e0214dc5830b7a 0x1aa42e18b4b8ca2 0x3f362588fcd1542 0x3c447fec31d0a3d) (w 0x3ff46aa4fff8d52 0x19447c0843f18d2 0x3f362588fcd1ffe 0x2ff47fec65118b5)))) (q (q (q (w 0xa740758aa10d52 0x400630586329fff 0x10742048ea10a29 0x11c42588c991212) (w 0x24242048cc09d43 0x12c47ff49098962 0x1ec5c38ea09983 0x19bc33a8ee31e52)) (q (w 0x2e1e41e84710962 0x12c47888c691695 0x3a863238f2e9697 0x3b8e2588583184e) (w 0x11c42588c251931 0x1a1c5678f84984b 0x1aa429e8ffc959f 0x316a64cc4b11542))) (q (q (w 0x12c47b08fb518ba 0x1aa464c8ea098b7 0x335a62ec4710962 0x17143194c998812) (w 0x3a8617c8b3099af 0x3e47fa84b908ad 0x3ca617e87409e23 0x3e6a797c80b1295)) (q (w 0x3e162248ef31042 0x2394114887519b1 0x9c37e8d6b1586 0xa5c32180bf04f2) (w 0x16945c182d712ce 0x5bc1ab89a90a6e 0x2fe3578c830a46 0x3e1405f881f1f35)))))) (q (q (q (q (q (w 0x3e8c2248ef31e5e 0xbec68d4b838c1a 0x239415388ee9907 0x212c5188a8111ee) (w 0x2a064c8883b0892 0x231c6308f730ff5 0x1834192883f117a 0xfdc1f7838899b3)) (q (w 0x48c094848509f6 0x9438286fd1742 0x26ac192896f051e 0x336268dc2771eba) (w 0x228266cc2890316 0xa245408cd90316 0xb7c0ab4a819706 0x1fe468d8f7b1b82))) (q (q (w 0x22c413b8f751356 0x20f445d84c110da 0x55e5c18a81113e 0x3ea2540c2291291) (w 0x37c0864b838c1a 0x34ec07c8f6f028e 0x51c0884cd98fda 0x3cbe0c588569a77)) (q (w 0x1ab432880eb1f71 0x3d7617a893d075a 0x24da7b7c1470ff5 0x20ac229836902e2) (w 0x125427d80f9138a 0xc94260860d1eba 0x19ac2248f2f08e6 0x2e0c2608cd91bfa)))) (q (q (q (w 0x9c466b493782ae 0x1f5c7e885f1081a 0x3d7433481111fbe 0x2284239807b01f2) (w 0x20ec33584491ab2 0x55c42987f705ea 0x127c2804157926e 0x20f249bc3f7093f)) (q (w 0x55c44f87f91f4e 0x202c4a5884a82af 0x335e04d802c9297 0x1fba66cc1470fd5) (w 0x2fc4504f5d828e 0x3dee19a8fe49ee7 0x3d8474d834f1989 0x304441f8f85866a))) (q (q (w 0x1a1c17b82f519e6 0x309c4a2864f0ca2 0x1be27cdc80b0b7a 0x252c2608f9b092a) (w 0x231a4a5c1570fda 0xbd46798c111f0a 0x193c328868705ee 0x2e8c61389451062)) (q (w 0x3e244034f858b7a 0x218a7d4cf9d1f37 0x3ea63068fa91f46 0x3c0c1908f19118d) (w 0x20bc20686331d36 0x201c5af81490fce 0x16f43068f9d1062 0x50c7c284b5095a))))) (q (q (q (q (w 0x3e444314f859f52 0xa245c14f859f0a 0xbf47864b839f0a 0x3c3613b8b5d1356) (w 0x3fca7c2c31b0c65 0xf7c1ed84ff0286 0x2b5c7b08f8507da 0x1a1c34486510b7a)) (q (w 0xbec35c85d7128a 0x130461386770d7a 0x233c6624ad79706 0x30445da83350c66) (w 0xbd417b8cf3101e 0x194432789450b7a 0x175c56b8c270d12 0x130461386770d72))) (q (q (w 0x2bcc6a74ad79706 0x26ac786828f16ba 0xb5c579c71904ee 0x331663b84c1176b) (w 0x4c3f581490f95 0x9c477e8017001a 0x19dc35c85d70c66 0x13042de8cc51546)) (q (w 0x2cc10a802c99e7 0x203c74d8e48842b 0x2fcc4074e9b85ea 0x175c3198efd02be) (w 0x193c32986770d72 0x12b42de8e9b1546 0x13ec1f68cf3096a 0x130456b849509fa)))) (q (q (q (w 0x252e0ab894b1706 0x55c3358fd30571 0x20fa0abc94b1076 0x20cc4768f391912) (w 0xb5c41e880b1096 0x252e10b85d10772 0x25bc61680d71ff1 0xffc30b4ad791da)) (q (w 0x22ec56b85d71707 0xb5c7f58879103e 0x85c2e883b90b4a 0x3ce46ac885695af) (w 0x2b5c42a8863101e 0x2bbc5f7494b9296 0x1fb40a487cd15af 0x50c40582ef1596))) (q (q (w 0x52456b87ce985b 0x203c1778acb0fde 0x2640a780b295af 0x25f47f54c8995de) (w 0x1f3a679c4c105ae 0x272c1778acb1912 0x1694679885d101e 0x85c2e883c10766)) (q (w 0x2b5a4e5c94b0982 0x272c0a18c2d198a 0x17441d983c11296 0x3de44314217842e) (w 0xd8a4a5c8bb1096 0x16442b6856b034a 0x2994565883f034b 0x272e224880b108a))))))))) (q (q (q (q (q (q (q (q (w 0x33cc7bc860f1169 0x2b5e26084ff05ae 0x2b2a616c97d10b9 0x2ed44078a59034a) (w 0x31dc35c85d71396 0x194433b894b0982 0x243435286470c9e 0xb5c3358449042e)) (q (w 0x43406f8bc2834b 0x69210bc0f901ce 0x15aa0d2c15705ea 0x27401683d90b22) (w 0x62c41f49cb95de 0x3226260884514ca 0x2b5c679c18b14b1 0x252c26086b91912))) (q (q (w 0x19dc34282d70ca2 0x1f3a56bc38b10fe 0x2b2c3f781491396 0x2ed44078a5905ee) (w 0x175c6448ad70286 0x252c2608c770d72 0x193c32382d70cd6 0x1a1434486770ca2)) (q (w 0x69417a838b10fe 0x180464641a582ae 0x27401643098612 0xfb43e6809d95de) (w 0x13f427d81430292 0xbdc56583091462 0x202c79987ed05de 0x252e25a84950892)))) (q (q (q (w 0x2d7c05f8a791c9d 0x2fe38a839d1c92 0x2b2c47686010d8d 0x3e0c40749cb85ee) (w 0x2b5e16b89cb103e 0x190413c821d1b2d 0x23740b789671596 0x22ec418888910c6)) (q (w 0x12ec16b80bf15ae 0x2ed625c84c1097e 0x218a56bc4ed15ad 0x2fc56b88bb1f06) (w 0x18f438340bf85ae 0x2f5c724896710f2 0x27456547078e2a 0x1f3c40782f705de))) (q (q (w 0x2bcc1f6885d080a 0x50c05f8c770e0e 0xb5c5da84fd09f6 0x12b425a894b05ea) (w 0x2760ab81a5092a 0x2cca05fc14316cd 0xfb420287cd029e 0x83410c80bf0a02)) (q (w 0xef424a8f330ba2 0x696422893f1242 0x8b43f681471ec5 0x194433b86bd0d72) (w 0x20d435686a90b4a 0x694518884b107a 0x69442585a10892 0x3ddc4ac41a5908a))))) (q (q (q (q (w 0x1c1e06b8f98841b 0x83443183ad100e 0x1aa445d85a50ca2 0x36f243cc9210d5a) (w 0x19ac15c49598616 0x201c77787c892cf 0x50c66c81470296 0x3a4a56bc49509fa)) (q (w 0x19341508af381ae 0x24fc2e8821316c6 0x2cce25c830b096a 0x1744599814312b1) (w 0x259c56b84b5127e 0x1bf24acc1a510f2 0x2c940738f9901be 0x2cac1fe82fb1b8a))) (q (q (w 0x51c3f38501029e 0x222446e88071862 0x12544ac88d51062 0x21e60d2887915ae) (w 0x22d4532818b115d 0x256635486770982 0x16944ac820d19e5 0x130435c86510d5a)) (q (w 0x4f24acc6a90cee 0x1744119838b09de 0x33646de832103ee 0x3a474981210286) (w 0x1af417d8fab01ae 0x19dc344868712b2 0x112435686a90ca2 0x130435781a50cd6)))) (q (q (q (w 0x6960ab809d10f2 0x1f22277cdbd0ba1 0x3d424acc1470296 0x864059809b028e) (w 0x247435e86770d4e 0x256459582fb0626 0x13ec0a183ed19b2 0x13040d2849509fa)) (q (w 0x2760ab809d10f2 0xa3c06e8ea91b55 0x9dc4b7885b0bae 0x16944be84b90d8e) (w 0x20cc41f894b121a 0xbd47728a790fda 0x20d440588451096 0x21720d2c2d70a56))) (q (q (w 0x21e60ab82f51f1e 0x114a4acc14f0429 0x2cce20f8ad781f2 0x2d9e30b85d7168d) (w 0x2bdc04281e10235 0x1c38287090e42 0x39406e81690dee 0x9dc4b7828f16ba)) (q (w 0x2562042c40507fa 0x13cc042411b95de 0xc9425d82d716ce 0x113c6da47098972) (w 0x65436385d71506 0x1c244078f371dca 0x24342d282f50972 0x1c1449b83888e13)))))) (q (q (q (q (q (w 0x25bc5ae80e501ba 0x218c44488d504ee 0x12fc16b870905ea 0x198c3fd47098976) (w 0xbd43f747219dd2 0x2d9e6fc872092b3 0x25f4384880712b2 0x55c04e81a510f2)) (q (w 0xc940428b668e13 0x13f425d850105ae 0x203c4e58e48810b 0x12e40428bb585ea) (w 0x26c08d408589fa 0x20c45af87e705de 0x14041f68405010a 0x1c2424a84ad096a))) (q (q (w 0x2740ab81a510f2 0xc2420b8214810b 0x2644a5890d0b92 0x1fb40a487cd15de) (w 0x202c42582ef1596 0x2140a1809d02ae 0x25bc09488a48237 0x17b478c86c6834b)) (q (w 0x185c30f85d70446 0x12e425f84f70f7e 0xc9406e81a50e06 0xa3c0b68b5d12de) (w 0x169416b8b6704ee 0x337c20b41a5921a 0x2b2c5778099005a 0xbd440787cf1dca)))) (q (q (q (w 0x24342e4887b05de 0x50c0d289590292 0xc260a38806834b 0xccc35141a5834a) (w 0x540078f610032 0x4f2351c4b5095a 0x4843e5830b0136 0x272c00b800d0026)) (q (w 0x1a8c1ff84fb0972 0x2d9c147814902ce 0x12540a182d704ee 0x52604e82ef095a) (w 0x52417a8f251769 0x69418484b5095a 0x21e4042809d02ae 0x312419040858236))) (q (q (w 0x1f34363814f0bae 0x140427e84050972 0x90c70786188237 0x1254799811b017e) (w 0x3b9449f89210b4a 0x2fe40588451096 0x3e8c08dc28912cd 0x53c7d08ac68293)) (q (w 0x175c30c82430642 0xc2c57686c70cc6 0x24fc2d284fd0972 0x52434286a9092a) (w 0x55c04e8085017e 0x1b1c2768f50834b 0x90c30c85d7028e 0x24fc2d2830b0642))))) (q (q (q (q (w 0x2140a486850d52 0x1f9a0a4c1a50286 0x69646e8abb185e 0x24740d2814f12a9) (w 0x20c435685a50b96 0xc2405f88dd117e 0x2740ab80850292 0x1fb468d8832810b)) (q (w 0xb5c260884105ea 0x13046628c2c813b 0x256205fc2f5013a 0x2fc04e8cc5028e) (w 0x239204ec157010a 0x3eaa05fca650c76 0x1254354865115e6 0x1304335844909fa))) (q (q (w 0x1aa20a4c09d010a 0x90c5b841a5902e 0x19dc30f86bd0d47 0x125435686a90b4a) (w 0x1c2626083ff1c5a 0x3cd240bc1950c55 0x27404281570e12 0x36d2042c1490286)) (q (w 0x2d94486409d832a 0x1c261f6802c8293 0x1a1c6238ff71cbd 0x1aa46108b310c8e) (w 0x214a43cc5271016 0x206c17a8a791ee6 0x2b7c042889f1076 0x22fe0ab8085115a)))) (q (q (q (w 0x2af42d2858f1e15 0x3e7a472c66b0a9e 0x23944a5c9a30356 0x227c0c588a10bb2) (w 0xbdc17a88531f06 0x55c45382d7117e 0x1c12472c0851076 0x6cc06e80e5032e)) (q (w 0xe2458d81691c6e 0x2af46cc861d074a 0x22842ec894b0bb2 0x23947ef83c50316) (w 0xbd43fb88531f06 0x20ec45188690d26 0xb5c0ab8085114e 0xbec7f44197917e))) (q (q (w 0x198c2fd8e09131a 0x21a407c8fe71142 0x17440fc86851146 0x55c453883b113e) (w 0x3f7c49f83bd0b4a 0x2140cb86850d52 0x214456815715be 0x2cac5778f58917f)) (q (w 0x18c03a81430fae 0x1f1407c8d6d021a 0xeb406b80e901d6 0x1944344820d10a6) (w 0x206c35686a90b4a 0x21444f81971076 0x28f4088420d82ae 0xb0a472c143029e))))))) (q (q (q (q (q (q (w 0x13bc49fc2fb0b22 0x2f9c45080f911ca 0x229c41d866b0b4a 0x191c588494b913e) (w 0x380469949cb8c9e 0x272c53cc18d147b 0x272e07c866b0bae 0x1aec2d485ab19dd)) (q (w 0x22844e58d990c32 0x20ec451886915ea 0x19dc1e2889f114e 0x16ac4a586a68b57) (w 0x90c49f83208b57 0x3e445088e50b56 0x83425a8fdf15ea 0x229c41d866b113e))) (q (q (w 0x21445f819702ae 0x62c6fc88a0841b 0x16ae042883b0512 0x1f147fb8abd1141) (w 0x3a40758b311b62 0x172c2e486470d0e 0x1aa47958c210b4a 0x27249fc81b0d5a)) (q (w 0x3f64150494b8bb2 0x15bc326853f1397 0x115c0c683490aea 0x2aee29380f919c6) (w 0xaac29f82751395 0x175c55d86b70586 0x252c45085a50c32 0x9643eb49cb81f2)))) (q (q (q (w 0x24740fb80750642 0x2fcc0b381810372 0x272c35386530d12 0x23944a588a10a4e) (w 0x214c49f881b01f2 0x9d45f986ac927f 0x247415585cb0302 0x2394293832105f6)) (q (w 0x206c07c894b1142 0x16ac429893f0486 0x55c453883b041a 0x21604288bf032e) (w 0x65e5198b09189d 0x129a106c3fd093d 0x25ec0cb43fd8f26 0x51c5918da109fe))) (q (q (w 0x1ba404241978982 0x2ba2253c4f1093f 0x201a039c0730676 0x2e2a2d5c4c10da6) (w 0x1bc6b04197832e 0x65e46481968f27 0x1c1245fc06f1611 0x43408880d900ce)) (q (w 0x8341c488bf1ac2 0x1b4c44488d5028e 0x12ec033c6931716 0x235249fc4c1097e) (w 0x35c40a497b8e32 0x28ce21084549397 0x25f255dc4c1100d 0x211422486d31462))))) (q (q (q (q (w 0x2b1e27880850dd2 0x2b7e35c822d0bd1 0x19a477c63b11de 0x85a033c4fd0932) (w 0x12641f980670e32 0x32fc27e84ff032e 0x13fa033c93f0d26 0x2b1c25380671e42)) (q (w 0x19c2d584f1010a 0x2b1c2788085094e 0x2e2c10685aa80cf 0x1a4c0338da10982) (w 0x163a033c4f1010a 0x59c2a5854d0a4e 0x187c0dc83350b4a 0x1e612580791572))) (q (q (w 0x1a4c5e281971001 0x65e27880850dd2 0xffc20e81db087d 0xffc27d8ad7092a) (w 0x112433584731e8a 0x65c0a38abb09e2 0x13c403380850da6 0x65e374884480cf)) (q (w 0x2bda10bc18d1401 0xfce27f84fd0932 0x35ca253c0e512a5 0x1ba466945ab8696) (w 0x3ee07d8842927f 0x37476280430df9 0xaac1128f8712de 0x24dc6e280fb055a)))) (q (q (q (w 0x9dc25d84bf0982 0x3c0c31a44a7894e 0x16542cb8bfe9087 0x2ae63698b469403) (w 0xddc1b880230679 0xd3c6bb82ac958f 0x1edc6c68ac7089e 0x13046e2873f0ece)) (q (w 0x2b5e1ff84bb097e 0xe9c56387671b89 0x28ca576c50106e2 0xcdc6e286fd01f6) (w 0xd3c42d83710676 0x28ce327857481f7 0x1a4c5c589271f1d 0x24dc56b49278d5e))) (q (q (w 0x280413b8325094e 0x129e4be860d07fe 0xeac30b85d71571 0x12ec28084a707fa) (w 0x1a4c4be84b9097e 0x18341ff8a01064a 0x11243358473124e 0xd3c78844a789e2)) (q (w 0x51c36987fb124f 0x129e144818b094e 0x2ae607180db0e09 0x2b5e27f836d08ad) (w 0x2b5a579c2b110b1 0x36437e89371b8a 0xac43f74ad7803e 0x4444598af315ae)))))) (q (q (q (q (q (w 0x2bce07c8325021a 0x35b439f8027171d 0x340c0cf80710e62 0x134192834f0696) (w 0xc8413587c895ef 0x52c4ac830b0da6 0x129c5798143028e 0x3ec57644a780ce)) (q (w 0x25fa576c34f064a 0x13fc27e8da1083e 0x25fe4bd845708a6 0x130446a8ad7100d) (w 0x444459801f12fe 0xc9434980f9021a 0x107c57b497f894e 0x26ac22b8453044a))) (q (q (w 0x6a467f897b19c6 0x2aec07c84a700ce 0x19e253897f028e 0x129e2fc80a10481) (w 0x38c07080db1ed5 0xebc2a2497b81ae 0xccc2a2497f8766 0x647b0800f002a)) (q (w 0x18bc3f98c6907ba 0x16f413686e9127e 0x35c2fc8e7a9577 0x3e4289810d0c6a) (w 0x19447c084b10286 0x3f5a289c25b1a96 0xc8411e86350812 0x96c3438d4b0a26)))) (q (q (q (w 0x3a8425882f5127a 0x1ba40ab84b112ce 0x207c6ac882082af 0x19ac2c681571016) (w 0x304474b8f6082af 0x193c55082f702a6 0x16f461186510d0e 0x127c37381570962)) (q (w 0x16f43738aa105ea 0x274a0abc49f02ae 0x83c608449f869e 0x2145428e24841f) (w 0x229c033834f1076 0x2a160ab80671142 0x20f478a8e271095 0x2fa56bc84500ce))) (q (q (w 0x2a944374af38972 0x3fbc56b486f8cd6 0x4f2552c157150a 0x1aec25c815305f6) (w 0x2cc42ec80bf013e 0x202c4258e5f188e 0xa7c2a4409f8962 0xbd4795849f066a)) (q (w 0x21bc0748121013e 0x2a9461085c90b96 0x19dc496866b0b1e 0xbd455086870d12) (w 0x2a144b384b119ba 0x3f6c457409f82ae 0x55e54284b1107e 0x20fc0ab8fd91841))))) (q (q (q (q (w 0x2a1425882f5013e 0x54428d409f92ce 0x2a14375809e82af 0x31cc16b8efa813f) (w 0x8a4451886901c2 0x214c2918d691586 0x227c13687f70562 0x21be03386e9013e)) (q (w 0x169416b8f7b1775 0x2a162588c7f1242 0x9dc54284671f15 0x129a552c26d150b) (w 0xbec7828299031a 0x3e46638ebd055a 0x9b4258866b04ee 0x249c45d42998512))) (q (q (w 0x3c4214cc299154a 0xac449944a7919e 0x2a96158880e9267 0x21bc04f82991266) (w 0x3c4445642998dd2 0x229c1a78b531c4a 0x3f8a437c067113e 0x1bac2588a851dc2)) (q (w 0x1adc47b493384ee 0x20c44994a859ad6 0x24ce07c8cc7150a 0x30141588e2710b9) (w 0x24cc03386eb1702 0x19c43786eb1702 0x17641a78e229267 0x2e0449988b51176)))) (q (q (q (w 0x21be033886f0dd6 0x1fdc0708f8712dd 0x331c03388a30d5e 0xa64437809e9267) (w 0x21be5978d708533 0x2072542c1fb1579 0x9c1ba481d80e2 0x2a9c3e88e3c9587)) (q (w 0x3b7c2de85850962 0x24ac47f47d18c1a 0x24ae19e837491ff 0x2b5e52f82a70ac1) (w 0x3f823e8c6e90fa1 0x1ba4136893f064e 0x1bfa193c5850b7a 0x2b5c49d85550896))) (q (q (w 0x66c49988ad0bb2 0x3e46638277055a 0x19c19388a700ce 0xc9c1588852864f) (w 0x50c7cd432780ce 0xbec41884671da6 0x389413b8cc71e22 0x112e19384b100ce)) (q (w 0x119e47b86b714bd 0x112c1a780f9198e 0x23fc602444b869e 0x19c71287d100ce) (w 0x27c14c844b064e 0x3e42338dd28533 0xa64225c34f064f 0xce403883748533)))))))) (q (q (q (q (q (q (q (w 0x132c6b787990df6 0x115c20f859707a6 0x216c4fc832514be 0xce66af834f01f2) (w 0x215c16b8c930e41 0x2284258892d1242 0x492233c0670532 0x215a37fc1a912f6)) (q (w 0x119c46386ff0562 0x1bf204fc299013e 0x131437a841d1cca 0x3646b982fd0882) (w 0x3e416180d701be 0x40a14cc3d51bbe 0x26c37e813f0082 0x12e426287d70dea))) (q (q (w 0x19a417d82fd1fbe 0x37c06c88e51ae6 0x377c07c82c30532 0x1644239857307aa) (w 0x228c434866b0892 0x62c3fb883b114e 0x21471286e9013e 0x4f214cc067113e)) (q (w 0xbec2ba83e907ce 0xab41558121031a 0x9d432b82830502 0xac40c542758c9a) (w 0x115a14cc09f0532 0x62c04f44678b56 0x1fa41d688ba8ae7 0x1b9c2b984b1013e)))) (q (q (q (w 0x144c19043ad8532 0x12c417a8cdd04b6 0xeb416182fb0dce 0x12c43738ea1013e) (w 0xbe461d85730532 0x15cc14c84b10dce 0xbe40af877285f3 0xa6437385730962)) (q (w 0x3f546ef883c85f3 0x35c2b982990dce 0x355422242f985f2 0x1ab410986510ba2) (w 0x1bac17a877319ba 0xa642b982138962 0x377c70643ad85f2 0x634671451381ae))) (q (q (w 0x186467286b70ada 0xc8427782430716 0xb0c74982fb0286 0x191c2d2851301f2) (w 0x33747f886ad1e56 0x27c37582f5125a 0x19ac2c882990962 0xbe41d6857301ae)) (q (w 0x2d4450387028533 0xeb6158857285f3 0x7bc75042998532 0x150c15044ef83e6) (w 0x111c32886590d56 0x144e17a84730882 0x59c37e8f7115c9 0x1ec52181b90326))))) (q (q (q (q (w 0x604384802a8b57 0x193422182a1066a 0x16c08146ff8c96 0x4f409f8575019a) (w 0xb41ed8bb307ba 0xcb2016c09b123a 0xe4141827506be 0x60410d8bf30a96)) (q (w 0x26c29386ff005a 0x90c24285aa805b 0xb406f80d90246 0x21a422486690fae) (w 0x1254453881b1146 0x3e403d811111ca 0x1a8423987f71bbe 0x144c25684b51fbe))) (q (q (w 0x27c335844907aa 0xbd4712883b0532 0x21437488a70ae6 0x19c41d8fd900ce) (w 0xbd4610402d875a 0xa6401685730962 0x21e2033c02d0dd6 0x1ab42e485cb1bbe)) (q (w 0x19c06b86eb05ea 0xa6401685730962 0x60c38b402d813e 0x21611a81d280cf) (w 0x20ea016c3ad0059 0x3fbc7df409f9f1a 0x20ca066c09f04ee 0x33442b821b9fde)))) (q (q (q (w 0x8d626080be819b 0x236214cc7010e89 0x22dc1afc8e11c4e 0x144e2388fcc875b) (w 0x15ce373802d108e 0x1b9c0168d13116d 0x1b9c6898b868b57 0x15ce06685730b56)) (q (w 0x13c4423866f1e61 0x16ae0168fef0962 0x16ac37186d10759 0x33401685730b16) (w 0x144e3718512875b 0x33401683ad1186 0xeb4289885e875b 0x211a066c02d019a))) (q (q (w 0xacc1a7802d1fda 0x1ec66443ad819a 0x20fc4508f6f0ae7 0x3fbc42343ad875a) (w 0x221a2d5c02d1186 0x16ac2388cc11212 0x230a066c3ad019a 0x1b9c36888b706be)) (q (w 0xb41d680cd0dc6 0x3e4584882a819b 0x2384260807b028e 0x22042a784491de6) (w 0xb4401860d108e 0x51c27f435f819a 0x200c46c83ff075b 0x23822d5c4c1005a)))))) (q (q (q (q (q (w 0x3341af85ab1d4e 0x24d21afc02d1152 0x200a2d5c02d0d26 0xffc2d584c1075a) (w 0xd7c01688a911b2 0x62a1afc35f0dd2 0xd7e066835f0566 0x11c43148cc10315)) (q (w 0x16ae1af80cd0dc6 0x35c0168ddf108d 0x17466aa85d08c53 0x62c1af86290425) (w 0x3f72109c5ab019a 0x334109818b05ea 0x16ac1af84b109e2 0x3361af86eb005a))) (q (q (w 0x84e34082fd0d79 0xd7e46483ff1401 0x18a62cc85970ab1 0x19be213846b08bd) (w 0x1b462cc85970ab5 0x3f1237fc5f11599 0x38c37e47098dc2 0x1c860c78b3e8e2f)) (q (w 0x11023e8c1290d3d 0x12a428b47e98952 0xea42db487989a6 0x1c8457882ac91cb) (w 0x23fe13b80db01c6 0xe3c1ca87f30835 0x12ac28c81510a2a 0x4445e483769213)))) (q (q (q (w 0x25ee077810e9267 0x1aa4500c2d712dd 0x1a1c3fa885101c2 0x1a1c66e802d0956) (w 0x199453b44ab8956 0x242423584aa940f 0x58c0b2865a8957 0x2bde17b86ac959b)) (q (w 0xb440c4b118b8a 0x12ae26984aa9637 0x11ac6f080ed1591 0x5c40c8b2b884e) (w 0x2cc607087f4965f 0x1ec50b821f0371 0xf8c3194b3f82de 0x2d9e4f9811296a7))) (q (q (w 0xd925b8cf490f9d 0x32525c0c3d9002a 0x133c4844b8789aa 0x1a943238b009213) (w 0x2e3e0a389369603 0xd9a5dac2e516b1 0xd6c6734bc588b6 0x7c0864bd78bf6)) (q (w 0x55405a401f8222 0x149c2bc856a97ff 0xbbc6664c118cbe 0x7bc1394c218d12) (w 0x17c6ed4c2383d2 0x12bc21f405f9baa 0x3c4a617cf61185b 0x2f442294c3b85c2))))) (q (q (q (q (w 0x37cc39e847902b6 0x299410985df045a 0x16bc33c8a8911d2 0x2dbc22682aa97a3) (w 0x371c0ad874104fa 0x33bc3bd87791cea 0x19e45e884c708ee 0xe22226c5af0756)) (q (w 0x1142af4bd1892e 0x4b609681110086 0x3126197833108bd 0x1a62639c4a10fa5) (w 0x1e263bc69f1cb6 0x1ecc2dd40798806 0x15e42a445bb8e86 0x19f433d8df29913))) (q (q (w 0x325670e8616991b 0x15c2660c0011071 0x3922662c16102ca 0x2142666c4e709c2) (w 0x1bb464f4cd3805a 0x33ce50a87a499cf 0x5ac3aa82010365 0x346e2c3881e9a27)) (q (w 0x299a6b9c4271599 0x365e0f681611db6 0x36f632e86cd1e11 0x11426b9c6851ae5) (w 0x3a0a6fcc41f08ee 0x24a42644e01874e 0x38363458fb09253 0x383e0b2815f0a8d)))) (q (q (q (w 0x2b326b9c6651ae5 0xe72711c6770cca 0x1b3c5514e25885a 0x16f42a54e3d8d0a) (w 0x252272dc16502be 0xfa468f4e7b879a 0x3a0e09f866507ca 0x3a5e0ce83530ac1)) (q (w 0x185a74dc3650cdd 0xd942344ea79be6 0x1b1436386510bea 0xf641b24ea98cca) (w 0x247c68d880a9d7b 0x2f4c1504d1b9506 0x57c5254ed3901e 0x292e2a385d302ca))) (q (q (w 0x3b6e0868de50225 0x15d41ad8e251359 0x584009800d002e 0x2d942a549ad82ca) (w 0x38961a5845696cb 0x365c5338c1706c5 0x292a6cbc1610026 0x292e0b2815f03ce)) (q (w 0x20a415b8d970b55 0x5722d5c449005a 0x2ab606b810b155a 0x152a6cbccd912f9) (w 0x93276fc3491312 0x3b45cd42998532 0x3b8600680170512 0x1cfc33b849d12d1))))))) (q (q (q (w 0xc2c33187b70d96 0x204c07d88210bda 0x175c6c184b91046 0x185c1118d9707a6) (w 0x1abc2d383ff0c3e 0x1dc3a7824c81f7 0x1274499838900f6 0x12e4411881309ea)) (q (w 0x18e45fd8a388e9f 0x109c332874f12d2 0x5c35780fb0f7a 0x208c4098013001a) (w 0x365c1e980c31b06 0xffc30f86170446 0x199c3a740fb8b4e 0x17643de8821084e))) (q (q (w 0x3ec41884c1156a 0x360c009800d002e 0x88c6cb83d30186 0x169c1ff861f0c2e) (w 0x4c00680170f4e 0x37b476940fb905a 0xb5c250849d1292 0x4c0b1869b0d32)) (q (w 0x1d3e411881302be 0x208c40985ad1471 0x1a6c626874e9da7 0x19dc6cb83ff1da6) (w 0x343de8427159a 0x1d3e4168013002e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(2,1324114371378741267),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,729663412976517148),(15,2147663877),(21,5369266217),(22,16979533911),(26,66800826099900788803485832),(35,901258132033129809413424119852),(41,9076843046387410083975),(43,9408979023553701060770),(47,1148550411634647175),(48,1040449722765156487),(50,62127104729095),(51,1062975421308903557),(53,26391030841351),(57,508962289739964421),(60,74962256284679070644772881),(66,72241877799447149084442760),(67,68725651497020),(68,572024229395554336),(74,846776247694688277),(78,60480052076566),(79,1008898681346629672),(81,42540184482971909164453014456585420950),(85,7181475876),(87,7674566190327542120583),(94,117654254436385),(95,572019281996005463),(97,68726255132717),(102,139103523110999),(104,12081062043),(105,14161494171),(115,2751725575),(125,1135032461362602081),(141,11275280437),(146,459414994304696340),(150,463926293533294599),(151,9298167939327409668244),(156,8191336241416805433486),(164,77380661434345518640513104),(171,9445746397716005126289),(172,222108194734179),(173,218259904036963),(174,120960709066900),(187,10773348923201055662084),(188,10773389486384832880644),(194,810742502202318980),(195,1026915284316102788),(196,1026919682362613892),(197,139103724535895),(203,1157564203730337832),(207,10847144907794660253702),(210,9445872497405791338684),(211,95668787273862),(214,1139537711398051893),(215,37782953708079925550268453),(223,563012083210911821),(224,30225949706249592599789572),(226,27204004155144888637243396),(231,8597119579990615269518),(237,13221101609),(241,1806001728584532012),(245,6375989316),(248,1040455223880638614),(250,62129789599789),(251,102266259734690),(255,22542538678277),(260,71335183677961894102442152),(261,563012083211083824),(262,508960089374457885),(263,4787215711312213245700122248380584),(265,8523595835),(266,62871669742819887916654734),(267,12819161110),(269,810740298816348212),(275,3355828239),(277,3557064724),(282,572019281996030039),(295,1013430876867526816),(308,77380587593332631719485585),(314,571994192244858543053206716438),(323,102266662445202),(332,32038674262801896899411984),(333,77380587629366377950445736),(352,53881573187643),(353,1044962115666501694),(357,77380587633858430155210914),(359,563017029805056045),(360,1144046262788087982),(361,1108009767241474203),(371,2555747037188128539523617407418372),(373,981902380337037398),(374,103915996954786),(376,1139514621721690274),(380,14942159954874275610630),(388,139646433239073),(390,1148522920420991122),(391,9445881522747256332450),(401,80273342496835),(402,67),(403,69825901289542),(405,216060880781411),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(412,69276145549399),(414,1459221259950268420),(419,125358017388676),(427,463926292795170823),(428,12027736550504854511622),(431,16107004001),(433,117661570228358),(434,126457663250566),(435,126458200121478),(446,53331616120840),(452,15053020595190753755202),(454,923326993851793540),(456,20771337619641134942900394858547036164),(457,932334193106534532),(459,563017031214809165),(460,986377388634980484),(461,71335183677961894102401192),(462,119860593524899),(470,53332622835741),(488,19949194611138482535448580),(490,69826572378191),(491,138003475005509),(505,1010193228122421062063626649629),(506,108312969494662),(510,307041169708493860410606764060),(524,2150158270771006118239077111218180),(530,1751949738842415122),(549,8523669591),(550,2576175538829759760667910886580290),(560,999917878962077846),(563,279806489139381418887819214852),(573,441403896880578610),(574,262472305979617089645590052891),(577,4685932413567103205380),(578,572007736318550042),(583,9408956502255955804280),(584,120411020026004),(591,56630687858729),(595,77380661330740736307159092),(597,1153060607929049209),(601,9335169517714511872120),(603,76170591758970140002713796),(631,9445872508950931792053),(649,1139547610225057972),(658,213861857525859),(660,15436906723),(662,9408947493957323702462),(664,999917878962077831),(686,56631425687559),(690,616568497283720817802066059390),(691,9187550532977523703905),(692,594278926303732231058777817224),(695,1071984270166769830),(697,5838807072),(713,262474118076930293647676858374),(718,77380144857966263972266129),(719,140754603065569),(720,995365344221339735),(721,67627347927078),(725,9335133492212134584407),(731,13429734148748914294828),(732,13429788193594314162220),(733,307042076882518952194490089516),(739,633898146676441616215547707565),(744,633901773527709959893470904492),(745,1135039063399170220),(746,1135037413527748780),(755,13503584177088541540430),(756,13503521126143398363182),(757,13503584177088541343790),(758,13503584176538181550126),(769,1144046262788341966),(770,1144046262788341934),(771,1080995317645164718),(772,1144046262788145326),(773,1144045712428351662),(777,283753167957860360),(788,7181492294),(789,572019281996005414),(820,1946337297),(822,126457663250575),(823,1108009218291196102),(833,2271899778577775274351287710793772),(840,1144052860663316666),(842,277332120402588641210264829996),(849,1153024869437792305),(856,1000293939306824141793743487026),(857,999917878962077719),(867,1153061708313116862),(868,125355601207437),(872,7181492262),(890,8032148673972105493696688343695401),(891,1751936540138848260),(892,53332622934045),(893,1769950938648330244),(894,1787965337157812228),(895,74357830281905344760897734),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,81920126541853),(900,9335174030110903541857),(901,123314344747334449559617602),(902,1108007568553853078),(903,6510116881),(904,972895727079120967),(906,1026940575633997924),(907,14647012061239258005510),(908,8523702366),(909,9445881522748665594029),(910,574473998380395573308752715798),(912,262463237744544753136515039236),(913,3350811),(915,3318049),(917,3219749),(918,1319612968828518444),(921,3252519),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(933,3285297),(935,41875671743593886447147103164773810222),(937,9297974246605583335548),(938,59380540940324),(939,37480611392548597035008028),(940,1819512526996881452),(941,90712930852872),(944,103915996954748),(945,14647106646730057334788),(947,3252549),(948,3318085),(950,140203907317905),(951,14462706768234515324934),(952,3252551),(953,9445872497403442266260),(954,2150158270771006118243477641109550),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,1801489334743490578),(960,1837518131762454546),(961,2271892347914856037619194541916176),(963,138554573168781),(964,136904097587350),(965,140204712960173),(966,26391030702085),(968,3219805),(969,15089828501748629823497),(970,3318109),(975,80273342496875),(976,9408947495606255190178),(977,3285359),(978,756685010740740136),(979,1026900988382969956),(980,277331515939669825596911108140),(981,1134987379439861884),(983,77380550740384577997488252),(986,1143994578694602878),(989,1080944183911415920),(990,963850593599782998),(993,1035908187637710950),(994,1008886589873487968),(995,810728206269186100),(997,657604719426961424),(1000,4612172440174707580949),(1001,80273342496796),(1007,32038969451239472898433028),(1012,1013430327178838164),(1016,609136020754362200886062203014),(1017,1153060609002791128),(1023,508950742586228783),(1028,9408924968811891458255),(1030,1121520016703504534),(1032,9408947495607328972962),(1034,486444288650321940),(1035,572019281996005417),(1038,6778568709),(1042,47834124582919),(1045,314470623664994976676175855620),(1047,1144011620587798544),(1051,1031448572636463213),(1057,5192893615759984097132625320607870),(1063,486444289657053225),(1069,6912925703),(1075,454900949786730537),(1077,2150098844208105591415719610859524),(1079,56630687809558),(1080,563003286044237904),(1081,1117012568181407864),(1082,56631426277455),(1083,56631426015279),(1084,1013430327178821792),(1085,1153061709319733421),(1087,77380587633869427754893516),(1089,1116972980930379896),(1091,77380587588826834210062484),(1093,56631627382820),(1098,508950742452011053),(1106,62128917299292),(1113,5838544903),(1119,22542136090629),(1125,69825901322327),(1127,1035926876180766772),(1129,887268506998317097),(1131,62128782958640),(1138,13429734148748914237484),(1139,463924093772251215),(1140,69827377741886),(1141,77380661380308377741394082),(1142,140200551743650),(1143,110621398472192531379150926),(1144,9408852908468805959840),(1145,9408812373322977894598),(1146,56629546762262),(1147,56631157776406),(1148,172881056695185275556332245608118544809988),(1149,572024230469492798),(1150,1153061708313116883),(1151,982956430162043181591093911573),(1152,2147663889),(1153,8254898198),(1154,1013432525396541492),(1155,51682885394454),(1156,9445872500154771898583),(1157,4161183766),(1158,1153061709319864540),(1159,7969804170247281492020),(1160,999887088206897294),(1161,1148557009912430812),(1162,76471790025011701868167220),(1163,141303955292256),(1164,1153060609405583580),(1165,138549270642784),(1166,12819202210),(1167,60480052568134),(1168,140204712886460),(1169,136350247354464),(1170,572010485164728400),(1171,140754601959511),(1172,262472306053458114634320543810),(1173,11953940561512666038276),(1174,140204712886453),(1175,140202833838296),(1176,1148557009912398040),(1177,74357129229057795259891720),(1178,141295700902008),(1179,53331481591837),(1180,140204511797470),(1181,572017632124526614),(1182,1153060609606779061),(1183,9335137998565172445353),(1184,102266461036706),(1185,136905774579798),(1186,9445872508951536042172),(1187,1153060608666992819),(1188,262470492037476332793191841836),(1189,572019281995571222),(1190,896315842521899142),(1191,120960776331412),(1192,140202833264782),(1193,55528894136325),(1194,633901772789628505770020831377),(1195,9445872508950931939516),(1196,139100904914972),(1197,69825498669118),(1198,9335052421375286984858),(1199,77380587521269540660576461),(1200,140204712927420),(1201,572019281996005438),(1202,9445881507354093682848),(1203,12080971897),(1204,563017031214735452),(1205,563017030140600349),(1206,16644374581),(1207,4026966036),(1208,1108009218291196054),(1209,69827377725500),(1210,9076816018191838306482),(1211,68725651243059),(1212,12818202662),(1213,10133602312),(1214,62128917299232),(1215,1044961022799651021),(1216,1139547611433074904),(1217,563000534983155732),(1218,13540387581146570522690),(1219,2271904730338006202848682145497134),(1220,13221101638),(1221,4161183782),(1222,9445881522749001547998),(1223,69826370846779),(1224,56631627259945),(1225,76171182117838041390874820),(1226,310770916827136005),(1227,463926290513526825),(1228,7748515297856420847648),(1229,549711271242537766875483488391),(1230,11207589910),(1231,76171182117838041390874757),(1232,563012082606932016),(1233,4026966052),(1234,563012082606768164),(1235,103912238432364),(1236,463926291520200745),(1237,6308945939),(1238,76473634960693279736823971),(1239,1153025970023956541),(1240,62128917282848),(1241,9445818464106941382829),(1242,140754200363223),(1243,563017031214342189),(1244,1148555905367113890),(1245,10133700616),(1246,62128917102633),(1247,5369282601),(1248,109408991060009),(1249,6308945990),(1250,69825498636358),(1251,3557081110),(1252,118761349423125),(1253,671095724884533289),(1254,1153024870445277344),(1255,633901471333153050184327233708),(1256,53329065590801),(1257,4698177577),(1258,1139547059999326328),(1259,10133700628),(1260,563017029805252677),(1261,8892262985418631422092),(1262,1040433780048076967),(1263,77682671415708311308050484),(1264,9076798003793396162710),(1265,1044961022798503973),(1266,9408947487359112798355),(1267,7584096323),(1268,60480052248614),(1269,4612194984565687418948),(1270,9194176532),(1271,92370050818182),(1272,56627600588808),(1273,11275468809),(1274,9335097462319832473764),(1275,69825297104934),(1276,5839142982),(1277,963849490866184201),(1278,2147549191),(1279,9445881522749001547966),(1280,12684009492),(1281,563017029805285453),(1282,29139205685253),(1283,140204511600855),(1284,131948911960085),(1285,53331481591816),(1286,47833453740054),(1287,5839044646),(1288,1044961022799282309),(1289,67103426624814251081089166),(1290,2751725590),(1291,454892702174330888),(1292,68723033743380),(1293,68723033915421),(1294,8389042205),(1295,139646433468469),(1296,53329870954518),(1297,572025878662783005),(1298,572010485164728352),(1299,6510329873),(1300,2751725588),(1301,999903581619470359),(1302,120960373522453),(1303,55528894308390),(1304,9371909852130196578344),(1305,9261373541367915528358),(1306,810716658913746996),(1307,1148553160883421371),(1308,311992929939422362203222278210),(1309,572024230469419055),(1310,572018181410177046),(1311,1153058409375654104),(1312,1153058410315186401),(1313,3221561382),(1314,139646432878613),(1315,1143983578611621938),(1316,8560320698774472663204),(1317,1135039063063830691),(1318,572025878461669447),(1319,68010194893611054185111712),(1320,59380406312996),(1321,1044961022799282285),(1322,123151745196053),(1323,118761685811348),(1324,8855473082259450224692),(1325,9445818464106941358256),(1326,60480052420678),(1327,495452589698629654),(1328,62127104729096),(1329,8892267488468502978696),(1330,572024230469492830),(1331,1121523316177813670),(1332,572025877991931983),(1333,74357239914028594649227462),(1334,123709488136340),(1335,9076811514592278274246),(1336,1108004270018969750),(1337,262472305979671133941301526556),(1338,1153054008510218385),(1339,140204511772897),(1340,752170964209033238),(1341,60480052568102),(1342,314470321470415540720478142508),(1343,77380144799411771899838671),(1344,2251609936497372893390938084573223),(1345,60480052314153),(1346,4685981960860659458085),(1347,572024780225306694),(1348,69827377872990),(1349,77380144799411771631329440),(1350,9445746394417134698656),(1351,77380144799408473029337248),(1352,563017031214735420),(1353,20605184105320900974636625557790441476),(1354,118760410349661),(1355,62126970511368),(1356,62126970707985),(1357,8781505959783715618961),(1358,9076843046387409543207),(1359,1765480327390117934),(1360,1153060608667295932),(1361,9445872513900143747260),(1362,11342733364),(1363,9335137994716412084412),(1364,572025879736934494),(1365,9445881518900173889726),(1366,990910120890474517),(1367,77380587521266241387331744),(1368,130303671771268),(1369,1085495069048594558),(1370,69827377856604),(1371,8892371100950437871782),(1372,1842008535035191302),(1373,9335137996365947928745),(1374,572019282331623472),(1375,62129655119889),(1376,56631627399206),(1377,38484316323845),(1378,999917878961684551),(1379,1459221260218761286),(1380,1139534415280095380),(1381,139100905914530),(1382,137455463973027),(1383,77380587557302186238763224),(1384,69827377872958),(1385,77380661402831873436385442),(1386,9445881518899099295766),(1387,495452589698629695),(1388,9408956494009484279928),(1389,9224493560170953719986),(1390,62125158727697),(1391,906210496653181138927253831743),(1392,4612194980714644938793),(1393,131400163344446),(1394,6936791013411459964949),(1395,563009333827960868),(1396,62128917086216),(1397,2150190453584585897409895756611588),(1398,32040334685968253793730592),(1399,102266460979345),(1400,218257487486980),(1401,1004372543476129879),(1402,572019281996062761),(1403,1153060608667254957),(1404,1085494518219399313),(1405,508963389318750249),(1406,16912310332),(1407,572025879736918076),(1408,633901773380059439514267467926),(1409,1117010915222388856),(1410,32038784983802034472189980),(1411,37782916774036839080493084),(1412,17594132267013),(1413,999917878961037335),(1414,60480052568105),(1415,1026939476390346884),(1416,1153060609002799277),(1417,572019282331623504),(1418,7584178224),(1419,1148557009912176828),(1420,968371786755506323),(1421,139102583545977),(1422,138553499295951),(1423,9445872508951535780027),(1424,17114833111),(1425,572010485097168925),(1426,5838979091),(1427,507923),(1428,9445881522747390746814),(1429,1139534415212740754),(1430,77078171589914098054824056),(1431,1139534412863791190),(1432,117653515968533),(1433,6308978775),(1434,19949194611137382822494212),(1435,633901773896662832675353378978),(1436,13221019656),(1437,125358017388709),(1438,13221855373),(1439,55528894357545),(1440,1139532215585505332),(1441,56631426072617),(1442,56631627399209),(1443,140754603065566),(1444,140754603065439),(1445,77380587588826834210062545),(1446,77380661434360918045065336),(1447,1117015317564457080),(1448,1823994134915096582),(1449,77380144848943670346965168),(1450,69827176046639),(1451,8523227183),(1452,4649056922774018572332),(1453,981897982156251301),(1454,47832111587335),(1455,1144034165945630846),(1456,1148550408748531872),(1457,1148557009710989502),(1458,69219341984054531471556688),(1459,92368640671764),(1460,7584178256),(1461,138546787393569),(1462,120960776290325),(1463,68726054076475),(1464,557135586600159664677950226448),(1465,8389484636),(1466,563003286043754525),(1467,1026940575633998021),(1468,8412697201091672653972),(1469,68725651243067),(1470,68725651234845),(1471,9408965508355497582782),(1472,1035947775090065607),(1473,62129789829217),(1474,633902378211985201893505482950),(1475,77379554463065167384281233),(1476,122408425186410819356295234),(1477,141295700902000),(1478,119688342092277903713206338),(1479,6510190621),(1480,77380624248099210146070544),(1481,13355319304),(1482,33853833920188962826453008),(1483,486444287844851717),(1484,314470623812366244741155962896),(1485,136903963369620),(1486,9408979023553701462238),(1487,311992929939435873002104389698),(1488,980486898419940586668159139869),(1489,1148557009375502556),(1490,9408979025202968518818),(1491,13503584177088541343783),(1492,122602056712224),(1493,27491079413798),(1494,122603130593312),(1495,3288719382),(1496,68726255394893),(1497,1080987069898653895),(1498,38085775481295445602713629),(1499,1135029716073300092),(1500,77380661380308928101482672),(1501,59380540940356),(1502,2751774756),(1503,1153061709319864501),(1504,55531578957860),(1505,20605184100368234123130393486312914948),(1506,1035947224662728838),(1507,9076798001593969721415),(1508,9076798001593969074199),(1509,454917444944371744),(1510,9445881516150925017278),(1511,121504558719084),(1512,1010196854899879905402200621122),(1513,99515802632220),(1514,968373435821629468),(1515,9408884439714182652111),(1516,68726725247067),(1517,9076770979996205965510),(1518,74357498236005667501834374),(1519,633902378359595187678180262094),(1520,633902378470248625024578281678),(1521,8191327264457340993574),(1522,1144052860663341242),(1523,4685981960860659916841),(1524,69823657410009289765077124),(1525,9371914346387263750270),(1526,1153061709319905485),(1527,7674638264415596716172),(1528,8892267488468502978700),(1529,584376917884796147473245946020),(1530,1148557009912447183),(1531,53331616104480),(1532,756673463385301032),(1533,68726255534157),(1534,130307430326404),(1535,8301971678658546483336),(1536,463924644199129120),(1537,2990405),(1538,139649319157812),(1539,56629009989679),(1540,56628204453895),(1541,2150190453584585924434242635448324),(1542,98414478770258),(1543,7674638256168252850309),(1544,1121527164602982598),(1545,1148538315999994054),(1546,68725651431484),(1547,1148554809681158351),(1548,131407076188294),(1549,131407277514886),(1550,557138307421240675575851663511),(1551,68725987065885),(1552,1139515171880190099),(1553,1080966726785761424),(1554,9445872513349582594196),(1555,9445872513900143747292),(1556,1148550411634221218),(1557,633902378359595183829352505478),(1558,1013428677508702404),(1559,69219305189674169667272909),(1560,62128917282833),(1561,74357424381469331744276614),(1562,9187514495383337353363),(1563,68723436593188),(1564,62129319985231),(1565,562979093835259945),(1566,120960977502356),(1567,8892375604550803300525),(1568,572025879736918108),(1569,1085497268072390820),(1570,1121526065091354820),(1571,815243901531111464),(1572,609133602681357510002217107588),(1573,1121527164602982497),(1575,262471701406067351385574752260),(1576,56630687957000),(1577,1148557009912316094),(1578,15053034108739421585474),(1579,7583858705),(1580,563003285842878496),(1581,633901773121827541580049399988),(1582,9445872513349582594236),(1583,9224480049372071608498),(1584,55528894308372),(1585,9187491980684071469216),(1586,120960776290437),(1587,53332488618013),(1588,1153060607324987597),(1589,8187830325),(1590,5050887022253606544883087913500724),(1591,9445881516150320775343),(1592,8302034753247350751377),(1593,5387052824449413554269),(1594,9445881521099398504670),(1595,309517654729598767095030841372),(1596,5839020054),(1597,9445881514501254799550),(1598,9445881516150522241214),(1599,140204713017569),(1600,5839020053),(1601,1153061699789250623),(1602,8892344075504718577824),(1603,88255274414892394825711620),(1604,9187519006130528878756),(1605,1153061708313141438),(1606,37783470270965980770877486),(1607,140754603090127),(1608,2535578531063748523536143618441232),(1609,4026966045),(1610,2292179711394285029385142635282476),(1611,9076770979996205965462),(1612,9445818456959042052256),(1613,118761350340756),(1614,9445854497302611026145),(1615,1153058409979633880),(1616,1153058409308528856),(1617,9076798003793396162695),(1618,1148554809748234456),(1619,1108007568621101254),(1620,9076798002144061571207),(1621,8191327264457945694343),(1622,999917878962151559),(1623,136904097587335),(1624,72846340682231216505757705),(1625,9076838537839242788999),(1626,1121528813937500375),(1627,9335137996365948010660),(1628,9076770979996205637767),(1629,119859250946183),(1630,71637304344289428509073540),(1631,6308945987),(1632,8412679167448890220630),(1633,1139543212782297220),(1634,1108013067185733795),(1635,5838979125),(1636,5838733320),(1637,74357129229057803783684231),(1638,9408843898519966613556),(1639,7181320242),(1640,1130525566757953671),(1641,1139528365549494324),(1642,77380661308244735987212496),(1643,62871780490838325389951121),(1644,10939539489),(1645,1040457421158686884),(1646,1139548159779504309),(1647,1153061706366836926),(1648,936845489248239752),(1649,51682885287958),(1650,1144046262788145329),(1651,1121528813870391512),(1652,2147647507),(1653,454892702778163205),(1654,9408924972660920205478),(1655,314468809833471633322033012780),(1656,7342691439533838475398),(1657,6198763607988143128598),(1658,5192923331459230677564811543740584),(1659,56627600588807),(1660,563017031214538822),(1661,508963389252026455),(1662,51682885484566),(1663,6308945982),(1664,8449626711987856973988),(1665,252559716987521837668862312452),(1666,563000534513369133),(1667,131957436235919),(1668,47834259144711),(1669,563003835598651442),(1670,121504558719036),(1671,563012082607030308),(1672,122601385639958),(1673,463926289976598566),(1674,62129655373895),(1675,59928753053766),(1676,262470492332655769768214151186),(1677,9187527977038114512966),(1678,9261373532570748764310),(1679,631423777755100336306609701014),(1680,572025879535558743),(1681,490917101146767368),(1682,140202833797270),(1683,9076798001593970114583),(1684,71939646596776409890603142),(1685,15944260919304),(1686,609138741206458775317888958598),(1687,75264155684703894810968198),(1688,131399223705680),(1689,6308945958),(1690,1148554810352263394),(1691,131957302001805),(1692,14647174208971610841094),(1693,53328260284424),(1694,138003474841748),(1695,103907406004244),(1696,16912310364),(1697,1044962115666583639),(1698,9445746396616225054880),(1699,98229908794118235862171714),(1700,633902075796053850299794063534),(1701,9335137996365679403184),(1702,139103322169492),(1703,2576128482901506729126833940480006),(1704,9999654948),(1705,1148557008704381090),(1706,1153060606586691772),(1707,14026326024),(1708,56631627538473),(1709,463922444504473622),(1710,5839044627),(1711,6912925715),(1712,1842020080779714564),(1713,4094124070),(1714,6912614447),(1715,128106796458149),(1716,60480052543575),(1717,60480052568151),(1718,5838635016),(1719,311992929976338370547801489474),(1720,56630687973398),(1721,140204712845475),(1722,5838782483),(1723,13503584176538181550119),(1724,9335083949869669654692),(1725,436899746758762513),(1726,68725986533393),(1727,563009333559263261),(1728,1013431976379072662),(1729,68726725271643),(1730,7674732831760427630725),(1731,53332421533776),(1732,62127776063527),(1733,139103322169540),(1734,2515298598550835422096582739853378),(1735,1801492083522560018),(1736,47833453936662),(1737,999917878961578119),(1738,1040455223477985427),(1739,89617781760094),(1740,69826371084375),(1741,69826370846742),(1742,2576128491667288936085707345477676),(1743,124809335308436),(1744,53332622811168),(1745,262463237744553761983627837444),(1746,56631425810439),(1747,72240992499850645983035528),(1748,1319590975911280644),(1749,2028404386586195586886435954900998),(1750,62129789739056),(1751,136905774579814),(1752,1008926177124515936),(1753,262470492037476332790507159556),(1754,60480052051990),(1755,69825901010991),(1756,454892702778335252),(1757,549710667369995814319500083332),(1758,77078356174462170967818414),(1759,572024230469533775),(1760,69825297096763),(1761,8560329705974398263431),(1762,119687567288493311217205314),(1763,572025879736934462),(1764,1824010627858006032),(1765,454892702644117512),(1766,12818505781),(1767,9076870067985174806567),(1768,572025878663061566),(1769,5839044670),(1770,1148550411634647238),(1771,262474119626695511910847709250),(1772,117661570228361),(1773,1148550411634647206),(1774,69827377856572),(1775,5838807060),(1776,139103322169477),(1777,56629010014249),(1778,218257487486985),(1779,21103969149531606475260609450996088876),(1780,56628070391816),(1781,6912606249),(1782,68726724976693),(1783,1121522765952377038),(1784,20771378196846996932004104412875571244),(1785,309519165997544756919495245870),(1786,2662693),(1787,56628405936150),(1788,51133398310982),(1789,14610330271413866733609),(1790,56631157776425),(1791,2150190453584585937947240675246101),(1792,6241755206),(1793,980481760485000033621063688206),(1794,68723436593172),(1795,56630687957060),(1796,9445881521099197178046),(1797,9445746396616225063057),(1798,9408947483510553804963),(1799,129757943210147),(1800,51683154124870),(1801,55531914371117),(1802,6912548900),(1803,1148554810687815905),(1804,3221561380),(1805,1652879341253935148),(1806,279808000370424893023302664236),(1807,486445391383273513),(1808,4612194981816908029993),(1809,1148536116573659259),(1810,51682885623830),(1811,572019281996062807),(1812,68726725247027),(1813,2150158270771006118244577354039340),(1814,572019281593335895),(1815,55531914207237),(1816,17614319710183555543598510614759227398),(1817,1148541614803255456),(1818,279807395833728110513388732462),(1819,238715522013962260),(1820,47830500802579),(1821,9445881521099398504638),(1822,1148557009375502524),(1823,1085497268072390852),(1824,54407786769205916978675764),(1825,626467786025566774630070681732),(1826,734156016010969188),(1827,906210194089666827543739220009),(1828,981897982156111924),(1829,2150173131189928839054456693186604),(1830,9298172442926566744188),(1831,1035947774888738918),(1832,10804756496),(1833,141304357847136),(1834,9408924972108949561510),(1835,47834259169287),(1836,10805313564),(1837,1139543212245418147),(1838,8892375604550803234985),(1839,981897982156013608),(1840,1153061708514320559),(1841,67623992074276),(1842,5839142919),(1843,1153061707239112815),(1844,1040457421158785193),(1845,119860593524764),(1846,77380587552798587014054061),(1847,10847144917140509089798),(1848,74357719601440902302277839),(1849,6641507992001781465140),(1850,572024230469156911),(1851,51132458631176),(1852,1026919682161090692),(1853,2150170653798176453410861072367660),(1854,76473450434700800018735264),(1855,572019282331172911),(1856,10884056434532395089986),(1857,77077212323189069018562710),(1858,77380144641767090962055328),(1859,7181320245),(1860,628947897750361596845895303334),(1861,32947139568993738032529436),(1862,274855635860932423614562992156),(1863,38085775481295445602770983),(1864,9150598490336890331256),(1865,5838733332),(1866,1117016417612955768),(1867,7382818823),(1868,77078356133923176916418720),(1869,74357424422005577017311366),(1870,9335178533710396661980),(1871,9335137994716478775460),(1872,77380587593326032837787810),(1873,623994323909329235073576566948),(1874,572024230469533743),(1875,2535581008154118112601959209320494),(1876,5192928280801130306443336580513926),(1877,463924093772226582),(1878,62129319985199),(1879,5050929127934815293999836757803145),(1880,131407545245776),(1881,2292164849161604518157858751168516),(1882,74962182511230070920511590),(1883,140204511797343),(1884,5369282577),(1885,1476558855),(1886,126457864577158),(1887,1044962114592628775),(1888,97314363244624),(1889,5172633493308612027649046307143830),(1890,17614319690375608294463698737041571844),(1891,572019281995948054),(1892,2150190453584585906418744278794244),(1893,38085074311364760412979222),(1894,311992929644143834490854539286),(1895,77380144799410672119685280),(1896,262473513614020486333089488900),(1897,3306344764068223512995088833364046),(1898,37480611392548597034950684),(1899,37480611401557445557133340),(1900,53331011706888),(1901,218257487560724),(1902,1044961022799544357),(1903,8707894651363746152528),(1904,1121517267924049973),(1905,9445872513350387933409),(1906,1148557008569884834),(1907,633902378470293669817414828194),(1909,9445881522749001294014),(1910,9445579739237803376800),(1912,74357498236005667501695111),(1914,51682885648391),(1915,631419546256495266526410383522),(1916,2068969202770926079232633208881156),(1918,77380587593330981109899426),(1919,999903581216817175),(1920,77380587593332631719747760),(1921,8892407130847169839230),(1922,9445872508950931685538),(1923,810742502202318983),(1927,47831507533831),(1931,2147647505),(1933,508967235126427693),(1934,311994441502579288907440308268),(1935,238718270792957957),(1937,77379554490089513927573649),(1939,1139547611097522392),(1940,14905541226988338266156),(1941,1153060608063275196),(1942,810740295393345556),(1943,1139509668617052212),(1945,1139532215585407016),(1946,131948912320545),(1948,1148557008704340130),(1949,136347495702561),(1950,8560320698775479451781),(1951,136349106503713),(1952,51683154124822),(1953,9445818437715709255840),(1954,92365486620705),(1955,8191286718314249896081),(1956,8301967182756507205777),(1957,62568921720526574835605640),(1958,1139536614974398628),(1959,62129789829197),(1960,139103053660188),(1961,1044962122512277637),(1962,14905446626656480772125),(1963,125358352932996),(1965,11207614486),(1966,98962556485665),(1967,74357461319990176701268134),(1968,125908712800453),(1970,1747451636101980164),(1971,44535388880904),(1972,163423802734133856290178482180),(1974,69825095983126),(1975,126450683093025),(1978,69822545518633),(1982,1139543212379906212),(1983,76473450461723493535613024),(1984,9335079445721628950732),(1985,55529364168745),(1987,38085074311364760614322205),(1988,47832312840221),(1993,9076870067984973611171),(1994,29139809861661),(1995,53329871052829),(1996,53332152655892),(2002,53329065648150),(2003,53332152754205),(2006,136349106503689),(2007,1126035161941237938),(2009,8117513256118170828932),(2011,619044376919515665840421159092),(2013,77380587633862830148223186),(2014,454892702778335261),(2016,33853833920188962692194320),(2017,1143983581094649897),(2019,6510133265),(2020,77078356174452266839121942),(2021,262463237486299344951694114820),(2022,9445872501804441993396),(2023,77380661420846272550281435),(2028,9999933481),(2039,6912925737),(2041,8191336257911895883918),(2045,98966181159044),(2048,5192925804921273132636621099106478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf141e98f6116c9 0xaaa5b2c16502be 0x1a40848b271f96 0x152c19a837900e2) (w 0x1a742d285af16b2 0x1d3c24b8d830a02 0x208c409816502be 0x1a2c5b286770d5e)) (q (w 0x1ef43328427159a 0x3ec0098017001a 0x1d3e1ff8d97105a 0xabc13b827f05cd) (w 0x1a40a38109055a 0x152c19a837900e2 0x360c280869d0b4a 0x204c0b2815f092e))) (q (q (w 0x109c56686770d5e 0x88c30b42e78cca 0x36241738ed30c3e 0x365c1ff8b650e9e) (w 0x2b3434586af105a 0x343de8665084e 0xb9e07d8013002e 0x1d3e22f8c1b168d)) (q (w 0x109c00986d908da 0x3d842a54b478cca 0x1f2c2d2809b16cb 0x13d40a5813f0d32) (w 0x4c00680170286 0x313625c816502be 0x313428089c91d25 0x313656686770d16)))) (q (q (q (w 0x185c2fd85a516c9 0x35c42eb882116cb 0x194420e84290d96 0x11cc08180f9189a) (w 0x5940af8013002e 0x3ec25c83ff09e2 0x19ac6cb830b0892 0x3832626c82d05ce)) (q (w 0x2d92706c395071e 0x2d960b2815f0bae 0x198c3e18cd915d9 0x4c0068017189a) (w 0x365c17383ff1046 0x1f0c7f787a495db 0x2bb441485790b0e 0x4c006801705ce))) (q (q (w 0xb9e30680fb1496 0x37bc56683950d21 0x161e21381f30cc2 0x2b4417e82ff1d4d) (w 0x3400b87c30bb2 0x20c441688130026 0x174c76f857495db 0x1a441ca838f0c12)) (q (w 0x109c5768667159a 0x12f426084c30f7a 0x183407d82e71062 0x4c006801703ce) (w 0x7b40b2816102be 0x3ee6cb83ff03e6 0x15ec0778cd919e5 0x26b41688cc508d2))))) (q (q (q (q (w 0x12e40f6860d0cce 0x3ec0b2815f1e9a 0x20c426087bd084e 0x4c00b800d1b2e) (w 0x1d1c15e873885cf 0x934552896f1b36 0xac2c7810b0212 0x26c46188e0f06f2)) (q (w 0xeac2d885a50752 0x18746c686171aca 0x208c409860d0cd6 0x14ac07d869307fe) (w 0x17646cb84c3097a 0x3400b82e70f86 0x346a2d8c8310026 0x1b944da845f0692))) (q (q (w 0x16c4414866108da 0x109c17387c30bb2 0x5c41884c10f7a 0x365c25c8013001a) (w 0xc2c6de42e781f6 0x206401685ab1052 0x263a2d5c1ed1ae6 0x185c71a85b185fa)) (q (w 0x1f0c29185d91d5a 0x130c25e83ff1026 0x16ac17387a71062 0x5c3068d9701f6) (w 0x38d2576c013001a 0x1aec30b82fd05fe 0x262c021819e989b 0xddc0d48aa50e6a)))) (q (q (q (w 0xe7c1a485911712 0x1adc4d685750ada 0x19ac62685d70bc2 0x208c409816502c2) (w 0x1e9c26184bd07fe 0x2b3433b854f05ce 0x1ef42138aed0cce 0x18342d588310982)) (q (w 0x4c00b800d1b2e 0x12d4770404381f6 0xacc16887c7135a 0x10c414846d08be) (w 0x1ef42138aed0cce 0x3ec2d588310982 0x4c00680170c1a 0x10e6cb84b903da))) (q (q (w 0x2f6207dc2e30fd5 0x294467542e7892e 0x368a0bac0e302ea 0x64c16d80e301b6) (w 0x285c4d18db91876 0x5bc4118813167e 0x20b42d5c27700f6 0x206c37886731f9a)) (q (w 0x1f1c15b87a50086 0x5c00687a70566 0x206c3788a410026 0x38843e149ad8086) (w 0x26b47e6865f105a 0xadc3e387a508e2 0x3400b87a70566 0x10c40d86f10026)))))) (q (q (q (q (q (w 0x161c2678690935b 0x19842138acd03e6 0x26d426b8b468b0f 0x2cbc2c34a178de2) (w 0x3fbc3de82b3142e 0x32843e182b70f4a 0x10c40d86f108e2 0x5c009800d135a)) (q (w 0x26b60a98a8c8b0f 0x146250bc45f1d7a 0x17440d24a518762 0x28a22e8c4b11542) (w 0x24247b08d450286 0x11ac2588d8b0ba2 0x1d843d282a101ae 0x58c0f3860d0562))) (q (q (w 0x10c40d81ed02be 0x220c01687bd0d26 0x4c00b800d0b0e 0x1746021881b0dd6) (w 0xac0a183ed049d 0x292c2bd87a51452 0x35c19a8a91103e 0x1a7424a8441087e)) (q (w 0x206c23582d7105a 0x5c00685d10086 0x2b3433b860d0026 0x14623b0c4270cce) (w 0x133c74d4aed8952 0x135c50b4b2f872a 0x191c59786910dbe 0x10c40d846b03e6)))) (q (q (q (w 0x26220f9c013084e 0x37cc21f83c9079a 0xbfc17e84950936 0x371c554869d0d36) (w 0x204c33288310cf2 0x109c23582d70fa6 0x10c40d87610f86 0x5c00685d1105a)) (q (w 0x7cc56646918026 0x174421387610d22 0xf340c78c8c83e7 0x18f422989f9055a) (w 0x204c34e869f182a 0x4a4088469181f2 0x3e4348807b1bbe 0xb5c3e982b10f4a))) (q (q (w 0x174441681f31032 0x1a460098017001a 0x35c1588ddf0f49 0x57c0b186910542) (w 0x1a460098017001a 0x2ad433b8a071061 0x10c40d85a712d2 0x199436f874e8ec3)) (q (w 0x109c23584d90026 0xcd41f6802a8e9f 0x2fcc2a585171313 0x1d3c4188ab50b4a) (w 0x57c0b1846b1496 0x13640a1882d02ca 0x10c40d8761103e 0x20b434887bd03e6))))) (q (q (q (q (w 0x5c009860d0ba2 0x262421f45d1801a 0x12542358427049e 0x10c40d81430ba2) (w 0x5c00686910f7a 0x58c04a45d18026 0x1744514409582be 0x7cc04a82b10f4a)) (q (w 0x5c00686910f7a 0x169455a40958026 0x174650e87ea83e7 0x1c0c20f84c51de9) (w 0x38c07080db094a 0x113434d46918f2a 0x208c4098a910d3a 0xb441688310cf2))) (q (q (w 0x5c00685871106 0x2543e380fb0026 0x161c441802d105a 0x3ee0098017001a) (w 0x3ec3a7c6df124d 0x2d923b0c0431036 0x185c2d3881f1c1a 0x12bc254839c8fd7)) (q (w 0x1b7c0a989649027 0x10c433b8acc903f 0x204c26d851d0d3a 0xb8c36f881f092a) (w 0x10c60a9802d105a 0x5940b083d91ebd 0x15d42eb87ea9047 0x10c41f6882306c6)))) (q (q (q (w 0x1f4c3b088210cc6 0x10c40d816502c2 0x20b422480950f8e 0x342c38883005a) (w 0x3ee07d8013002e 0x1b7c26b8665142d 0x2542e887c682cb 0x10c60098017001a)) (q (w 0x206c2188b2b1059 0x3ec3de80950086 0x10e0098017001a 0x256330846f08bd) (w 0x17640c685750f85 0x3bc6cd82af0bae 0xcc4197833308d2 0x11ac6d840fb8086))) (q (q (w 0x80461c89488863 0x185c1128639058e 0x1764315861d14ca 0x6a4618824c858f) (w 0x1d0c2c7874718aa 0x169410085450e72 0x36b462686170e2a 0x1e7c199860d07fe)) (q (w 0xe4c19683990646 0x1f0c2ec8043071a 0xbfc17e84c3097a 0x10c433086670d6a) (w 0x10c1c683990726 0x110c1588ffa8b0f 0xcc4196894b0f4a 0x118407786670f86))))))) (q (q (q (q (q (q (w 0x12e4021832f0b0e 0xe646c58db08b0f 0x1eac1c68393065a 0xb1c1d584fa8ba3) (w 0x19fc2e883ff0c2e 0x17642c38aa914ca 0xc8c3cf86670f86 0x130c62a42c78086)) (q (w 0x2bc22c3ca271862 0x65403d802b132a 0x1d1c2c3824d1296 0x80439e87390e86) (w 0x17641ff8dad0c2e 0x36c426c866e8ba3 0xc8c3cf85d10c57 0xe341cc8393065e))) (q (q (w 0xbfc17e82c70086 0xe4c197862a8d6b 0xb1c021838d0732 0x1d866f986988c57) (w 0xe6408881471cd5 0x1fae021838d0726 0x6d4124802911f1 0xa9c07a80f11486)) (q (w 0x1e7c17e87eb0546 0x1ec574852b0646 0x208e23584428fd7 0x136423448f981ae) (w 0x36c447c810f01de 0x15ec3d2807b0fd6 0xe4c198832f065a 0xb1c021838d0732)))) (q (q (q (w 0x15ac11d86088fd7 0x2542c848f98ae2 0x23fc6fd496589b2 0x5bc63081b30492) (w 0x25946d880010f8e 0x1e7c0d087a505fa 0xcc41c683990646 0x23e43f587a70892)) (q (w 0xcbc1c986af058e 0x63430683330086 0x23e40e181a692cb 0xcbc1c986af058e) (w 0x259430683330086 0x259623684428387 0x1d0c3a385870499 0x161e30b82010e72))) (q (q (w 0x6a431583ff1b5a 0x8742eb83230f3e 0xbf40e185750c12 0xcbc1c986af058e) (w 0xae430683330086 0x3ef473549898512 0x9dc4c485810f4a 0x1fac3d3838d0732)) (q (w 0xccc163832f11f2 0x183402183930d5e 0x36b417e85869313 0xc8c3cf800107fe) (w 0x182410e85d70892 0x70c4c487c70aea 0xcbc35788f90fd6 0xe4c163860d0666))))) (q (q (q (q (w 0x1f0a0e1c62b0086 0x10fa0e1c1c30d6a 0x199c07d421d88d6 0x1aec25c85d90f86) (w 0x1e92163c1c30d7a 0xaa43e181950562 0x70c25c80fb0cce 0x27da163c2c70c7a)) (q (w 0x175c3338575031a 0xb1c4b186bf0f86 0x10c0e1832f0666 0x11ac2e88db0858f) (w 0x3ab44c783230f3e 0xaac07784610c72 0x12e419786bb0c7a 0xe4c1c685d912c6))) (q (q (w 0x199c3e180430732 0x6344c545878386 0x1f1c3e185d70aea 0x12e416389630d7e) (w 0x70c2c3832f0666 0x70c2c380fb0086 0x70e26b809481f7 0xb1e07d84eb0f69)) (q (w 0x10c198832d1331 0x11a4077810d01ae 0x10c198832f058e 0x161e07d87b50cca) (w 0x161c0a380430035 0xe4c1c6845f0862 0xcc419782c70732 0x3ec3da86650086)))) (q (q (q (w 0x3ee06b8a948037 0x398a163c16f15cd 0x10c64db82e102e6 0x1e942388fd90885) (w 0xbac1968331056a 0xe641c683930036 0x19cc25b45878086 0xccc5ee8579019a)) (q (w 0xcb419882b5065e 0xe4c2c3801b05d6 0x197c0218399071a 0x18ac62887c28c57) (w 0x1ec2c38db107fe 0xe341c9801b05d6 0xad43d280430732 0x161c07684428b0f))) (q (q (w 0x10c196833108e2 0x1254339843e8c57 0x1f0c32f88f909f6 0x18343da82350982) (w 0xcc4197832d0666 0x36c41ff801b05d6 0xe641c683930c56 0x272c3e346738086)) (q (w 0x1ad615b87a50b0e 0x1ad4222849515cd 0x5bc0218331065a 0xadc3d285870f8e) (w 0xd3c4de46b58b4e 0x1c544c985790f86 0xccc30686930d6a 0xbac3158db1065a)))))) (q (q (q (q (q (w 0xe3415b87a50036 0x18ae02183990726 0x36f435ac1ef050d 0x390c32d8579061a) (w 0x18ac3d580cd0d0a 0x161c15b86730cba 0xcc419683330c1a 0xe341c9801b05d6)) (q (w 0x12da186c0430732 0xb4198832d08e6 0xe341c9801b05d6 0xc3444180430732) (w 0xb8c0708982896f 0x18ae24a87d30b0f 0x3eca339c5d91ad1 0xcc419682890c56))) (q (q (w 0x6c175802d0f56 0x10c1cc838d0726 0xbaa315c30d1106 0xe341c9801b0896) (w 0x252238ac0430732 0x126c16e82e51d4a 0x11145e987eb8946 0x25a42d38a91092a)) (q (w 0x1c543e18e690f4e 0xc8c3cf867907aa 0xb43d58331065a 0xe341c9801b05d6) (w 0xc3444180430732 0x2f4c0958e928e2b 0x2a4424a844501ae 0xb43d5833112d2)))) (q (q (q (w 0xe341c9801b05d6 0x1e9c18688830732 0x4ae021832d1cd2 0x8941a58e81033d) (w 0x240c73289f9055a 0x18ec33d8bfb01f2 0x1e9c095863d0c72 0xc8c3cf87c31cd2)) (q (w 0xbac01687ab065a 0xe641c683930036 0x1e9418688830086 0x4ac27883388257) (w 0x1e9431587c70e2a 0xe341c9801b05d6 0x4ae25b80430732 0x1a7219cc6690f95))) (q (q (w 0x1f4c56a862b824e 0x111424a85030a16 0x1f0c06b86630886 0x3e47f78ddf0222) (w 0xcb403d802d0f56 0xe4c00d82eb0662 0x220c0218399071a 0x12de09584b7061a)) (q (w 0x25cc38ac1270fa5 0x44406b8445092a 0x12dc3da80f91bbe 0xcc4196812b00f6) (w 0x6c175802d0f56 0x10c1cc838d0726 0x114200dc30d1106 0x13ea095c41f1b06))))) (q (q (q (q (w 0x32a2186c3ff0976 0x18ec22a438d899e 0x1e963458fae896f 0x1d0c6f982e50d35) (w 0x1bcc20a8e0a9207 0x36fc3f58a9092c7 0x1fae2d38679156a 0x110a4c1c0db0df5)) (q (w 0x2d7a4c4cc9b1ace 0x221a4c7c40b0822 0x2852443c471184a 0x1274280499581de) (w 0xd6c37f499987ee 0x222e44588c68dff 0x327c4e5cfef118d 0x281e159886293ef))) (q (q (w 0x238250bc0d71451 0x3fbc6d74a07940e 0xb8c14a4a4b9286 0x221c471880701c2) (w 0x2624213889d13ee 0x9dc23881671482 0x231a14ac84b1496 0xec0c4857913e2)) (q (w 0x292c3788a41052a 0x212c03d828902ce 0x3841718296852b 0x22b47e1884a910f) (w 0x278214ac8e1052a 0x12fc22b49f189c6 0x238415b829493ef 0x292e06d8d02852b)))) (q (q (q (w 0x259254ac0ff17d5 0x2596213803f0076 0x22ea14ac295140d 0x269647188dd134a) (w 0x133c7b08c2d16bd 0x218a503c42709aa 0x35c0b3829f0456 0x12a42578b80853f)) (q (w 0x3d82566c5190a3a 0x2fa4232848707c2 0x2372597c667084e 0x1ec4254b4792fa) (w 0xfc54a4b6582fa 0x2f6614f84270886 0x2fae306882f0c61 0x30961f183e708c1))) (q (q (w 0x30b63f3840d17d5 0x1c461b8871109f5 0x36ec0488d930161 0x121c0f2825d047e) (w 0x2fac6128b5b0c16 0x1c441f683ff11ba 0xcd464d870f0fce 0x2cbc4c484950a86)) (q (w 0x110c220803f17b2 0x246418829f084e 0x28741ba8b6510c5 0x118440388e30692) (w 0x2444568a071592 0x109c221833517b2 0x38544254091853e 0x2874431817d04bb)))))))) (q (q (q (q (q (q (q (w 0x1c464038167118e 0x1a403880b90df9 0xd843bd83750f6a 0x3c0c23484750692) (w 0x23745f587110cce 0x26c45fb893707da 0x201c0a384a10a02 0x238c387888911aa)) (q (w 0x150c01f8335115a 0x109c048846b067e 0x11a45c589188e23 0xcd457483750692) (w 0x11ac45684370a86 0x1c4434984270122 0x218c522822a8e23 0x1c4403d884b02fa))) (q (q (w 0x3864425471182ce 0x30b248cc24304de 0x138c5ad4a0787ce 0xc245a34a07940e) (w 0xcd43878543140e 0x11ac38888ad0972 0x352388c091067e 0x63c5de40d58ca6)) (q (w 0xf240be89491096 0xb9427e850110c6 0x23540a382e3126e 0x19f440381671112) (w 0x238c34c869f0cf6 0x57424a85a50b7a 0x11ac4568711053e 0x1240884a078122)))) (q (q (q (w 0x36c38b4b5b80d2 0x1ee45ad822b0e2f 0x157c2ac82290bd6 0x12e443a84690692) (w 0x5f4431830909fa 0x125421381671112 0x1484463825d0c1a 0x281c2a28e3f0c92)) (q (w 0x1c4414f815d02ce 0x976048846b115a 0x23741ff83090a01 0x1c440ae849504ba) (w 0x24423588ad053e 0x156618488ac84bb 0x2372388c09108d6 0x385442585851362))) (q (q (w 0x22b40b38667118e 0x57424a809108d6 0x1c4414f825d0a82 0x9c05d81c0940f) (w 0x28a467b83750222 0x11a4425834900f6 0xfdc46e84b90b0a 0x222428089b109fa)) (q (w 0x22b4295842702ce 0x57424a809108d6 0x1c4414f825d0a82 0x1ec499429f940e) (w 0xffc5b2c4b90a83 0x15ec46e8b471096 0xa7c4634bbd8aee 0x9743888a07177a))))) (q (q (q (q (w 0x24423588ad084e 0x218c6fb884a84bb 0x3bc54a818302fe 0x3d6c2b8429f84ba) (w 0x3bc0be857b10c6 0x24412e845b08ba 0x1c4614f88c70a4e 0x2ef2503cef117b9)) (q (w 0x22b42138a070612 0xa7c46387110a4e 0x11ac12e845d08b6 0xec22140918122) (w 0x29aa14fc03f04bb 0x2a5222dc66706b6 0xa7e213846b053e 0x3bc4318a21100d))) (q (q (w 0x222ec29f115a 0x212c22e87118892 0x218a14fc29f115a 0x24442587111f86) (w 0x11ac213825c88bb 0x1ed426a8caa84bb 0x12bc25480e916be 0x9740c4843f0886)) (q (w 0x222a0c4c46b084e 0x59c26c883117d2 0xfc19a846b1176 0xa7c22e88ad0312) (w 0x109c3f441898122 0xfc2138b0e84bb 0x237448c8ce0853f 0xdd41b8806307fe)))) (q (q (q (w 0x117638787e70692 0x2c60588133016d 0x4ce0e3826f11f1 0x2c40e681bd0ae1) (w 0x199c22e84690266 0x148429187e7118e 0x109c0b385390e1e 0xebc54a88ad066a)) (q (w 0x11ac1a3838b0776 0x4ce01f88bb053e 0x238a0dec88b1175 0x2d1c5ba857f127e) (w 0x12e445683af028e 0x6f45f48d95068e 0x1ed440383351062 0x199c2328bfd06c2))) (q (q (w 0xcd42138167037a 0x624099843b007e 0x4ce01f8a950122 0x3b3a0e3cf55100d) (w 0x8ac60241cd895e 0x62406b8167053f 0x117609984270886 0x1c464be84970b71)) (q (w 0xdac1b48ba91265 0x363c23c84fc86d7 0x1c4638884fc8fd3 0xda408882a50abd) (w 0x1204280864506de 0x1dec3f4871118aa 0x300437e80070e0a 0x222e06c88068e23)))))) (q (q (q (q (q (w 0xcec38880f1021a 0x1d5409681bd1796 0x222446a854f0a46 0x11ac456844902ce) (w 0x1ec404888bb08ba 0x6f63f48d0a825b 0x57219dc06913f9 0x14e41b78501092a)) (q (w 0x1fa64458d028e23 0x190429182ad044a 0x43408880d70e22 0xcec0d48889003e) (w 0x41c1498c049117 0xdc73c491982ce 0x2914602493f816e 0xa8c48c89fd8226))) (q (q (w 0x22b40b388bb1116 0x624099845d08d6 0x380c0de488b8122 0x24c12885e70b72) (w 0xfbc20083ff0ef6 0x1ee43d687490e26 0x1844a688628127 0x12e43f3822b08d2)) (q (w 0x13fc03b81070e22 0x14e41b5809306ee 0x59c46a88310a6e 0x22b40d484270892) (w 0x1c57880ef08d6 0x1c0c09688c70cce 0x117419d888b164e 0x24445d81890266)))) (q (q (q (w 0x41c14f40079112 0x724158893e80c3 0xfb420087e7029e 0x15c41a4806106ee) (w 0x36b446e857f04da 0x634681821f0452 0x1c32085210552 0x11ac45681a902ce)) (q (w 0x1c0c09688c70cce 0x117419d888b164e 0x1e44480910312 0xdec1bf84cd1b41) (w 0x2224578879b000e 0x117423588ad0892 0x44c06f8806800f 0x1c42003c00700e2))) (q (q (w 0x434088864101ae 0x59c44580070556 0x22ec22e846b115a 0xab2003c0910266) (w 0x1c4432085230fd2 0x7c086811101ae 0x18419d81a91112 0x1c4fe816703aa)) (q (w 0x22ec22e846b115a 0xc2404881890266 0x1e22e846b115a 0x268a030c2fb1215) (w 0x9dc66382ad1d1e 0x59c46a82b110c6 0x227407c802d11c6 0x1c82048c295000e))))) (q (q (q (q (w 0x36c071809385b6 0xab411589a31876 0x2354431812d84ee 0xb447181671112) (w 0x30f2099c84b01f2 0x49c3e841898952 0x2e44310856e837b 0xab416b8349031a)) (q (w 0x1a64714869f096e 0x18344178e3f0b4a 0x94633488068393 0x11cc5af84290885) (w 0x2dc1ef84150826 0x10a458740ad815a 0x1054209847316be 0x27bc02780b3081a))) (q (q (w 0x2cea018c6c90062 0xc405b80ad0826 0xc636482510fce 0x7dc248831705a9) (w 0x191c326847305da 0x15c437985f31e06 0xfb41a486370c62 0xcfc2a1802b06ea)) (q (w 0x15dc0c0807b066a 0x12540e440ad8a4e 0x238c3358473088e 0x15dc44e80f9005a) (w 0x62420a88428393 0x15dc3f381c90de6 0x2b41288e3f0b7e 0x50c0c680310302)))) (q (q (q (w 0x4440da824301ae 0x1ec70c8ddf118e 0x19ac0b388311fde 0x2274099884b01f2) (w 0x50c66b8b5e8063 0x6244c780f90222 0x8f411f8a12815b 0xd242ba860903de)) (q (w 0x10ac22984550972 0x12bc222864b083a 0x50c0c480ad0716 0x149c0c080f90222) (w 0x31dc093869e815b 0x107c6c184528313 0xfe40c4812914e6 0xac1ba83c70c2a))) (q (q (w 0x156427880ad066a 0x1f9c144888911aa 0x4447f788c715ba 0x2ebc121802d11c6) (w 0x237470c824901f2 0x6346ef80d70062 0x212c099807b036a 0x1c44e809102ce)) (q (w 0x49c40340ad852a 0x377c08880ad134a 0x212c07c816700f6 0x227401680910062) (w 0x1a7a003c295000e 0x2cf2018c2e50b5e 0xe8419e40918422 0x2b246f08ffa815b))))))) (q (q (q (q (q (q (w 0x1bac7e64133884e 0x72626789e08313 0x3d82128c5271911 0x1bbc4da429589c6) (w 0x160c3708cf4853f 0x324323849285ab 0x109c12e81c9099e 0x7f40fd829686f7)) (q (w 0x36bc2b28c1086ff 0x13646dd43df8a4e 0x124636d8bb888bb 0x31947fd837b01d9) (w 0x10b4254846b0882 0xd4407e845686f7 0x133616b876c81fb 0xf6c29bc3b11c91))) (q (q (w 0x2a7422b4539890e 0x197c2a1c0f91a66 0x15962bc85270ab3 0x21522dcc4a91c91) (w 0x39222f3c67912d2 0x3922310c4110816 0x1c4626a86c9895e 0x3d8472484b5087d)) (q (w 0x19746298eeb09c2 0x109c23688610d9a 0x1c4e430880f1dca 0x3924479835b0b15) (w 0xc4443d8b17095a 0x203c15b8ba511da 0x11b443086cd136a 0x3eea3a4c713084e)))) (q (q (q (w 0x3bac2708e49096a 0x109c389874918a6 0x1b34342865d08da 0x233c4e1471390c2) (w 0x218462984b90316 0x3f223a4c71310a2 0xadc419886101f2 0x21441f385fb10ae)) (q (w 0x2fd44308b410e26 0x1d2418788611682 0xc3e43086cd101e 0x1c4e42b82b70435) (w 0x14723a4cee51dd5 0x1fba3e8c31507ba 0xa6c37cc4950df2 0x130411a885d0dc2))) (q (q (w 0x2184066830f10c6 0x1fa615b88611e5e 0x2f6a421c4131e01 0x3fc624487b86b6) (w 0x117a445cbe90202 0x109c23686611726 0x1ec42e83ff1752 0x1fa442882b71066)) (q (w 0x246600480ec919f 0x325c61a836516f2 0x109c236866108ca 0x263e7fd8b0e927f) (w 0xb543f98995127d 0x11b446786e11e4e 0x1fa44288861028e 0xb563f782b71066))))) (q (q (q (q (w 0x1b86204840f1c91 0x218416a851310a5 0x11bc0c445138a56 0x12e418e85188fd3) (w 0x3b8c62e885d017e 0x218c42884710962 0x214c43086e3061e 0xc3e289885505aa)) (q (w 0x109c62d8133192d 0xc3c330846f1212 0x2184371851310aa 0x1fa2099c2d510a6) (w 0x62c428846f1942 0x214c371813310ae 0x1882099c86105aa 0xb5628c851f099e))) (q (q (w 0x32d2187c0ef121d 0x133c37045138b12 0x1b222c4c5190a3e 0x16242548589151e) (w 0x2032371c1530b13 0x109c5cd8c651ff6 0x12a431047e9892a 0x55416a851d101b)) (q (w 0x1bc430e824b0f9e 0x14740aa87ce85ab 0x179a467c3ed0806 0x4cc16a8a591942) (w 0x1bc446782b71066 0x12bc47842d590ba 0x179e2688e490c42 0x233e43186f10b3d)))) (q (q (q (w 0x147463183d90a6d 0x23f43458095062a 0x1bc426b86c70d82 0x100c125861a812b) (w 0x1b5c65088550b4e 0x14de0998fef10ae 0x55428e880d18c5 0x1f3c0aa86d70bce)) (q (w 0x17bc2fd885d0a6e 0xb5229bcfef10ae 0x183423787e909b2 0x334460d81c285ab) (w 0x70e26b846f0ca2 0x70c5ef87d10d89 0x11bc33086f1194a 0xec420d45e789ae))) (q (q (w 0x318c28e8c130c42 0x162c18a85fb0ac6 0x70c37182b70d8a 0x25426b86f1194a) (w 0x32920e1c46f0cc2 0x70c65085e70b06 0x11bc33086f1012a 0xb54371885c812b)) (q (w 0x26b20e1c46f0de2 0x86c42842d5882a 0x70e15b88570386 0x146a10dc9a70641) (w 0x11ac2c445639a1a 0xd2c0398c4e8b13 0x391a039c0f908ae 0x1cc42a45e7930a)))))) (q (q (q (q (q (w 0x21347f788570aca 0x13ec24e849710b2 0x20cc1ff885f0266 0x159a2b2c85f056e) (w 0x1c822b3c65d1556 0x275c3c4461b84fa 0x30aa371c4fd0972 0x3334609868b1946)) (q (w 0x4cc3498c9b025e 0x26d4213846d0cba 0x1f4406b86e28fa3 0x51c09984a10db2) (w 0x217c04a88530fde 0xadc2b98832812b 0x214c0a3809510a2 0x1b8e42f87ef08e2))) (q (q (w 0x1b643718c9f0e25 0x1c4e04a885110be 0x1abc46785d70a6d 0x20cc371809510a2) (w 0x14de429885f056e 0x19443458707025d 0x14dc27885651d6e 0x2144371871310ba)) (q (w 0x4cc34987ef012a 0x19c46a1409590be 0x3fbc42b809510c6 0x14de42f82b71066) (w 0x38b424e849700e5 0x327c650885d10aa 0x21347f788570a6e 0xadc419813310b2)))) (q (q (q (w 0x217c04a88630982 0xbf417f8b0480e7 0x1bbc2c186748a6f 0x3fc60787c68acb) (w 0x119422f8101026a 0x2b041a4814f084e 0x1cc4288661032a 0x4d642f82b71066)) (q (w 0x217c232c6ef193d 0x19c409a88568ce3 0xfb420087cf04e2 0x25a442e413589f6) (w 0x217c0998679026a 0x217209ac09510c6 0x4d442a856518da 0x25443181330cf2))) (q (q (w 0x217c03988510cc2 0x19c651a8132826b 0x1a6442e89df193d 0x1b8e099852b12d2) (w 0x1b8c42a834504a1 0x19e4407888b12ca 0x4d425c86610266 0x217c03988510ce2)) (q (w 0x329a371c09510c6 0x1984291855f0692 0x12e43718857032a 0x1cc4288671026a) (w 0x1c1e42f82b71066 0x1aec17e82ff0ec1 0x21542b2885d14b2 0x12f426186e30e0e))))) (q (q (q (q (w 0x21443308671026a 0x218c33c884d00e6 0x1ce42f8133012a 0xe4a09ac2490c3d) (w 0x51c512467181fe 0x218c09987ef0942 0x1cc2368851012a 0xfb430f407390be)) (q (w 0x21742d38bcf0a3e 0x11c46508855193e 0x70c37881530266 0x214c42f809510c6) (w 0x90c10d46e380e6 0x23a417d81530dc6 0x327c42a885d0b4e 0x4cc33c84711942))) (q (q (w 0x1cc42981c30de2 0x86e04a886310be 0x318c42a84951881 0x12e409984711942) (w 0x1bc442e821b02a6 0x218c03988530386 0x197c64e885f012a 0x1cc42986f10386)) (q (w 0x1ce42f809510c6 0x25612d8acb1df9 0x196a0e1cc2f1c91 0x31c0658463091a) (w 0x2cbc067865a8197 0x32c22084430912 0x32e2938667084e 0x38fa10dc6670dfd)))) (q (q (q (w 0x124a371cf610b7e 0x3d84271811f01aa 0x356213843b086e 0x169433c8a350d31) (w 0x1bfe48a854510c2 0x39ca383c9e51ded 0x7241c6844118ca 0x109c22d81c30952)) (q (w 0x2c06547138cce 0x196c35a86088ec3 0xd842468ccd0aea 0x199c2138cb91952) (w 0x51c796448d871e 0xec3f78cdb0d6b 0x1f1c1a2844301ae 0x109c4078761091a))) (q (q (w 0x123638988530a4e 0x1fbc2a2857b0d69 0x326c21f80d7077a 0x109c2468e491ec2) (w 0x21ec38988530a4e 0xdaa246c667084e 0x1ec4de8ae91eba 0x214c33384271066)) (q (w 0xdae42e848d08d6 0x6841f384eb0c11 0x199c22c85710ad6 0x392222cc57b0a4e) (w 0x2b1c142839f12ea 0x1bdc2b6876513ba 0x185c03880690bae 0xffc295884d06ee))))))))) (q (q (q (q (q (q (q (q (w 0x5ec1a480b910ba 0x3542a285a519b6 0x109c333846906b6 0x11ac429845901fe) (w 0x12346e18f530f8e 0x2e61b5857b0a4e 0x1bfc06ac0ff01a9 0x153c295846b10a6)) (q (w 0x1c1c431821b0c1a 0x3d4c3e384270cce 0x2e42bb8e5d1b86 0x1bfa1b5c80f0a4e) (w 0x1c4c06588531ec2 0x18342a7852b06d6 0x199c38388630436 0x370c7a987c7084e))) (q (q (w 0x149c05c85771cba 0x3543b040cb901e 0x16fc2a48e4901ab 0x149c407839b030a) (w 0x32c05c85770436 0x3547b0436b8016 0x203c1b585c10a8a 0x2e42bb821b0a4e)) (q (w 0x6d44f1837481ab 0x37540c6834900f6 0x153c29588631c82 0xdae2bb860d0a4e) (w 0x61424a803b0889 0x21842d285c1156a 0x14ac48a8e3f0a92 0x15dc30685270a9e)))) (q (q (q (w 0x7ec5ab873c8077 0x6dc0da85b10ee2 0xf1c0c685d706b2 0xdd40158ab70ad6) (w 0x1f1c020836100f6 0x216401d8335068a 0x199c2a784270892 0xdac06a85770a4e)) (q (w 0xee05c80cb1066 0x2e66098ca306c9 0x2cd2065c0ff0f8d 0x65415681ff04fe) (w 0x3bc0878111028e 0xd241a98461109a 0x35603d833506ea 0x1bf21b5cb8108c1))) (q (q (w 0x214a1cdc07100d2 0x12c422cc7ef18ce 0xd8a246c49507da 0x105a35acdd500be) (w 0x12341d88417963a 0xaac3988e6e8dff 0x116c2dc4707855a 0xec437f8509084e)) (q (w 0x1bfe07c86688b73 0x12a43f786210f9e 0xec420b85b910a2 0x12a437045b9891a) (w 0x31d22dcc5b90e27 0x3d7428047618dba 0x1f4624a83ed0f8f 0x16222dcc5b910a6))))) (q (q (q (q (w 0x1f44429850d0a1e 0x1f4647e88f28b13 0x371c16b86a30c39 0x1f44431897314b2) (w 0x12a47248b8107ba 0x12541f6850d0a1e 0x162442e83b10a72 0x123443085b910ae)) (q (w 0x12342c483b1082e 0x143c28484168a1f 0x142624683b10b12 0x12a4724830b19bd) (w 0xec420b83b10a1a 0x116220bc48d0c1a 0xfb420b885d0e26 0x91c6ce4417892a))) (q (q (w 0x1f3c53285ad0c3a 0x188442e8a5916fa 0x214c25487130fde 0x25cc55a8207124a) (w 0x214420b88630cf2 0x21842dc88570a12 0xfb442c884d091a 0xf643e84247892a)) (q (w 0x11b4653441787ba 0x133c6f744598cc2 0x1574604448d872a 0x138c2748e488a13) (w 0x25637480948a1b 0x852287c6650e91 0x85612c814f0132 0x14e636986651dcd)))) (q (q (q (w 0x214a287c6d30a1d 0x19945ce455d9eba 0x86a2c4c5f509ce 0x2b7c35e421b8aee) (w 0x1ae41e783708b73 0x2fb2351c4c307de 0x1141ac46b98d9e 0x13ea022c37106f2)) (q (w 0x2a221acc4c307de 0x25cc15e86991d1a 0x1462389c67911d2 0x34623a4c51d048e) (w 0x2d2060c47f0182 0x19943d047e9829e 0x203402b871a901b 0x2aea38dc6e90cca))) (q (q (w 0x13fa43dc85d0b0a 0x53c05a83ed1eba 0xe22467ca270f9e 0x1c438287ef171e) (w 0xfb417d8377164e 0x21340a780b5027e 0x3f1c3e748f190b2 0x12e425e84c311e2)) (q (w 0x15402c83490082 0x16413688cf00ba 0x36242e848cf80aa 0x29641ff85610b62) (w 0x216442688cf10ba 0x17461b088570692 0x21743e782710fd1 0xddc4de83ed0802)))))) (q (q (q (q (q (w 0xd242e8883300f6 0x3c1202cc05500b2 0x1bcc2ce45d18dd2 0x2ea4231459d84e2) (w 0x135c36f87488fd3 0x23c613880b6919f 0x32bc3c480c7065d 0x19ac039478988b2)) (q (w 0x1be625c86f891fb 0x121c37c871110a5 0x32e08080ca8df3 0x14ea08ec11d1631) (w 0x1be44a747118406 0x319c1ff887a8df3 0x21ee24a88610fde 0x3094230805906c9))) (q (q (w 0x9bc2c286310196 0x884715405990a6 0x36b46e385ad097a 0x16442e8a591552) (w 0x25cc55a85a5040e 0xd6441987cf10f6 0xd1442b80d50e1e 0xcd442c884d0076)) (q (w 0xee4298247092a 0xe402cc14f11e1 0x1c3c1a387cf0066 0x19e44b4885d066a) (w 0x53c6c240d590aa 0x3544308b410136 0xec38783470f9e 0x1be44298495048e)))) (q (q (q (w 0xee2138441066a 0x35627e81470e25 0xaac157827d1501 0x35425e8cef15a2) (w 0x109c01d84428c63 0x315c0658b708077 0xbec4118335068a 0x21744b48dc710aa)) (q (w 0x19e40a98a8d0de6 0x2b24430845b10ae 0x91c2548e49084e 0x109c220803b092a) (w 0x18c201dc4271936 0x32e42c884d01de 0x118c3338de710ad 0x22459184b90196))) (q (q (w 0x25cc16e82e509fa 0x21843f78679028e 0x125425784b510a6 0xe7c2138859109a) (w 0x16dc2918b6e8197 0x1dfc42b85d914fa 0x1ec4078866715a2 0x18c4231877719de)) (q (w 0x81c25c84bd1712 0x21644268ab501aa 0x28d44b984270892 0x9bc4f680b08c63) (w 0x20cc25c897d10ba 0x51c0088a291b76 0x1c3c3e787ef01da 0x319419a83af0776))))) (q (q (q (q (w 0x109c4078853087e 0x32c1c5803b01ae 0x3b4008845c8df3 0x10fc1c5880f007a) (w 0x109c37c80cb0076 0x117637981cc807b 0x1fac42e840f049d 0x21540658859109a)) (q (w 0x70c59588610fde 0x31c1c784270716 0x432065c03b007a 0x3bc06b80cb0286) (w 0x432065c03b007a 0x3bc06588531eba 0xf601d80d7007a 0x1dea065c0111231))) (q (q (w 0x24dc0e1c07115e2 0x21644268e49078a 0xe9431846f9828e 0x319c43084c3156a) (w 0xe5424a8b4109fa 0x43408980ef0df2 0x51c591803b01ae 0x124a318c03d0fde)) (q (w 0x18c4389c43f19e2 0x118423186470df2 0x2c8c01e8427101e 0x51c08680ef0226) (w 0xec06580d70fde 0x3922286c03d0a1a 0x93a318c4cf09aa 0x1f3c310809b006a)))) (q (q (q (w 0x43c0a1814500c6 0x293a37cc0d7021a 0x1dc3e78151006a 0x1dde1f283d900c6) (w 0x44c0a189110271 0x3bc23083e50eee 0xec72480d70df2 0xf428688530c62)) (q (w 0xee286885306f6 0xf61b883490a61 0x2e3201dc03b0fdd 0x24dc08984ff1bca) (w 0x21644268147021a 0x1fbc01d846b10a6 0x4340e181128273 0x21343f781471646))) (q (q (w 0x4e41f783f710b2 0x4e601d846b10a6 0x2e820e1c14b1201 0x24dc37e837b971a) (w 0x44403487ef01b2 0x21644268f5d003e 0xec23588530272 0x14c608f8b188a1b)) (q (w 0x2134318caf11719 0x4140838a0b10b2 0x11ac42981390a1a 0x2ce40ae46f98076) (w 0x2e8424a86fd0096 0x214c42c884d09fa 0x37c37c803b08d6 0x41408380bb01ae))))))) (q (q (q (q (q (q (w 0xee3f781390a1a 0x4e60348af10221 0x233a286c0970165 0x157401d886308d6) (w 0x2eb4594455d8286 0x15c17b885d11da 0x128443089210da6 0xec4318665101e)) (q (w 0xbde3f784950aba 0x1f3c1f683491d71 0x19bc3a4851502aa 0x199423584d70dbe) (w 0x1b2a2aec03b10c6 0x57237cc30b1a62 0x1b745e64749868a 0x157417b88528eef))) (q (q (w 0x8f44c642f7892a 0xb2e34286c50596 0x11b463287891735 0x1b3c165455d884e) (w 0x1ec60808cca8eff 0x1b22411c39b0ef5 0x38c4c146c98952 0x38c010822a90f7)) (q (w 0x43a478ca050043 0x2cc4428490193e6 0x38433487ce921f 0x239460180ac9223) (w 0x239601482050a66 0xa8248ac02d1109 0x3df4413491981d2 0x2496416815f0086)))) (q (q (q (w 0x24fe2a48a110659 0x60c3ddc01b0f75 0x10c413493f927e 0x60c1a1854a904f) (w 0x1aae25a86aa8687 0x524b2c1811a01 0x35e23d2c5fb0f4a 0x3d842a249758302)) (q (w 0x260c65e82509307 0x26162bc85271ec2 0x269625484af1cbd 0x1a744d3c2bd1d15) (w 0x114c112863b0d32 0x270e07c8cff1a66 0x1d7c18082c51c71 0x39bc28087330216))) (q (q (w 0x2c941128d5f06da 0xb164d584c11aea 0x3fca3afc155170d 0x8ce61182730466) (w 0x2bda139c0e11a55 0x3c3c37e45cf8b9e 0x15e41ef49ab917e 0x277e3218e6487bf)) (q (w 0x27865608ba7123d 0x278e1558e6f0559 0x380455a83a51a2d 0x23a41168a8893cb) (w 0x12a4257887293db 0x10e0218e4493df 0x209a4fecab3104d 0x1b746474a059cb6))))) (q (q (q (q (w 0x28962bd8f529427 0xf7a535c05d1789 0xa1408e43df8a9e 0x2a060a88f48823b) (w 0xe3254ec3031841 0x11ac12e438d885a 0x105e273841684bb 0x3a0a216c4ad159d)) (q (w 0x16542dd4aab89da 0x222e333888a8b77 0x269a3e8c4e70fa1 0x165c34a49a78b2a) (w 0x27de1a589f68d2b 0x119a0b2c16506cd 0xe5413a4367997e 0x1e60d4807884eb))) (q (q (w 0x119e36d868b1f9d 0x2ace16b85a51bb9 0x15b255dcc290921 0x198c32789b90462) (w 0x1b1c10b856c8463 0x3c3dd42178cc6 0x333c6eb86449583 0x377410289a2959f)) (q (w 0x129455a4add85c2 0xe2433c8df31206 0x29ca3c7c73b0f1e 0x240e55a8ddd05ca) (w 0x2b7e33d84770d39 0xaaa0d9cbab0365 0x32a215fc2bf057a 0x2a8257bc66509ae)))) (q (q (q (w 0x29445464b198dce 0x8f43024a5189b2 0x4041ae813f07d6 0x102c26a85168c0b) (w 0x29361e68a4c951b 0x2c96093812912e5 0xf2e1e583c91511 0x1582594c02d1091)) (q (w 0xdd2595c225045a 0x2bb2056c377015a 0x324c4024aed89a6 0x105e20b851c965f) (w 0x2ce628c83b10a39 0x2cee1c4885b0e09 0x26e25a0c2b71091 0x29441b54b478bfa))) (q (q (w 0x72448d84d9135a 0x9dc15684f101de 0x198423782b310c2 0x13c448b8fef1136) (w 0xdae5a081950a9e 0x2012099c2b30265 0x9dc6dc891b81c2 0x245c65081331172)) (q (w 0x2d041b588c509e2 0x65447a436b88e2 0x2d7e2ab893a91eb 0xc9e07c83270982) (w 0x356a5b8c36317b9 0x159a5bac0f90982 0x1b122b3c6d50bde 0x2ca5c3c68b09ca)))))) (q (q (q (q (q (w 0x1b745dc43bf877e 0x2e465108804971f 0x1c141f9cdc507e5 0x17525c9cb350dfa) (w 0x14f631986350a7a 0x44a5cecb5119d1 0x17523c9c10d0f26 0x37722eac2190782)) (q (w 0x27b22dac5b51c26 0xc2c3bb4ba58982 0x28e42668086974f 0xfdc200885d0f9e) (w 0x112442688591362 0x13f41e4803b10c6 0x21e17b8f5d0a02 0xffc42e84eb0e35))) (q (q (w 0x218c17b880f0a02 0x21c4308f5d0076 0xe6c7b38376810f 0x17ac3db87b90e7e) (w 0x16b470e8d6885ef 0x1a7434f86390cf6 0x21e04388528793 0x1ca266c67714ed)) (q (w 0x4ac6d9407392ce 0x259e3768a408257 0x146c3f784950c55 0x3e408781110286) (w 0x38ba315c6c10cee 0x2ec41bc4a778c7e 0xd2c1be4ba9866e 0x2eae2be896686fb)))) (q (q (q (w 0x1b2a5d6c6411685 0x1a72303c6071372 0x269e33c8ab5134e 0x145a4dccda9190d) (w 0x370434a4517882a 0x319a5dcc35912e6 0x2f161ff8bbd8942 0x13ea0f9c49503e5)) (q (w 0x3a12501c49d1406 0xa40dc4bcd8dd2 0x16bc09a40238046 0x2f3e50986b4826b) (w 0x11cc6ef80d716f1 0x2f6e526898697b3 0x33bc4c381951a25 0x2fa609a8cee97bf))) (q (q (w 0x932193c32719c5 0x3e47124beb814e 0x35725f6c853097e 0x22cc00f8705058a) (w 0x216438580f90222 0x2fb403981a9109a 0x334c430885318b2 0x1ce47e885f0892)) (q (w 0x1cc27b81471385 0x334c430885310b2 0x1f1c47e885f0892 0x334c4308a3510a6) (w 0x214c47e885f0892 0x1cc043885080e7 0x21e10c8ab080e7 0x866136857f171d))))) (q (q (q (q (w 0x215a162c03b19a5 0x24443f744a7894e 0x13de0a18155021a 0x112423588cf061e) (w 0xae2187c86300e6 0x129c23386e10432 0x214447e80730de6 0xec10cc863061e)) (q (w 0xe7c20f8bda8e17 0x115c54488f713da 0x146c25c890508a6 0x334c07c886102a6) (w 0x213442c870b10a2 0x86403986f30c1a 0x35b2385c8fd10be 0xec2148851145a))) (q (q (w 0x1f3c03b8379066a 0x1c2c1f684150dc2 0x3aea370c21900e6 0x73c31b470b81ea) (w 0x169415c826f0136 0x54c3348ab50f9e 0x214443087ef01f2 0x91c01d84b10d92)) (q (w 0x23f410c86e1092a 0x1ca0e7c0730de6 0x91e1238219925e 0x1b2426d81530a39) (w 0x1cc12386df0432 0x20cc2bd82168433 0x25a403d864f10aa 0x17ec56a862b0d82)))) (q (q (q (w 0x1b2428184a70cc6 0x1cc07c84950a16 0x73c42e821910a2 0x23f442f8cd310c2) (w 0x91e27b8072842f 0x3e412382171c65 0x85e431807310a2 0xe24125873713c5)) (q (w 0x18841cb861d0f9e 0x1b14363868b0bae 0xbec1a8834b083e 0x33fc22b890708a6) (w 0xfb4039884d10b2 0x3e40e7885d15aa 0xe5c0fc8e4a848f 0x1a342eb85fd03ee))) (q (q (w 0x203c17d86c50d8e 0x1cc278884d10b2 0x9be33181cf10ba 0x187c6bb81fd1c35) (w 0x9f46f9869b0c2e 0x9bc15782ab1b12 0x2b541f6884d10b2 0x153c331824701f2)) (q (w 0x1444283885d094e 0x86403981cf042e 0x23f442f8cd310c2 0x3be2137c86310a2) (w 0x2ebc32188b300e2 0x11546ae89bf06ee 0x13de07c834b11ae 0x151403c857b1065)))))))) (q (q (q (q (q (w 0x215462b8527066a 0x18844b485a50f9e 0x9bc23a84771b06 0x198c56a824709ee) (w 0x144428384a70a9e 0x86407c821707da 0x21344288cd310c2 0x217403988fd10be)) (q (w 0x85e1878863039e 0xa6210cc0ef1a49 0x91e30b861d0402 0x85c137c2c510c1) (w 0x85a162c8fd10be 0x2ccc3c7430f8076 0x44459287ee894f 0x15ec419807b1bbe))) (q (q (w 0xb1410b85d70ade 0x29e4187885101f2 0x85c187885101f2 0x140e07c8a3c89ef) (w 0x187c29d836913f1 0x16d406182030c7e 0x2bfc07c82bf160a 0x216442687eb0b4e)) (q (w 0x21540e7885d042e 0x85c2f082c509ee 0xc3c42881cf10ba 0x131c2d78902861f) (w 0xec4288d9d1b32 0xbf417f8a8909ef 0x21641878ad1072e 0x217403984f1109a)))) (q (q (q (w 0x85c1628679039e 0x213442c84f6861f 0xe5c27bc07309e2 0x2b4417f82fd0cf2) (w 0x73c52c885d1512 0xb16162830f042e 0xb141a48dd310a1 0x2142187c2170076)) (q (w 0x27943c7803b1c22 0x1cc278884d10b2 0x177c2f082c50692 0xbf40e7885d042e) (w 0xee10b830f0d6e 0x73c42e84f71511 0xe5c17e82ff042e 0x85c33c803b15a2))) (q (q (w 0x85c13781cf10ba 0x19b201dc8fd10be 0x63c0d9407387ca 0x9c44fd8de88367) (w 0xbb401d41cf8486 0xb5c598896e842f 0x9bc2de8b1884df 0x223c5988db8858b)) (q (w 0xb1613b8839058a 0xc8425883070ba1 0x206413782c504da 0xf842ba858c861f) (w 0x8f42048e7d0c6a 0x96c4e68bcd05d6 0x13bc2e186470d0e 0x33744a28f2b1d42))))) (q (q (q (q (w 0xbd440c84b11542 0xea11ec03b0562 0xe9c4ec43e185ea 0xec487896e874f) (w 0xf9616b881905da 0x13be26884db05d5 0xdea27bc0e90ea5 0xbf4164450b9416)) (q (w 0x1bd4288c68104fa 0x15dc61f4485890a 0x17cc54d45458a4e 0xbcc13283208adf) (w 0x198c34586c484cb 0x18864ef8b5c8b1b 0x28a406f8af11429 0x18ae03d81470a16))) (q (q (w 0x285218bc3171599 0x257a336c0f916d6 0x139c59646c98dce 0x1bd65438a648dc3) (w 0xea30dc27f0c35 0x1d45ca47378566 0x6e461d8c908ea7 0x358c3a947c793a2)) (q (w 0x6d42ca82011eea 0x5bc70f89971f06 0x17046a44201832a 0xc4e189891d060e) (w 0xea104c6250411 0x41c0da46259f12 0x3c407a8d4f0456 0x6544c58df705fa)))) (q (q (q (w 0x1f3e0b38d508ea7 0x236c13b8a1b1001 0x66c6b2822e8fdf 0x203e17f82270bca) (w 0x8ba419c8f115e1 0xb6c5bd422f96ae 0x4b60b7812c909b 0xaac15f82251da9)) (q (w 0x234c2234851855a 0x1b2a429c4950d2e 0x89476448559466 0x215e13b890b055a) (w 0x286c17184a112ed 0x236a42ec80110b3 0x217446d485f805a 0x26b2431c02d10c3))) (q (q (w 0xb8c6ee48cf8de6 0x29d4559859c91a7 0x241659b803a91fb 0x2232483c02d1121) (w 0xb44474911805a 0x1bbc36c860892bf 0x149c751825092ef 0x10624cbc1850af2)) (w 0xef4622441981c6 0x149c79e899f068a 0x36c6d5499f8af2 0x9ad8522)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026920227353051177),(2,1324114371378741267),(3,17047003262),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496881),(15,2147663877),(16,3556843525),(17,37936372719621),(21,5369266217),(22,16979533911),(24,563012082002665501),(26,66800826099900788803485832),(29,1474612),(30,8191327264453113282628),(33,89618654216292),(34,12027736550504988786756),(35,901258132033129809413424119852),(41,9076843046387410083975),(43,9408979023553701060770),(44,1085481869137510536),(47,1148550411634647175),(48,12818227222),(50,62127104729095),(51,1062975421308903557),(53,26391030841351),(57,15436669071),(60,9150666050372171538449),(66,72241877799447149084442760),(67,15905955972),(68,572024229395554336),(72,13221798029),(73,20771337532983820851159295846537904132),(74,1139543212245262498),(78,60480052076566),(79,1008898681346629672),(81,42540184482971909164453014456585420950),(85,7181475876),(86,1459221259547115524),(87,7674566190327542120583),(88,8228184702363708260488),(92,631423777459952433327488295118),(94,117654254436385),(95,572019281996005463),(96,262472003489930288054682533909),(97,68726255132717),(101,12080816263),(102,139103523110999),(104,12081062043),(105,14161494171),(106,38388006936217796809031732),(115,2751725575),(125,118760409899029),(126,6308945927),(141,11275280437),(142,118210050556051),(146,459414994304696340),(149,170159130188563171226741929090170740588548),(150,37782843027600637939752982),(151,9298167939327409668244),(153,16711122996),(154,563012081197359145),(156,1787965338097344516),(164,77380661434345518640513104),(171,9445746397716005126289),(172,222108194734179),(173,218259904036963),(174,120960709066900),(178,77077507516135193789915270),(186,59380406329349),(187,10773348923201055662084),(188,10773389486384832880644),(194,810742502202318980),(195,1026915284316102788),(196,1139536065151566004),(197,139103724535895),(203,1157564203730337832),(207,10847144907794660253702),(210,9445872497405791338684),(211,95668787273862),(214,1139537711398051893),(215,37782953708079925550268453),(217,27490945146916),(222,563009329264042005),(223,563012083210911821),(224,30225949706249592599789572),(225,6509740049),(226,27204004155144888637243396),(227,122110879294578822356574254),(228,9076811514592278274198),(230,9445818456959042035872),(231,8892294511161953140777),(237,13221101609),(241,1806001728584532012),(245,6375989316),(248,1040455223880638614),(249,130306959990909),(250,62129789599789),(251,102266259734690),(255,22542538678277),(256,4685977454512118865961),(260,596759340813595965367361347752),(261,563012083211083824),(262,508960089374457885),(263,4787215711312213245700122248380584),(265,8523595835),(266,936860885364105361),(267,103915527094324),(268,140202833797143),(269,1085494519158989007),(270,1013430876867543236),(275,3355828239),(277,3557064724),(279,4685968424769251753998),(280,631425288912419899384035377314),(281,4868328016147311339566398491066512),(282,572019281996030039),(286,5192923331156999191127706762395700),(291,279807698249605407915045617680),(295,1013430876867526816),(296,1121523316177797284),(302,123709756727444),(306,9445588749185904279697),(308,77380587593332631719485585),(311,117660428451893),(313,29139004432392),(314,69823103926603594629120022),(323,102266662445202),(330,1031446924644434117),(332,32038674262801896899411984),(333,77380587629366377950445736),(335,136905372795095),(351,4094124054),(352,53881573187643),(353,1044962115666501694),(354,76473450434696398481571893),(355,4612172462718655569961),(357,77380661434359819607441570),(359,563017029805056045),(360,1144046262788087982),(361,1108009767241474203),(362,9445818456959042117777),(371,68726725288027),(373,981902380337037398),(374,103915996954786),(376,1139514621721690274),(379,20937612838342762561661904518285475858),(380,14942159954874275610630),(388,139646433239073),(390,508960090381574231),(391,633901773564549397146296303669),(393,633902075796035834801705967778),(395,69521536662592224732111008),(401,80273342496835),(402,67),(403,4685936918816468164630),(405,216060880781411),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(412,5387097861545668091926),(413,262151),(414,1459221259950268420),(417,8707894651364148945029),(419,125358017388676),(427,463926292795170823),(428,69825498677327),(431,16107004001),(433,117661570228358),(434,126457663250566),(435,34156065568772145859969028),(437,138555177050236),(445,980486898419940576772554489885),(446,53332153065480),(447,29140346839060),(452,15053020595190753755202),(454,9076811514592278274183),(456,20771337619641134942900394858547036164),(457,932334193106534532),(459,563017031214809165),(460,986377388634980484),(461,218257487446025),(462,119860593524899),(467,68727664648261),(470,53332622835741),(479,66800826302577616448790670),(484,2535581006038571746771252910964780),(485,69827377635407),(488,19949194611138482535448580),(490,69826572378191),(491,138003475005509),(495,1121527164602982526),(496,16980090932),(498,117660429172822),(505,67798659899040244571357978239244173341),(506,108312969494662),(510,307041169708493860410606764060),(523,633902377437149884406499500192),(524,262470492037476332792856092678),(530,1751949738842415122),(534,9445872504553489522904),(536,563012082606710829),(549,8523669591),(550,2576175538829759760667910886580290),(556,136904097587398),(557,8523409190731657134287),(558,1085491219751608480),(560,999917878962077846),(562,136905372786904),(563,1148550411634614491),(573,441403896880578610),(574,262472305979617089645590052891),(577,4685932413567103205380),(578,539028372989374367974938920555676132778010),(582,1121522766153736407),(583,9408956502255955804280),(584,77077913376038260135559344),(591,56630687858729),(595,1416267480067650652312074089086847923337510958),(597,1153060607929049209),(601,9335169517714511872120),(603,67625804152854),(614,140204243165307),(631,9408852910117939150934),(635,1135006621899997308),(641,69826438160422),(644,56631425908743),(645,980486898419940571272714625032),(646,7674638256168252833927),(647,9408979014206107541666),(648,69823015378970),(649,1121528813467656361),(651,72846082666534655126405265),(658,213861857525859),(660,15436906723),(662,9408947493957323702462),(664,986406527840714899),(667,38387305766268417840873500),(668,77078356178959722744570018),(670,5192920853161189679010424911429804),(672,74357129229057795259965472),(673,9076843046387409731671),(674,1085494519158710445),(684,9187523510829667041367),(686,1121518367771648162),(689,633893310382759229058416877628),(690,1121531563320582360),(691,77078208564476386293039201),(692,594278926303732231058777817224),(695,72846303883324159557943441),(697,5838807072),(707,68725651185693),(708,1148557009375387855),(710,9445881510652762874046),(713,262474118076930293647676858374),(718,1085498367919530129),(719,140754603065569),(720,995365344221339735),(721,67627347927078),(725,734155465516556329),(728,8523726907),(730,572025878931587117),(731,13429734148748914294828),(732,110621398517234025747955790),(733,37480722248663321169739820),(739,633898146676441616215547707565),(743,1153060607593390253),(744,1139543211641258146),(745,1135039063399170220),(746,138554371768461),(755,171521090464356158835883649262087309901865),(756,13503521126143398363182),(757,13503584177088541343790),(758,13503584176538181550126),(769,1144046262788341966),(770,42207857213995476752897974104795234439),(771,42374132432687432042625728914939805858),(772,1144046262788145326),(773,1144045712428351662),(777,283753167957860360),(781,32038969419713175794016260),(784,5838807047),(786,98961885233181),(788,7181492294),(789,4685950429613470851101),(792,314468810091802611547631706116),(820,1946337297),(822,1134975282328559657),(823,1108009218291196102),(824,7933032285888549273732),(825,572019281996038231),(833,2271899778577775274351287710793772),(840,8214690355266556165292224770646037),(842,33854018585804027250196524),(849,572024229395554372),(853,1139548160517578940),(856,1000293939306824141793743487026),(857,999917878962077719),(858,9408924972111030304974),(860,140204713058509),(867,1153061708313116862),(868,76473450434700799750308045),(872,7181492262),(880,9408956492909435781240),(881,8892371100950639263949),(890,572019281996005446),(891,1751936540138848260),(892,77078245480477026371338320),(893,1769950938648330244),(894,1787965337157812228),(895,5838708753),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,14462706748440755486726),(900,9335174030110903541857),(901,163847),(902,1108007568553853078),(903,6510116881),(904,486444289657118765),(905,41542878107970445643208614003030007942),(906,5387052824445118062613),(907,1787965339506745350),(908,8523702366),(909,9408979020803647135906),(910,574473998380395573308752715798),(912,262463237744544753136515039236),(913,3350811),(915,3318049),(917,3219749),(918,1319612968828518444),(921,3252519),(923,2039860),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(932,1031445275376517253),(933,3285297),(935,140202832879703),(937,4685950432912005832745),(938,59380540940324),(939,37480611392548597035008028),(940,1819512526996881452),(941,90712930852872),(943,9445746394417134690449),(944,1148555360108077278),(945,14647106646730057334788),(947,3252549),(948,3318085),(950,140203907317905),(951,14462706768234515324934),(952,3252551),(953,9445872497403442266260),(954,2150158270771006118243477641109550),(955,1148550411634589886),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,77078356160951921304895650),(960,1837518131762454546),(961,2271892347914856037619194541916176),(963,138554573168781),(964,9187478466033005797508),(965,140204712960173),(966,26391030702085),(967,172884213875445636268416117091897860112430),(968,3219805),(969,15089828501748629897236),(970,3318109),(975,80273342496875),(976,9408947495606255190178),(977,3285359),(978,631423777792034362898391646343),(979,1026900988382969956),(980,277331515939669825596911108140),(981,1134987379439861884),(983,77380550740384577997488252),(984,9076798001593970188423),(986,1143994578694602878),(989,131951194325124),(990,963850593599782998),(993,1035908187637710950),(994,1008886589873487968),(995,170159794802585814928718377215799880499208),(997,657604719426961424),(999,11074183221),(1000,77380661366789332052598982),(1001,80273342496796),(1007,32038969451239472898433028),(1012,609131789255712075312540549152),(1013,38388006967747942472499229),(1015,138554572144693),(1016,609136020754362200886062203014),(1017,1153060609002791128),(1023,508950742586228783),(1028,9408924968811891458255),(1030,9408924967162288111778),(1031,69825900986415),(1032,9408947495607328972962),(1033,123709890871459),(1034,486444288650321940),(1035,572019281996005417),(1038,6778568709),(1039,140202833838288),(1041,32039854985043497655091209),(1042,47834124582919),(1043,1966243),(1045,314470623664994976676175855620),(1047,1144011620587798544),(1049,1787965339506835479),(1051,1031448572636463213),(1057,77380587593332631518183569),(1062,68725651234869),(1063,486444289657053225),(1064,37480611392544198384386070),(1065,534834831838750953157022883881),(1066,631423777755140872551546732710),(1067,2150190453584585937943940529537028),(1068,68725986730013),(1069,6912925703),(1070,1080932637562642485),(1071,1080932088410931287),(1072,1135039055009685557),(1073,8854982152514658033717),(1075,454900949786730537),(1077,2150098844208105591415719610859524),(1079,56630687809558),(1080,563003286044237904),(1081,1117012568181407864),(1082,56631426277455),(1083,56631426015279),(1084,1013430327178821792),(1085,1769950940997263366),(1087,77380587633869427754893516),(1089,1116972980930379896),(1091,68723033800733),(1093,8523395679932774629508),(1098,508950742452011053),(1106,62128917299292),(1113,5838544903),(1119,22542136090629),(1125,69825901322327),(1127,1085491219751690448),(1129,572025879400980509),(1131,62128782958640),(1138,504463087085592613),(1139,463924093772251215),(1140,69827377741886),(1141,77380661380308377741394082),(1142,140200551743650),(1143,110621398472192531379150926),(1144,3557031941),(1145,9408812373322977894598),(1146,56629546786838),(1147,56631157776406),(1148,628947897750361596845895565510),(1149,572024230469492798),(1150,633898146676410075621369045117),(1151,982956430162043181591093911573),(1152,92368640589844),(1153,21104030001713084503193086544453320749),(1154,633901773896662832674883518516),(1155,1139537163924217958),(1156,9445872500154771898583),(1157,4161183766),(1158,1153061709319864540),(1159,117659824472085),(1160,1139533865389334624),(1161,1148557009912430812),(1162,68177841807427),(1163,141303955292256),(1164,846776247694688403),(1165,138546787033109),(1166,12819202210),(1167,60480052568134),(1168,140204712886460),(1169,136350247354464),(1170,127008962273404),(1171,140754601959511),(1172,262472306053458114634320543810),(1173,11953940561512666038276),(1174,140204712886453),(1175,140202833838296),(1176,1148557009912398040),(1177,74357129229057795259891720),(1178,141295700902008),(1179,53331481591837),(1180,140204511797470),(1181,572017632124526614),(1182,1153060609606779061),(1183,594281345004146879235148103814),(1184,102266461036706),(1185,136905774579798),(1186,9445872508951536042172),(1187,1153060608666992819),(1188,262470492037476332793191841836),(1189,572019281995571222),(1190,896315842521899142),(1191,120960776331412),(1192,140202833264782),(1193,55528894136325),(1194,633901772789628505770020831377),(1195,9445872508950931939516),(1196,139100904914972),(1197,69825498669118),(1198,9335052421375286984858),(1199,1139536064412590180),(1200,140204712927420),(1201,1085491220020134033),(1202,8449626711987857039533),(1203,1121531563320606945),(1204,563017031214735452),(1205,563017030140600349),(1206,16644374581),(1207,4026966036),(1208,1108009218291196054),(1209,69827377725500),(1210,9335083949869669720237),(1211,1157562009472581806),(1212,12818202662),(1213,10133602312),(1214,62128917299232),(1215,1044961022799651021),(1216,1139547611433074904),(1217,8707908163813708087502),(1218,5050891988826462662457761843183748),(1219,2271904730338006202848682145497134),(1220,1049457474527338644),(1221,4161183782),(1222,9445881522749001547998),(1223,8412688190591869313156),(1224,56631627259945),(1225,76171182117838041390874820),(1226,10133774368),(1227,5111783786803857670274693641601156),(1228,68725986926624),(1229,549711271242537766875483488391),(1230,11207589910),(1231,76171514195261264894820485),(1232,563012082606932016),(1233,4026966052),(1234,1013431426019033128),(1235,38388006873148707509223452),(1236,463926291520200745),(1237,119989097627480888594112530),(1238,247607957346947703477348139014),(1239,1153025970023956541),(1240,62128917282848),(1241,9445818464106941382829),(1242,140754200363223),(1243,563017031214342189),(1244,2028404384167901171741917249060868),(1245,10133700616),(1246,62128917102633),(1247,5369282601),(1248,109408991060009),(1250,69825498636358),(1251,3557081110),(1252,118761349423125),(1253,1144040757645729833),(1255,633901471333153050184327233708),(1257,4698177577),(1258,1139547059999326328),(1259,10133700628),(1261,8892262985418631422092),(1262,1040433780048076967),(1264,110621361578704934185582662),(1266,69827377602630),(1267,7584096323),(1268,60480052248614),(1269,4612194984565687418948),(1270,69827377741871),(1271,1117016417478754424),(1272,1108005919353659542),(1273,11275468809),(1274,9335097462319832473764),(1275,53332153065494),(1276,5839142982),(1278,127558852305022),(1279,9445881522749001547966),(1280,12684009492),(1281,563017030140936269),(1282,139103590449315),(1283,74357498236005667501834391),(1284,131948911960085),(1285,53331481591816),(1286,47833453740054),(1287,5839044646),(1288,1044961022799282309),(1289,17114734799),(1290,2751725590),(1291,9999556640),(1292,68723033743380),(1293,68723033915421),(1294,8389042205),(1295,139646433468469),(1296,53329870954518),(1297,572025878662783005),(1298,127008962322565),(1299,6510329873),(1300,2751725588),(1301,999903581619470359),(1303,55528894308390),(1304,9371909852130196578344),(1307,1148553160883421371),(1308,311992929939422362203222278210),(1309,572024230469419055),(1311,1153058409375654104),(1312,1153058410315186401),(1313,3221561382),(1314,139646432878613),(1315,1143983578611621938),(1316,8560320698774472663204),(1317,2068969203677620443952951140073476),(1318,69827377619015),(1319,68010194893611054185111712),(1320,9445746394417134674080),(1321,1044961022799282285),(1322,123151745196053),(1323,118761685811348),(1325,9445818464106941358256),(1326,60480052420678),(1327,495452589698629654),(1328,62127104729096),(1329,8892267488468502978696),(1331,1121523316177813670),(1332,572025877991931983),(1333,126458401448087),(1334,123709488136340),(1335,9076811514592278274246),(1336,1108004270018969750),(1337,262472305979671133941301526556),(1338,1153054008510218385),(1339,55530907574277),(1341,60480052568102),(1342,314470321470415540720478142508),(1343,77380144799411771899838671),(1344,1013423728363749521),(1345,60480052314153),(1346,4685981960860659458085),(1348,69827377872990),(1349,77380144799411771631329440),(1350,68010194893611054184792209),(1351,77380144799408473029337248),(1352,563017031214735420),(1353,20605184105320900974636625557790441476),(1354,1144032512986611838),(1355,62126970511368),(1356,62126970707985),(1358,139100771729555),(1359,1765480327390117934),(1360,1153060608667295932),(1361,9445872513900143747260),(1362,11342733364),(1363,9335137994716412084412),(1364,572025879736934494),(1365,9408807865323961450646),(1366,990910120890474517),(1367,77380587521266241387331744),(1370,69827377856604),(1371,8892371100950437871782),(1372,1842008535035191302),(1373,77077913376038260135559330),(1374,572019282331623472),(1375,62129655119889),(1376,8855419053362740609158),(1377,38484316323845),(1378,999917878961684551),(1379,1459221260218761286),(1380,1139534415280095380),(1381,139100905914530),(1382,77379738971042150021128352),(1383,2474706541639984282934696663859250),(1384,69827377872958),(1385,77380661402831873436385442),(1386,9445881518899099295766),(1387,495452589698629695),(1388,9408956494009484279928),(1389,9224493560170953719986),(1390,69827377405997),(1391,68725852823612),(1392,4612194980714644938793),(1393,131400163344446),(1394,6936791013411459964949),(1395,563009333827960868),(1396,62128917086216),(1397,2150190453584585897409895756611588),(1398,1153045214363582624),(1399,102266460979345),(1400,218257487486980),(1401,1004372543476129879),(1402,572019281996062761),(1403,9408852906269715611783),(1404,1085494518219399313),(1405,508963389318750249),(1406,16912310332),(1407,572025879736918076),(1408,633901773380059439514267467926),(1409,1117010915222388856),(1410,32038784983802034472189980),(1411,37782916774036839080493084),(1412,17594132267013),(1413,999917878961037335),(1414,60480052568105),(1415,1026939476390346884),(1416,1153060609002799277),(1417,572019282331623504),(1418,7584178224),(1419,1148557009912176828),(1420,1139543212715417788),(1421,139102583545977),(1422,138553499295951),(1423,9445872508951535780027),(1424,17114833111),(1425,572010485097168925),(1426,572025874367619093),(1427,507923),(1428,756672915240050728),(1429,56629546967087),(1431,138546787090485),(1432,117653515968533),(1433,6308978775),(1434,19949194611137382822494212),(1436,9445746397715736666272),(1437,2150190460839210879395576554864644),(1438,13221855373),(1439,55528894357545),(1440,138555176222760),(1441,56631426072617),(1442,56631627399209),(1443,9408970012505484394658),(1444,140754603065439),(1445,77380587588826834210062545),(1446,77380661434360918045065336),(1447,1117015317564457080),(1448,1823994134915096582),(1449,77380144848943670346965168),(1450,69827176046639),(1451,8523227183),(1452,4649056922774018572332),(1453,2617507847),(1454,47832111587335),(1455,38387195225429858958237718),(1456,1148550408748531872),(1457,1148557009710989502),(1458,74356870952059543270793248),(1459,92368640671764),(1460,7584178256),(1461,138546787393569),(1462,120960776290325),(1463,68726054076475),(1464,609136625549358436973670629510),(1465,8389484636),(1466,572013784035156009),(1467,1026940575633998021),(1468,8412697201091672653972),(1469,68725651243067),(1470,68725651234845),(1471,9408965508355497582782),(1472,1035947775090065607),(1473,62129789829217),(1474,633902378211985201893505482950),(1475,1153061708849963198),(1476,122408425186410819356295234),(1477,141295700902000),(1478,119688342092277903713206338),(1479,9408924972660920287408),(1480,1134975282328281110),(1481,1260136399559208892119734373530681077569470468),(1482,33853833920188962826453008),(1483,486444287844851717),(1484,314470623812366244741155962896),(1485,136903963369620),(1486,14942159954874275618822),(1487,311992929939435873002104389698),(1488,980486898419940586668159139869),(1489,1148557009375502556),(1490,572025878663061551),(1491,140203907670238),(1492,68726255362056),(1493,1121531563320598753),(1494,56629546868777),(1495,3288719382),(1496,68726255394893),(1497,1080987069898653895),(1498,38085775481295445602713629),(1499,1135029716073300092),(1500,21104030011618116196143109909187510316),(1501,59380540940356),(1502,68725986951197),(1503,1153061709319864501),(1504,55531578957860),(1505,20605184100368234123130393486312914948),(1506,68727060832285),(1507,9076798001593969721415),(1508,9076798001593969074199),(1509,454917444944371744),(1510,76473450277056119081025696),(1511,1148550411634647254),(1512,1010196854899879905402200621122),(1513,99515802632220),(1514,968373435821629468),(1515,9408884439714182652111),(1516,5030602150071418041265426270969897),(1518,74357498236005667501834374),(1519,1416249785052263776943936160365091802350731305),(1520,633902378470248625024578281678),(1521,8191327264457340993574),(1522,1144052860663341242),(1523,4685981960860659916841),(1524,172884213875445634454658452788479907061801),(1525,91880170278820815613206537),(1527,7674638264415596716172),(1528,8892267488468502978700),(1529,584376917884796147473245946020),(1532,756673463385301032),(1533,68726255534157),(1534,130307430326404),(1535,8301971678658546483336),(1536,463924644199129120),(1539,56629009989679),(1541,2150190453584585924434242635448324),(1542,98414478770258),(1543,7674638256168252850309),(1546,68725651431484),(1547,1148554809681158351),(1548,131407076188294),(1549,131407277514886),(1550,557138307421240675575851663511),(1551,68725987065885),(1554,1076479072627450006),(1555,9445872513900143747292),(1556,1148550411634221218),(1559,69219305189674169667272909),(1561,74357424381469331744276614),(1563,68723436593188),(1564,62129319985231),(1565,562979093835259945),(1568,572025879736918108),(1569,1085497268072390820),(1570,1121526065091354820),(1571,815243901531111464),(1573,1121527164602982497),(1575,262471701406067351385574752260),(1579,7583858705),(1581,633901773121827541580049399988),(1583,9224480049372071608498),(1584,55528894308372),(1586,120960776290437),(1587,53332488618013),(1588,1153060607324987597),(1589,8187830325),(1591,9445881516150320775343),(1592,8302034753247350751377),(1593,5387052824449413554269),(1594,9445881521099398504670),(1596,5839020054),(1597,9445881514501254799550),(1598,9445881516150522241214),(1599,140204713017569),(1600,5839020053),(1601,1153061699789250623),(1602,8892344075504718577824),(1603,88255274414892394825711620),(1605,1153061708313141438),(1606,37783470270965980770877486),(1610,2292179711394285029385142635282476),(1611,9076770979996205965462),(1612,9445818456959042052256),(1613,118761350340756),(1616,1153058409308528856),(1620,9076798002144061571207),(1622,999917878962151559),(1624,72846340682231216505757705),(1625,9076838537839242788999),(1627,9335137996365948010660),(1629,119859250946183),(1632,8412679167448890220630),(1633,1139543212782297220),(1635,5838979125),(1636,5838733320),(1639,7181320242),(1640,1130525566757953671),(1642,77380661308244735987212496),(1644,10939539489),(1647,1153061706366836926),(1649,51682885287958),(1650,1144046262788145329),(1651,1121528813870391512),(1653,454892702778163205),(1654,9408924972660920205478),(1655,314468809833471633322033012780),(1660,563017031214538822),(1661,508963389252026455),(1662,51682885484566),(1663,6308945982),(1665,252559716987521837668862312452),(1666,563000534513369133),(1667,131957436235919),(1668,47834259144711),(1671,563012082607030308),(1672,122601385639958),(1673,463926289976598566),(1674,62129655373895),(1678,9261373532570748764310),(1679,631423777755100336306609701014),(1680,572025879535558743),(1681,490917101146767368),(1682,140202833797270),(1683,9076798001593970114583),(1684,71939646596776409890603142),(1685,15944260919304),(1686,609138741206458775317888958598),(1687,75264155684703894810968198),(1688,131399223705680),(1689,6308945958),(1690,1148554810352263394),(1691,131957302001805),(1692,14647174208971610841094),(1693,53328260284424),(1694,138003474841748),(1695,103907406004244),(1696,16912310364),(1697,1044962115666583639),(1698,9445746396616225054880),(1699,98229908794118235862171714),(1701,9335137996365679403184),(1702,139103322169492),(1703,2576128482901506729126833940480006),(1705,1148557008704381090),(1706,1153060606586691772),(1707,14026326024),(1708,56631627538473),(1710,5839044627),(1711,6912925715),(1712,1842020080779714564),(1713,4094124070),(1714,6912614447),(1716,60480052543575),(1717,60480052568151),(1718,5838635016),(1719,311992929976338370547801489474),(1720,56630687973398),(1721,140204712845475),(1722,5838782483),(1725,436899746758762513),(1726,68725986533393),(1727,563009333559263261),(1728,1013431976379072662),(1729,68726725271643),(1731,53332421533776),(1732,62127776063527),(1733,139103322169540),(1735,1801492083522560018),(1736,47833453936662),(1738,1040455223477985427),(1740,69826371084375),(1741,69826370846742),(1742,2576128491667288936085707345477676),(1743,124809335308436),(1744,53332622811168),(1746,56631425810439),(1747,72240992499850645983035528),(1749,2028404386586195586886435954900998),(1750,62129789739056),(1752,1008926177124515936),(1754,60480052051990),(1755,69825901010991),(1756,454892702778335252),(1757,549710667369995814319500083332),(1759,572024230469533775),(1760,69825297096763),(1762,119687567288493311217205314),(1763,572025879736934462),(1764,1824010627858006032),(1765,454892702644117512),(1766,12818505781),(1767,9076870067985174806567),(1768,572025878663061566),(1769,5839044670),(1770,1148550411634647238),(1772,117661570228361),(1773,1148550411634647206),(1774,69827377856572),(1775,5838807060),(1776,139103322169477),(1777,56629010014249),(1780,56628070391816),(1781,6912606249),(1782,68726724976693),(1783,1121522765952377038),(1784,20771378196846996932004104412875571244),(1785,309519165997544756919495245870),(1786,2662693),(1787,56628405936150),(1788,51133398310982),(1789,14610330271413866733609),(1790,56631157776425),(1791,2150190453584585937947240675246101),(1792,6241755206),(1794,68723436593172),(1795,56630687957060),(1796,9445881521099197178046),(1799,129757943210147),(1802,6912548900),(1803,1148554810687815905),(1804,3221561380),(1809,1148536116573659259),(1810,51682885623830),(1811,572019281996062807),(1812,68726725247027),(1815,55531914207237),(1816,17614319710183555543598510614759227398),(1818,279807395833728110513388732462),(1819,238715522013962260),(1821,9445881521099398504638),(1822,1148557009375502524),(1823,1085497268072390852),(1829,2150173131189928839054456693186604),(1830,9298172442926566744188),(1831,1035947774888738918),(1832,10804756496),(1833,141304357847136),(1834,9408924972108949561510),(1835,47834259169287),(1836,10805313564),(1839,981897982156013608),(1840,1153061708514320559),(1843,1153061707239112815),(1846,77380587552798587014054061),(1848,74357719601440902302277839),(1850,572024230469156911),(1851,51132458631176),(1853,2150170653798176453410861072367660),(1855,572019282331172911),(1859,7181320245),(1860,628947897750361596845895303334),(1864,9150598490336890331256),(1865,5838733332),(1866,1117016417612955768),(1867,7382818823),(1868,77078356133923176916418720),(1870,9335178533710396661980),(1871,9335137994716478775460),(1874,572024230469533743),(1876,5192928280801130306443336580513926),(1877,463924093772226582),(1879,5050929127934815293999836757803145),(1880,131407545245776),(1881,2292164849161604518157858751168516),(1882,74962182511230070920511590),(1887,1044962114592628775),(1888,97314363244624),(1889,5172633493308612027649046307143830),(1890,17614319690375608294463698737041571844),(1891,572019281995948054),(1893,38085074311364760412979222),(1894,311992929644143834490854539286),(1896,262473513614020486333089488900),(1898,37480611392548597034950684),(1899,37480611401557445557133340),(1900,53331011706888),(1901,218257487560724),(1902,1044961022799544357),(1906,1148557008569884834),(1909,9445881522749001294014),(1910,9445579739237803376800),(1919,999903581216817175),(1921,8892407130847169839230),(1923,810742502202318983),(1927,47831507533831),(1931,2147647505),(1933,508967235126427693),(1934,311994441502579288907440308268),(1935,238718270792957957),(1937,77379554490089513927573649),(1939,1139547611097522392),(1940,14905541226988338266156),(1941,1153060608063275196),(1945,1139532215585407016),(1946,131948912320545),(1948,1148557008704340130),(1949,136347495702561),(1951,136349106503713),(1952,51683154124822),(1953,9445818437715709255840),(1954,92365486620705),(1955,8191286718314249896081),(1957,62568921720526574835605640),(1958,1139536614974398628),(1959,62129789829197),(1960,139103053660188),(1962,14905446626656480772125),(1963,125358352932996),(1968,125908712800453),(1970,1747451636101980164),(1972,163423802734133856290178482180),(1974,69825095983126),(1975,126450683093025),(1978,69822545518633),(1982,1139543212379906212),(1983,76473450461723493535613024),(1984,9335079445721628950732),(1987,38085074311364760614322205),(1988,47832312840221),(1993,9076870067984973611171),(1994,29139809861661),(1995,53329871052829),(1996,53332152655892),(2002,53329065648150),(2003,53332152754205),(2006,136349106503689),(2011,619044376919515665840421159092),(2014,454892702778335261),(2016,33853833920188962692194320),(2017,1143983581094649897),(2019,6510133265),(2028,9999933481),(2039,6912925737),(2045,98966181159044),(2048,5192925804921273132636621099106478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16321b5c36b1155 0x35c42944d189a2 0x16360b78ae7102a 0x2b82429ca3b1291) (w 0xd6c3e8458d8b1a 0x169c2c647d18bf6 0x270e1be8ec48b1b 0x27361ad84e908d1)) (q (w 0xffc3f4c9950fd1 0x2746000803a932b 0x38224ecc07b021d 0x277e69a85ef0c9e) (w 0xab248cc2831231 0x12ec7a041ab8356 0x213e2d3884e93c7 0x33415988e30076))) (q (q (w 0x1bc42388ca11176 0x3ac42a349fb8352 0x22ec293857907be 0xffc00388e3109e) (w 0x27ec45682890316 0x27ee5e28806909f 0xcd446e884f0e6d 0x28b415b884a945b)) (q (w 0x17cc62589ce945b 0x1f1a4e7c57d03ca 0x1ec0b782770366 0x12e42a141b381f2) (w 0x7dc34782d30926 0x15f4377865f139e 0xcfc2e08f030412 0x22ec29383df0a8e)))) (q (q (q (w 0x22b4219884b0366 0x290451f82b711c6 0xacc377803b0316 0x197c516860d0afa) (w 0x62e00388d51062 0x22ec104cc610075 0xadc65082b31096 0xeb4403454388da)) (q (w 0x150c37888ad07fe 0x35c25c846511ba 0x22742368b9b0aba 0x8220c5c8310316) (w 0x1bc442588ad0002 0x2de2000c8bb056e 0x1162104c4a908b6 0x21d6c35b09d2))) (q (q (w 0x169c4f540018892 0xadc06688e30d1f 0xcd445d8001113a 0x646e818b092a) (w 0x2f7400882b3050d 0x2b6c15b87c78cbe 0x7940f482d117ca 0xf7c2a386a10ba6)) (q (w 0x1c00085270af2 0x60c583b7086a 0x150c01d884f1139 0x212c46e83350566) (w 0x10dc0008a3f0b02 0x62c21b84650316 0xad4522803a8003 0x62c21b8464856b))))) (q (q (q (q (w 0x22ec34789348a87 0x62c24a83350cd6 0x1f1a4e7c54311ba 0xb445f28adb056a) (w 0x1a842e981e503d2 0x149c2bc83df0a8e 0xedc21a8007139e 0x62a180010316)) (q (w 0x82445683ff0055 0xacc01d884f113a 0x28fc65085811096 0x10f42a188dd0002) (w 0xcd40c58437086a 0xec13b8fbc8003 0xadc42588070566 0x1c00082511176))) (q (q (w 0x109c236843e8003 0x3141cd89c28317 0x37141c487230232 0x18ec2298147097e) (w 0x25a434f828d066e 0x2b9c3478ded05ce 0xc941ff85a702ea 0x313a062c27701f2)) (q (w 0x4662d381751c4a 0x37c20bac5ad0d3d 0x17842ef8209936e 0x13ec24b849d1a42) (w 0x130433c832507fe 0x1bec3b742b58b4e 0x7dc042856c85a3 0x1bc4520408593ba)))) (q (q (q (w 0xaac30d82ae85cf 0x17ec63d4337864a 0x12c45a5851e87bf 0xc941708092886b) (w 0xe3c4c24093851e 0x7a4143843d8f4a 0x150e0778c968a3f 0x9422e9c1e5132d)) (q (w 0x11dc1fe468f9492 0x5456043fd89fe 0x1c8e660888c8d43 0x3092350c0190d41) (w 0x1a3a3b7c35b140e 0x2632347c5790a4e 0x20e23e3c5fb09ce 0x12ec438484f88da))) (q (q (w 0xcdc2d78e2890e3 0x121c35049858556 0x1a143668b170d52 0xab417d8efe9387) (w 0x36e24e7c2771316 0x20e44478277121e 0x1cdc14481ad056e 0x6ec78381a693d7)) (q (w 0x281e1f185ff14ce 0x311412882eb0b96 0x312c21b84ad096a 0xa240d68471111a) (w 0x281a516c9eb0e6e 0x2dc2503c7370512 0x28962938009144a 0x270c2e482cd0f49)))))) (q (q (q (q (q (w 0x7dc30489130596 0x15e42938e6d0cbe 0x10a43438c5e8597 0x260c2e482ea8853) (w 0xb2c0f782870852 0x6140dd8d2f0022 0x197c7368a07144a 0x1cdc14481ad1032)) (q (w 0x312c37285790a4e 0x27ac238888d0e12 0x28b439b8289035a 0x63416989ce8377) (w 0xfa42ff8a6703ee 0x206432f83e707c6 0x6b4238888d1896 0x15e44fa87370512))) (q (q (w 0x6ec12884330a4e 0xbbc35442cb93d6 0x2dc400882870dca 0x149c39b82890cbe) (w 0x270c30443e78af2 0x212166c1ef059a 0xf9c16689dd1d5e 0x1a1c21480d112ba)) (q (w 0x27d421982cb05d6 0x28b40dd868f04a2 0x11c44468c4b0e12 0x20644f585270af2) (w 0x1cdc14481ad0cbe 0xeb47a8408588da 0x1fb46dc80d70882 0x51c3fa82b7084e)))) (q (q (q (w 0x1cdc14481ad04ee 0x12d435041bb810a 0x34fc3564251895a 0x62c63280d717fa) (w 0x9dc1d682511736 0x1b9439b852b1e4e 0x3ce2165c427010a 0x28a441c42cd84a2)) (q (w 0x6b415b82cb121e 0x6ee0dd87370512 0x62441d8fbd0fed 0x1cdc1448277056e) (w 0x6ee0dd852b010a 0x1b946508189113d 0xb2e04287370512 0xffc3fc81470fd1))) (q (q (w 0x223c45a883d084e 0x197c15b86e51942 0x3c9c39b8289035a 0x2160dd82cb010a) (w 0x29420ddcb8d0425 0x286c3fa42cb82a6 0x286c3fb43ad9136 0x124c064832c87cf)) (q (w 0x36e21f4c43f18ca 0x24c156442981c6 0x287439b409384ee 0x12bc7b08b768867) (w 0x25c42ae8c1d0952 0x339c413865f0cde 0x124e26c842708b6 0x9dc0428a1b06d5))))) (q (q (q (q (w 0x10cc44d45ff8e6e 0x1fa44244609810a 0x51c32f83ff056e 0x214219842708da) (w 0x1a3c23288da8d1f 0x17fc304846d0866 0x2144024433810a 0x11b423288008bff)) (q (w 0x35c40a87ec8c13 0x109c2368737161e 0x1fb2347c5ff0b4e 0x1a3c6328495058e) (w 0x109c23687370b4e 0xadc30487f90bfe 0x1dbc2e98976858f 0x15e46258ca1133e))) (q (q (w 0x1cdc144865f0a4e 0x11b415b8465010a 0x1dc72842c7858e 0xb1a232c1430226) (w 0x11bc24942c78866 0x63467644938fee 0x10cc16384928ba7 0xb1c21987f4858f)) (q (w 0x10ce43d8706858f 0xc94088810d00d2 0x153c2b980f904ee 0xb9a249c737058e) (w 0x18262bc85ff8cbe 0x299c74483e30879 0x265c0f4828703ca 0x1cdc14480850012)))) (q (q (q (w 0x11242bc8d2d0022 0x267432f8527058e 0x10f6304883a83cb 0xc9439e88ff1bbd) (w 0x9dc07c82ad031e 0x182630488a28d1f 0x2a6430f83a90679 0x1c1e0a6824b0806)) (q (w 0xdf42f681bf0ef5 0x2dbc20f870707fe 0x1c943db81590eca 0x21ec37e87030dee) (w 0xc946638b5d05fa 0x38c06d807b04ee 0x3d920dfc1dd1bbe 0x6fc34745ed8e76))) (q (q (w 0x6fe13b8a1b1876 0x165c4588b830c11 0xb1c2a781bf0b2a 0x1fb20dfc4930e6e) (w 0x124c0a381bf056e 0x6fc15b883c8c13 0x1c1c15b843c8e0f 0x3120dfc1bf0c12)) (q (w 0x17fc41d855909ea 0xb1c39b82b71082 0x46221ec1bf0926 0x31425c8119893a) (w 0xad443880011272 0x1cdc07c832507fe 0x193c0df82c70926 0x20ea062c841087a))))))) (q (q (q (q (q (q (w 0x31632f80c505ce 0x31215ac2e30d35 0x133434d40c5856e 0x1cdc32f87ed05c6) (w 0x3142c081bf0b4e 0x19e415a87ec85cf 0x169c39b82e70002 0xad60628581037e)) (q (w 0x21c4260811909f5 0x3b04190411987fe 0xffc0a1869b05ae 0x344449c42e78b4e) (w 0xb1c07c86770c76 0x436c830b05ce 0xad441d84930232 0xb1c07c81bf1082))) (q (q (w 0x3142c083250e6e 0x4662528b72818b 0xb6c06d80ab0e41 0x28bc61d84291b72) (w 0x6fc062816f15c2 0x31639b8277064a 0x10a40b780db0125 0x4428f41bf9b72)) (q (w 0x305c5128b71132e 0x9dc0d481e4856b 0xb1c30680f90e6e 0x214062836b1896) (w 0x79604280c51682 0xffc19289e31d89 0x36e421480db06fa 0x22e415b884900f6)))) (q (q (q (w 0x3141b588d103ca 0x3e4042873704ee 0x246c6ef40c5858e 0x21439b82b71092) (w 0x10a441541e5858e 0x350c2be8579116a 0x3e413b83250a9e 0x1cdc16384c1018a)) (q (w 0x15f42c0884485cf 0xb9c6a18429818a 0x2eac45142e7858e 0x10f6062865f1192) (w 0x124e13b8c3b0d1d 0x1cf2266c65f12cd 0xc9461d896f11fe 0x13341f3451f84ee))) (q (q (w 0x4173873704ee 0x17fc45344cd83ca 0x417380c5099a 0x6fe0df88b4899b) (w 0x13342be85790852 0x3e439b8277087a 0xb9c0f280c5058e 0x23240df40018002)) (q (w 0x9dc2be85790852 0x79406280f90e6e 0x23240d941bf858e 0xb1c39b82b7108a) (w 0x312a0d9c0c503ca 0x6cc45a8527056a 0x112404282890cbe 0xadc39b81bf018a))))) (q (q (q (q (w 0x159a042c2c70002 0x6fc00080850616 0x1b546e689de810b 0x6ce16380010e6e) (w 0x2140d98e17114d 0x4062865f037e 0x21626c888e8003 0x31621780ff08c5)) (q (w 0x12e426c80bf1071 0x12b438984408367 0x27cc76c41bf8d0e 0x284c6f741e58f9a) (w 0x189215ac00109d6 0x20ec3f681470566 0x286c42442c79072 0x11c42c1818905cf))) (q (q (w 0x1bbc14482771482 0x1fb439b82c70cba 0x108c37e42b5856a 0x25ac01d42c78c8a) (w 0xad442586790566 0x30ca15ac7ed1076 0x3ccc0658c65131e 0x109c330800116f2)) (q (w 0x10a6066883908da 0x38421489d7192d 0xacc09987f3028e 0x1984213846d0fda) (w 0x20ec37780cd1072 0x3cca099c52b1092 0x25431b862f07ba 0x20f42c1829b0b7a)))) (q (q (q (w 0x1bbc40588490266 0xa6c0c44133856a 0xacc37784710962 0x117464c8e5e8313) (w 0x11c414dc15315da 0x10fa099c1330dde 0xb9c3f642b59ec2 0x10a628c84b105cf)) (q (w 0x10a426f81b31095 0xacc01d827708e2 0x4cc4228001107e 0x11620d9c1530de2) (w 0x10a62378001159a 0x441f8235109d 0x4cc42281b31076 0x175c1288148846b))) (q (q (w 0x33477286c31dd6 0x197436c880b0d0a 0x11b441c82351096 0x21140d9883b07fe) (w 0x16b456341498266 0x2f143f642358b4e 0x4cc42281491092 0x21120a4c1b31076)) (q (w 0x4cc0d9883b1362 0x3e47558b3a885f 0x35c06d8b9b1072 0x20d41478291004a) (w 0x9dc000883f1082 0xb8416d8c94851f 0x441f88350d2e 0xa3c1ff849d092e)))))) (q (q (q (q (q (w 0x10bc24e8497092a 0x4cc42281b31076 0x20ec7a282b30076 0x42c5428f8366) (w 0x52433086750266 0x10be14788490dca 0x62e1288f610315 0x157424a8c670fd9)) (q (w 0x202c216818b09d2 0x198442283ff0cea 0xa3c42486e5085e 0x4cc0d9883b0292) (w 0xec0d9809e8267 0x27e09988390566 0x139c47983e31319 0x16cc3bd41338cca))) (q (q (w 0x39468486fd1b56 0x1a7c31d867b01ba 0xb8c682869d12de 0x18ec47340dd84ee) (w 0x128417180dd0d3a 0x29d46be87cc81bb 0x202c25c8c6f05da 0x37401d86dd0616)) (q (w 0x210404f88471652 0x211c5948c1f106a 0x2d2460f40dd813e 0x1b7406e883f0bde) (w 0x27c42388391652 0x3745e2884481bb 0x27c42388391652 0x1f34179876c81bb)))) (q (q (q (w 0x12e44228401101a 0x307c4d885010076 0x51c40584a110b2 0x394590884881cb) (w 0x1ffa06ec84b01ba 0x3743f640e5975e 0x1c4071810e81bb 0x135c235851c8293)) (q (w 0x212c06e883b0dbe 0x20f429089928367 0x20fc2c785a71ad2 0x269421b83df0c32) (w 0x183428e851b095e 0xa3e4238b290d26 0x37441d84df1095 0x90c4d783c88567))) (q (q (w 0x2df41ef828f107e 0x12544d285d70062 0x20d4159851b0d8e 0x2ca43f6884b0dbe) (w 0x37441d81b31072 0x212c185809f108e 0xa3e493883e8367 0x1b7c40582ed0bfa)) (q (w 0xae442580dd1076 0x175c30e82430642 0xfb442586df0d8e 0x11ac41c81b30a0e) (w 0xc2c06e883b013e 0x269449742b39096 0x20ec36f830b19be 0x212c15981b301ba))))) (q (q (q (q (w 0x6ce06e883b02a6 0x20fc28d834f1aad 0xc2c5098777134a 0x212c36f815309be) (w 0x11ac41c81b3108a 0xace06e89f31076 0x31f470489a51a79 0x20c01780330616)) (q (w 0x175405b80b3009e 0x17bc55d859d0aee 0x55420a802d0dbe 0x6cc42282b304e2) (w 0x11ac41c880b1096 0x27c42380dd1076 0x1b7c2358839051e 0xa6c42580dd1076))) (q (q (w 0x212c06e883b0dbe 0x2522027c1b3108a 0x28c45d28a031b82 0x1abc42088351072) (w 0x19e434c869d040e 0x371c41f40dd809e 0x1e3a0d9c845009e 0x16c41cb84c705fe)) (q (w 0x19e46cc8a8915a2 0x44c06f8af0851f 0xa6e0a380770386 0x3b6c06f81391785) (w 0x14045c684a10273 0x210441a8147041a 0x13c25e84c307fe 0x2d460780828567)))) (q (q (q (w 0x1cc1ae83d9029e 0x104c5c042ed84e2 0x53c09f80b509c6 0xbb41b2805500ba) (w 0xd2403981e504e2 0x1fb415986f48793 0x10be60f8b28885b 0x10f635788391462)) (q (w 0x2e8460f83ef0271 0x24dc59184ff09fa 0xe6c6ab4139828e 0x2e340a78b27016a) (w 0xbec1b280550272 0x10f449b83c905da 0x210441a87ed028e 0x13c0f2827100e6))) (q (q (w 0x2d604f88470692 0x2d442283490859 0x260a05ac04f107e 0x1a0c2bb852708ea) (w 0x16944208835107a 0x8b45dc4139908a 0xbb625e895b1512 0x13c420883519dd)) (q (w 0x8a457882ae8793 0x1dec1e48ad1130e 0x20d4420854f05da 0x25cc1038139103a) (w 0x13c1ac89e5156a 0x3741ad80b50692 0x2d41ac854f05da 0x13c55a8973040e)))))))) (q (q (q (q (q (q (q (w 0x8d46a384fa81bb 0x279455a80dd07fe 0x13c1a48841106a 0x4e67a289b081bb) (w 0xc1c5e682f50571 0x21142e881ef0573 0x20e41ad8f330272 0x53c06e88491652)) (q (w 0xd2405a81e51016 0xae205ac09f108e 0x21142e881ef029e 0x27c24a81e51016) (w 0xacc27f40dd9092 0xffc3f68139828e 0x2fe405a834901ba 0x357409540b5816a))) (q (q (w 0x376038806906da 0x2b4a095c40f0d91 0x357c41141e589d6 0xe5427080b883df) (w 0xace2748e5e8173 0xe6a141c2830075 0x2bfc4d642b99abe 0x19e44db82db04f2)) (q (w 0xbd601688d085db 0x2af21e4c6e91621 0xfe41bc442d840a 0xb8c3fa443d874e) (w 0xa1e144828688b3 0xea179c2f30075 0xa2407642a18542 0x3a6074803a81db)))) (q (q (q (w 0xea14ec29d0075 0xac401d40eb81d6 0xa06140803a8563 0xea0bec17d0075) (w 0x60c01d41818302 0x61614481848307 0xea068c28901a1 0x2b9401d42f185e2)) (q (w 0x1336496803a88df 0xea27dc7730075 0x2f4c01d4507988e 0x15665ea803a8a33) (w 0xea2b3c93d0075 0xa240d64579929a 0x15f61448fb6835b 0x83a2c0cbf30075))) (q (q (w 0xa2462d420f8512 0x9d613a803a8b3b 0x3fea033c0670075 0xd0c01d45fd8512) (w 0x17fe49f803a8687 0x32a304c9650075 0x25d401d40cb8512 0x996132803a8513)) (q (w 0xea312c9190075 0x2efc01d44f789ee 0x15162a2803a8c77 0x24a201dc7230075) (w 0x19e435d88e907a6 0xf2c52683768cbf 0x1a6e578810e8d1f 0x1b26306866b00f1))))) (q (q (q (q (w 0x9ca36ac169052d 0xc3c1d6427380ee 0xac413b88970de6 0xeb2187c1531072) (w 0x6a444b8277058a 0x2c9408842c5861e 0x1c1e0fc83368deb 0x1c2677582511225)) (q (w 0x9dc1568f750fbd 0x2a8c4e186c48e27 0x250c3428ee51dd6 0x1c8e3728819113a) (w 0x20e439b82771e3d 0xb64389473b856e 0x22440ca88651126 0x223c3918e370002))) (q (q (w 0x20e439b82771b72 0x353a389c73b056e 0x1724384472385fa 0x344069865b0a52) (w 0xbbc02b823f026e 0xbac58b831d1596 0x3bc77589ff170e 0x9dc40c82ad0616)) (q (w 0xadc41c81950e6e 0x250c37280011122 0x1c4a068c89d0d0a 0x1fd4598829705ae) (w 0x3444c582fd1a9e 0x3d4432889301e2 0x65439b8277055a 0x444882b71072)))) (q (q (q (w 0x34639b8277075a 0xa42069c0e31e3d 0x1fd2372c2d71662 0x2d543ba47098fd6) (w 0x36fc30c8d83057a 0xe5c5448ad11bba 0x351435042bd8cf2 0x196a389c6eb155e)) (q (w 0xad239dc68d0502 0x85a3b7c46b084e 0x19943864215842a 0x1c8403587028e1b) (w 0x16bc396817880d7 0xec443941798b4e 0x1bcc3af43b1890e 0x1cb64d888d8890f))) (q (q (w 0x17f23afc153049d 0x1c7422b477398ca 0x140c6da471d99c6 0x1adc38e4775832a) (w 0xa3a3d2c0f90586 0x2eb415447e99a42 0x20366778ad08fff 0x199434584e10d81)) (q (w 0x1df43cd84c88d83 0x1e6e32286bd08fe 0x2c646f08cc31b15 0x207630a8a42902b) (w 0x208e1a4855717c5 0x1ffa20bc4d7082d 0x399c54147ff832a 0x348a427c7ff05f6)))))) (q (q (q (q (q (w 0xeac2db487182d2 0x239e06888988b6f 0x23ce114822d1315 0x1a7c33e85a71da1) (w 0x187247fc69d1a0a 0x16da487c24511e6 0x75c61b8ded02de 0xb6416f87de83af)) (q (w 0x9dc148810d08ca 0x50c4788b310286 0xc82232c8651126 0xac4185846507ca) (w 0x66c44b826d0dba 0x22442fb85d714f6 0xeb2232c8970bde 0x9dc44b83e51c7a))) (q (q (w 0x119444782b1075b 0xbaa232c8970bee 0x296c2dbccdf09ca 0x16da3efc6c70c6a) (w 0x298c1f245b78826 0x9b40a1832103a2 0x44457887b883a3 0x30041b4836f13c2)) (q (w 0x148c5dd87550052 0x18cc2d286af10ca 0x225c51387d50b6e 0xda636384b909fe) (w 0x7441b48585111d 0x1f7c2bf88910b6e 0x1b1c25c8a270faa 0x1194187888d0616)))) (q (q (q (w 0x225c36e81a904da 0x1dec0128af083a3 0x385450a8a2907de 0x15dc44d8891092e) (w 0x2194449803b099a 0x46c24a84f11072 0x12e427f8da109fa 0xc2c05e86dd0d8e)) (q (w 0x322a01dc6dd0c6a 0xc2c01d888d0dba 0x16dc51387d48077 0x103c27743698972) (w 0xc2c3638369111a 0x73c44843698dba 0x73e41c88191852 0xee0e783690075))) (q (q (w 0x1f5445f80751371 0xc843b681430fea 0x2c3444783ad042e 0x36d407a80f10616) (w 0x17bc2fb8891032a 0x20e40e7803b0bae 0x1b74432881903a2 0x21643fa403b912e)) (q (w 0xee01d88e680eb 0x21aa0e7c62b0fe9 0x5a40b6864115f6 0x35ea0b4c2970522) (w 0x234c47041d1880a 0x155c4c343699006 0x271438c893b149a 0xbfc24e84971a66))))) (q (q (q (q (w 0x13041928dd1156a 0x2d7c241436f81f2 0x130407c8d33138a 0x1dd21f2c0e3075b) (w 0x192429643ef81f2 0xee01d889c880b 0x3ad2232c4a11005 0x1b0a241c18d032a)) (q (w 0x2641df44ef91da 0x53c10b821504b2 0x26ac06c879284b3 0xd5452e8450877f) (w 0x200a1aac4bf0bb6 0x2b7c725445181c2 0x15dc38e82c3098e 0x112c226883f108a))) (q (q (w 0x19e434e83ab01f2 0x20d4420804f1bba 0x1f32226c83d1652 0xbec47e84bf8dfe) (w 0x1bcc54488e90bae 0x2ca460f883b009e 0x50c28b44ff8fda 0x109c5b6810d1202)) (q (w 0x1f3228bc0ef08d6 0x1fb42358669090e 0x269428b448781de 0x31c2243c4d9090e) (w 0xdc44f9851787da 0x14b621f833506ea 0xa8437989890c59 0x28742d282d70a0e)))) (q (q (q (w 0x21243f68ab512e6 0x12c42048c2506ba 0x19342968495134a 0x109c23084630692) (w 0x121c692884b08d6 0xcd401e435d89b2 0x109c323843f07d2 0x6fc13b82e6807b)) (q (w 0xf43378ca90af2 0x93c1f684110d42 0x202c08689010286 0x35c4d2846b084e) (w 0x145c3e6403d89b2 0x10fc19a8c5706e2 0xf407784610692 0x2114235842709b2))) (q (q (w 0x2694220835d134a 0x19c201ec46b084e 0xbec540809b0c0a 0x13c0aa81b30d5e) (w 0x6ce20584d51016 0xcd41a28c570f9a 0x13c620883d14da 0x2b244248441092a)) (q (w 0xf422d835d108a 0x1fb20dfc42708d6 0xb9e3e68b67028a 0x6cc04d802f0069) (w 0x54c1738a8d0816 0x11ac22d835d01ae 0xbe0df803d084e 0x315c3e681511519))))))) (q (q (q (q (q (q (w 0x21246c584b1066a 0xd74422803d005e 0x1b6c63e402f88d6 0xfe406e8110806b) (w 0x1c9c55f861f029a 0x1cd40fe85af05ca 0x1784281819f0b26 0xafc22583d5051e)) (q (w 0x8a434a403d81f2 0x29d417d8ad1055e 0x13fc25f82e5098e 0xf442286f30fda) (w 0xb5c27888351082 0x112c59480f9057e 0xf6027802f1072 0x131c67782071205))) (q (q (w 0x3f44f28dd3098a 0x20d4420803d06a2 0xbc41c8b2909e2 0x2ccc4c3403d809e) (w 0x13c54484a701bb 0xd2c42088351652 0x10546424151869e 0x29cc3c784bf108a)) (q (w 0x12540a884b915be 0x19e434e83ab02a6 0x2ca4027803d1bba 0xd2c420883509e2) (w 0x13a0a8c02f1072 0x2bfc22641b385fa 0x13c01e84f103aa 0x6fe01788391652)))) (q (q (q (w 0x211437984150ac5 0x2b7c53984bf037e 0x6cc0a889ed0972 0x1a741d581530696) (w 0x13c01e8ddd0cf2 0x13c401788391652 0x12fa0a8c841106a 0x131c28d8a73082a)) (q (w 0x13c441a88410972 0x6ce3798495009e 0x13c457f85af0899 0x2ca4027803d1bba) (w 0x13fa0dfc02f1072 0x37e40df88450366 0x1a741d5815302a2 0x13c01e8ddd0cf2))) (q (q (w 0x54601788391652 0x2b7c0d981bf1089 0xeac0a9815111d2 0x19e401e8ddd0d3a) (w 0xbc41c8b29009e 0x13c260842e805f 0xf63f6802f1076 0xaca0a8c8f30d75)) (q (w 0x2d41f541b389c6 0x20ec72f809b081a 0xf441c81b3005e 0xe6c58486fc807b) (w 0x81c6778b270676 0x2ad434e8359171a 0x51c60f8b23126e 0x19e441a88410942))))) (q (q (q (q (w 0xbc41d87ed009e 0x289c25c89328137 0x4e61ff8138816b 0x12d433b8ae30079) (w 0xc1c1e489050912 0x29d417d8303123a 0x21241f0804f1016 0xa6c285403d8136)) (q (w 0x46c01e87cd13e6 0x210409c8845032e 0x51c04d8849106a 0x13c017883b0fda) (w 0xbc04f8846805f 0xf6099818a805f 0x168a027c41502ad 0x123204dcb55043e))) (q (q (w 0x664582409f8002 0x46e07a82bf055e 0x4ce4c580491215 0x1c4209cc6a30ef5) (w 0xb44014157840e 0x35120c5c0e11662 0x65e37584b102a6 0xfb47488fad06ed)) (q (w 0x230c1a78e950a36 0xe541c58899035a 0x11c423586eb0962 0x3c8a0ccc153032e) (w 0x1fd413987d509ba 0x12c43758199005a 0x65e0a9819708d6 0x1f720cccb0b0ac1)))) (q (q (q (w 0x472741b384e6 0x3d8410741bf90e6 0x3a7432786510d0e 0x12c406685bd154e) (w 0x34fa0eac19711ce 0x248c48e83210316 0x1bac27882b71052 0xf240ea826d04ee)) (q (w 0x306c580418b8962 0x31a42e18d4b0c66 0x96c43980cb0bfa 0x11ac2e889091592) (w 0x20a42598de1084e 0x7560c581970dd6 0x62c0ea85130311 0x3e0437582ca8313))) (q (q (w 0x109c23589090b3a 0x18340c4802d058a 0x35520c4c1970dd6 0x242406b86a11402) (w 0x362c213846b1592 0x6240cb86eb0317 0x25042e78eec83ab 0x12ac344896d05d6)) (q (w 0x7540a986e50d52 0x9dc375866b005a 0x12c40c48827032e 0x25044918eec83ab) (w 0x6942388899019a 0x1aa46aa85c90d12 0x62441384f11542 0x1bac25885cf03aa)))))) (q (q (q (q (q (w 0x236476388c2834b 0x167421a420f835a 0xc741078471043f 0x6240cb86eb01f2) (w 0x83e0d2838f03aa 0x1bac238831d043d 0x172418e8e98843f 0x12c410788e118fe)) (q (w 0x6241c781a5043e 0x6960ea88e7032e 0x146c36383ed1a61 0x106c28d420f95b2) (w 0x90405f84b90132 0xc44107860311c2 0x283c0c688d9063a 0xbc4a088c3069e))) (q (q (w 0x239c0d688c31fde 0xbbc35285a503aa 0x1a8434386a91596 0x1bac2588197034a) (w 0x2bb205fc189104e 0x1aa405f8471063a 0x1bac0d286a10d0e 0x62c2588189032e)) (q (w 0x2fe0c481970dd6 0x146c48383dd1ce1 0x225c44e84dd17ce 0x223c2c882eb1132) (w 0x25842e585cf019a 0x191c55085a51e56 0x11c423582b1005e 0x1a1c1f081530e26)))) (q (q (q (w 0x1bac05f84b10ace 0x225c55f87d48317 0x137435085c9019a 0xc844aa82430466) (w 0x1c4c235818b123a 0xf8455085a5104e 0x1bac25885670d0e 0x62e05f81530562)) (q (w 0x2a9c39b80cd0479 0x54c158818b102a 0x12c405f83e10dd6 0x62e2e486a0817f) (w 0x1ae192806b0e81 0x1a720a8c2ff02a1 0x2bac6d241979392 0x9e413d816d02d2))) (q (q (w 0x5a614882970c82 0x69607880f50ded 0x75617f8add1e51 0x24dc0388af106f5) (w 0x18ca107c113021a 0x5f4017421f95c6 0x1f4c6be87ca82fb 0x2afc2d3889e8467)) (q (w 0x25ba11ec24b0d92 0x30bc0df4197832e 0x9061718d7e837f 0x22aa12dc6e90fe5) (w 0xf6431a427b9432 0x37542f786b51852 0x1d82147c5770dba 0xa6e2738bd70c9e))))) (q (q (q (q (w 0xa3a159c4eb174d 0x36c2147c2b31036 0x30a452d8b8f19be 0xc2c361868b1036) (w 0xb8e36e85ef0cc6 0x19440178a1317b1 0x198c18586c30d16 0x223414786dd0bde)) (q (w 0xb8c2bf80010566 0xd240c68a0c851f 0xace07c856b0ada 0x374c15783490ba5) (w 0x3e4159840505f6 0x36c2171c6630bde 0x39d2173c4e909c6 0x16b458942eb85fe))) (q (q (w 0xc1e01687f48607 0xe7218ec3490ffd 0x27421acc4cf09aa 0x11ac467435d9352) (w 0x36641d18a7286f7 0x16943d28b25156a 0x14ac62185770086 0x2dc19c40439042)) (q (w 0xeec150831b0fa6 0x10c3d383470b56 0xdd406b83ed078e 0x4440a18ddf0056) (w 0x1eec0418fef00f6 0xcd401783230f3e 0x13c4196816307ea 0xde2021c7bd01f2)))) (q (q (q (w 0x14543e583ed00ee 0x1a6424a86f312c6 0xd642358e0f0b4a 0x1eec33c832d066a) (w 0x19ba19cc7b5067e 0x135c213846b02ca 0xce43d541658cca 0xfd419987bb196e)) (q (w 0x1eec6ed81648673 0xce619c832d02c2 0xcd401583ed06f5 0x1eec19c8585005e) (w 0x1eec37982ca8673 0x1b6c66a435988d6 0xce41ac834686f7 0x1bcc0a980a28673))) (q (q (w 0xb0c38e82fb0972 0x112c08188210afe 0x1ef40f687bb01f2 0x1eac1db838f0086) (w 0x28e1968339017e 0x40e3e1849f005d 0xebc051881f1061 0x14f2051c32d076e)) (q (w 0xd42fa851d0632 0x207c21b881309b6 0x1bcc051832d03ce 0x74a18cc0bf0f76) (w 0x10c040826d0b0a 0xfd418c8415068e 0x28c19c832d02c2 0xc6605f87ab0f76))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c03b834f06e5 0xccc70786231a52 0x1ef41968161066a 0x28c1a383ed0672) (w 0xd663dd84150f96 0x40e2c285770205 0xcd43dd834706b2 0xd6605183390f7a)) (q (w 0x40e19a81030f75 0xce405f80430f55 0x7546e481108087 0x3e450d80a515a2) (w 0x9dc03180810bae 0x9b415881d30c6a 0x5841fa879f0086 0x1eec37984f1065a))) (q (q (w 0x1ef405f87ab0206 0xd6418c87b50672 0x1eea021c0a3068e 0xe2c800408184da) (w 0x1eec04083471eae 0x1f0c5dd85a503da 0x1ba43d38335065a 0xbc196882d0f76)) (q (w 0x1e9c19a87c306ba 0x10c3e287bd1ae6 0xba040c32d105a 0xb5c1f0857f10ce) (w 0x1ba41388d551086 0xd1c38787cb066a 0x1e9c19a87bb0102 0xcb441680430f8a)))) (q (q (q (w 0xbc65883748103 0x1c3c1a487cb13a6 0xcd419987bb0ae2 0x1f14196816107ea) (w 0x81c5ca40a38086 0x386429d8c37167e 0x2744387816f10ce 0x199c051857f005e)) (q (w 0xcd43cf801b0f76 0x1f1404087a70f7a 0x21643e940a58086 0x10c3e282b10207) (w 0x2943e1835d005e 0x10c3e283350102 0x1643e540818f4e 0x3d5c04183bb0e1e))) (q (q (w 0xcd43dd81a9068e 0x1ed202cc0430f8a 0x208472a857f1a86 0x2dc0318375069e) (w 0x9b41968161029e 0x3d5c3dd8059005e 0xcd438787cb0776 0xe2c1b180430f8a)) (q (w 0x1660408449068e 0xbc7f7829f0f79 0x1f0c3dd8583056e 0x1ef2040c0590002) (w 0x28c2d2866706de 0x1eec2bb8c4313fa 0x16419683f50036 0x1f4a051c0430f8a))))) (q (q (q (q (w 0x31cc34f40a581c2 0x169405282a105ae 0x10c3e280d702c6 0x1f12052c3f5065a) (w 0x20c20b0c04318e6 0x5844b9869d1c46 0x58c1fa82a105ae 0x11a0b0c427065a)) (q (w 0xe2424b867b059e 0x36c07187050f66 0xd341a983f702c2 0x127c4e9802b0f7a) (w 0x2947078585005e 0x1eec06b80a30f86 0xcd4191879f0036 0x16429580430f8a))) (q (q (w 0x40c3e24047865a 0xac401740a58086 0x51c28c81608207 0xbc24f8a290f7a) (w 0x28c3e180a50562 0x11c02187c5066a 0x2cf46d3860a808f 0xfb437482710c66)) (q (w 0x20c387802b0f96 0x16f458d802f1ae6 0x11c41689251d3e 0xfd419a83330f76) (w 0x16419681ed03ce 0x20444180430f8a 0x11e070820e8087 0xc8c3cf87d319b2)))) (q (q (q (w 0x1eac05f87c5154a 0x2067ca802e80b3 0x10c50280cd13a2 0x2fc3e28147005e) (w 0x1eac02c87d30147 0x20a415b80a280b3 0x20c46b98b1b0fa6 0x20202cc7ab00b2)) (q (w 0x1f140a38737056e 0x1ef2040c7ab017e 0x204441802d1642 0x11a040c7ab0fa6) (w 0x1f4c0a383230f3e 0xac4315802e808f 0x2fc3e283230f3e 0x1f143e980470f56))) (q (q (w 0x1eac04087b5017e 0x20615b802e808f 0x2a7202cc01700b1 0x1b4c31d40a3850a) (w 0x3362748cac814b 0xb9a0b0c3db0761 0x46f7416389b2 0x79e1c586e283a7)) (q (w 0x2e20f6c6630f8d 0x1a1429c40b98cca 0xa7e2cb8f1c850b 0x1ea20f2c66503c9) (w 0x209c2ff42b18b2a 0x30619480c0856f 0x1a0a167c597130d 0x88c04d42e78b2a)))))) (q (q (q (q (q (w 0x5e62ca81788137 0xba12fc25f005d 0x98c017426184c2 0x94e129802e84c7) (w 0xba135c26b005d 0x1614017426d84da 0xca62bd802e8633 0xba196c57f005d)) (q (w 0x954017425784ae 0x1fe03f802e84ab 0xba03ec07d005d 0x68401741cb8396) (w 0x68e0d1802e8343 0xba0bdc17b005d 0x6a40d3402f82fe 0x61e0d4818682ff))) (q (q (w 0x16420c2c1a90309 0x6a42c741a78352 0xd1e0d4858a8673 0x25b2041c1a90105) (w 0x183403c41a98352 0xbde2cb82f680f3 0x3772076c0ed14d9 0x1f121acc2e110e2)) (q (w 0x11ac3e240ed81da 0x2ad424a8c73087e 0x189c2e081e50f6a 0x38540b3854b0b4a) (w 0xccc18c85770f86 0xcc402387bb0086 0xccc76e8e1486bb 0x5fa1b1c35d0086)))) (q (q (q (w 0x199c2b8856b0476 0x8ee1ae832f0666 0x8ee11d83630f85 0x1f4a0bec17d0a91) (w 0x1694021817d0482 0xe641c983331306 0x5f4076804706ba 0xd7402183330476)) (q (w 0x5fe11b817e81db 0x1ed211bc31902f9 0x1241c8423b956a 0x28bc59f8dcb186e) (w 0x4b2024c07b02de 0x3f02096cc61020a 0x5be0dc81b50186 0x9060238a1d0fa5))) (q (q (w 0x4fc2a780731b01 0xd7617d84d902a6 0xd741b1c1f10f85 0xd7608884d901de) (w 0xdbe18587771d51 0x13642af846b1045 0xaa431e86bb0c82 0x1bcc1b787b506c6)) (q (w 0x1eec15780ef09b2 0x154c3cd42a986ba 0x13641e981f10f86 0x3bc07882a50d7a) (w 0x11c33c8ad10222 0xaa41ae84f10892 0x1ed410c811083e3 0x90408141f183e2))))) (q (q (q (q (w 0x7c60f8807b0433 0x5143e586f305a9 0x1eec0f8846b0fa6 0x1f140a387d283e3) (w 0x21c2a542a983e2 0x57c138814f016e 0x274407682330106 0x10c3dd80470432)) (q (w 0x7c43e284490666 0xaa428083ed0482 0x7c43e2804718e6 0x7c64658e3081db) (w 0xaba119c5d50c65 0x6545868dfd1906 0x1c5434e42a981f2 0x31d456a8d3d092a))) (q (q (w 0x3e402187bb008e 0x35c33180ed0f7a 0x34cc1978dce85ab 0x44416a84b91f26) (w 0x17bc331807b1bbe 0xccc3dd82a90f86 0x3b43de80f90432 0x372154c7bb0dba)) (q (w 0x34844e28a03079e 0x37633c84c1174a 0x190416acbfb059d 0xaac26384c50452) (w 0xc8c67e8d9b055e 0xfbc07c80470036 0x3b43de82a90f6a 0x107c16a42298432)))) (q (q (q (w 0x115c229834b0c7e 0x11c00d83230d6e 0xbfc07687bd01f2 0x128c0ab8b0485ab) (w 0x16cc1d38ab51bba 0x5ac70c435d8cf2 0x2a241ae8d9d0186 0x8a417f82fd05aa)) (q (w 0x86415487b507de 0x11c120879f0646 0x30e3d380ed0f7a 0x11146ea84950475) (w 0x15240af8331065e 0x35c71f85770b4a 0x8dc7f78ddf0f86 0x90407687bd0186))) (q (q (w 0x11c3dd80430666 0x1e347b481b68087 0x1bf42424047864a 0x37c093812301b2) (w 0x52468140c3864a 0x2da076c04d069e 0x22e045826100fe 0x57e131825703ed)) (q (w 0x87210cc6e91289 0xc6431b421d884e 0x13ba114c26d0de6 0x19cc6b488e10bae) (w 0x192444c82379052 0x238211dc5210c9e 0x148446186df0ce6 0x1f8c7d68a608483))))))) (q (q (q (q (q (q (w 0x5ec120823684af 0x1534324864f0a42 0x230c1c7838b1306 0x12bc19f821d1132) (w 0xf041da822911b2 0x3eb4695423788e2 0x8ec04688030fc6 0xcfc10e8d9f01ae)) (q (w 0xed411488d9095e 0x152a046c4710782 0x230c04681cb8396 0x8dc23883c1067e) (w 0xf040e58236811b 0x148433941cb867e 0x23436f88e10396 0xcfc10e88991186))) (q (q (w 0xed411488d9095e 0x4ea046c4710782 0x207c48e88e115e6 0x111406480c71052) (w 0x173402188d90856 0xf0c03f807d0b7e 0x5541358411016e 0x12bc19f821d1132)) (q (w 0x16fc114407d88e2 0x2341e1407f881e 0x95a046c33f095e 0xd3c1c7808d1d22) (w 0xcfc10e88991186 0x11c403f88d9095e 0x230c1a78256811b 0x2342e4878700fa)))) (q (q (q (w 0x87444c807f11b2 0x11c446184af067e 0xcfc10e88991fde 0x1f623888c3095e) (w 0x1dec3b583f1158d 0x1c4034839b0e0a 0x23612a8bee80ff 0x376411f82390ae9)) (q (w 0x111405b80b30c96 0x2ce14e82170636 0xcfc10e8cc91131 0x31e238807b095e) (w 0x3263638b470d89 0x15240b384510455 0xcfc063832902fa 0x31e03e852708e2))) (q (q (w 0x15c43b583491255 0xcc402081a30e0a 0x36c222864b0856 0xa4c06b810b01c6) (w 0xbc440882904ee 0xca40be854902ce 0x149c19f852b073e 0x68e40f836882fb)) (q (w 0x237c1e185a508e2 0xcfc10e8899035a 0x72e03e8471095e 0xf042a582110309) (w 0x31c0be85270396 0x12bc19f847100fa 0xf0401b854a830b 0xf0c2d281a2806f))))) (q (q (q (q (w 0x237c2938185006e 0xcfc10e8899035a 0xde03e8471095e 0x1f8c2a5824b0eb5) (w 0x149c01b8e910766 0x1ec1c781e711b2 0x12bc19f80c702fa 0x200a01bc47100fa)) (q (w 0x3cfa0c2c2771436 0x111432c82a10166 0x1f8a059c1431052 0x200c0a18145015e) (w 0x60c29f804300a6 0x1114059864b0856 0xe2c2e487871fb2 0x5f41c781e71132))) (q (q (w 0x1f401b8527018e 0x12bc19f821d08e2 0x15d46728bfe80a7 0x12e409f805b00a2) (w 0x3e44fc84530692 0x4a40614051812e 0x10ac028833080b7 0x1460a1864b083a)) (q (w 0x24740288fd90889 0x20a41c5808f103e 0x5f41c781e71132 0x8742388609018e) (w 0x12bc1e180370686 0xcfc03e852700a6 0xdc7488f3e806f 0xde238838f018e)))) (q (q (q (w 0x3e44fc8555138d 0x940bb40518c7e 0xb6c13c8c370522 0x1a82029c72b0e72) (w 0x109c01e407d8952 0x19044bc8b7e807b 0x6545418b430bae 0x149c0178a10811f)) (q (w 0xd1452b402f8652 0x2ce13b83e6815f 0x30e2308073027d 0x8aa063c4271865) (w 0x2a7a0bec029004e 0x10c46f681a38e72 0xf3422941ad8b4e 0x33e472541cb88aa))) (q (q (w 0x2a2443b8e7a8423 0x148c53e86bb123e 0x2c84488421d8cf2 0x8de1ec8b528453) (w 0x2cc40d82f303c9 0x39c37d42399156 0xc843db8143003e 0x9fc17d88110bd6)) (q (w 0xabc2eb83cf045a 0x183447a809d055a 0x19445e3401f832a 0x13ac18586c5109e) (w 0x2cc081801f01de 0xa3c450881b10d2 0x7e45582390cca 0x166006801300b1)))))) (q (q (q (q (q (w 0x404346899b0e19 0x1ebc5db830b170e 0xdba008c6650022 0x37dc11cc0ef176e) (w 0x194c17982a08477 0x8ec27b87af03ca 0x231402c8e1502ce 0x2edc5d340598cca)) (q (w 0xf84353405980b2 0x13840c5890c83cb 0x62e287828504a2 0x1aa41dc82ef0af9) (w 0x1a14266887f121a 0x7b60f682cc8477 0x29fa11fc19513d1 0x2bdc3f8424189aa))) (q (q (w 0x1f4212ac66509ae 0x26cc118425788d6 0x992118c5ef0922 0x3fbc462426182aa) (w 0x1b1c1f1825484c7 0x135c213846b0cde 0x110464d807c84ab 0x19bc12b8af70af2)) (q (w 0x209c26b842708d6 0x1344350407d8cc6 0x28743fd425787be 0x3c021427f918a) (w 0x2a3c007c019002a 0x54c00aca5115da 0x11ac00a401988d6 0x2bb426e800e802b)))) (q (q (q (w 0xc8417d846e853b 0x172c0bd85468553 0xb360fe889482f7 0x19446688c1908bd) (w 0xb5633286c50d8e 0x1422177c47908f5 0x13ac16a431b8c72 0x1b454b43238616)) (q (w 0xcbe2eb8b7e80db 0x860be802115d1 0x125c24e86971929 0xddc1d381ee8663) (w 0xd3c1ff83551c0e 0xcce0778ec283df 0xcfe19288330219 0x19ec22981cb0995))) (q (q (w 0xd0e2908a528397 0x26b21aec2030d3d 0x9dc682869d0636 0x38141708ed08637) (w 0x8321b1c96f0456 0x103c0074369828e 0x31d4327823117ae 0x8c623386db09ae)) (q (w 0xc9401083ff1d65 0x1b0414d800e86df 0x2e1214dc5ef0dba 0x149c159438b8cc6) (w 0xcb452d829a871f 0xa6e13686dd0bde 0x10c430b82230499 0x11419e85a71342))))) (q (q (q (q (w 0x1de43b387710e9a 0x1bf2022c3ff0ef6 0x25f2002c733000a 0x171a111c9991b8a) (w 0x28dc475838b02be 0xcb42f7866309be 0x1b120afc6db08ce 0xbec07783491a3a)) (q (w 0x19946f18df7109e 0xe461668b588717 0xabc04e82fb065d 0x1cec0fb432f832a) (w 0x1994199832e872b 0x1ac0bc835c865f 0x116c007406b9c32 0x2ce420b800e82f3))) (q (q (w 0x32618580c88667 0x3afa1aecdeb1189 0x290c4df861d034e 0x19ac12584030d92) (w 0x41c3948c868733 0x2b3a0ffc1ff034a 0x186c1d48c8d0842 0x1e3459a837d031e)) (q (w 0xac09a89a10c3e 0x377c03d86211486 0xdf607c89e307fe 0xabc156827d0345) (w 0x72e3cc81ca873b 0x1be037878d1ad9 0x7a1d1c0d91355 0x347a00fc6af0dba)))) (q (q (q (w 0xabc2eb834901de 0x19940ca823f0ffe 0x376c02f817e8763 0x5fe13b8c3a80bf) (w 0x81e34e82070d31 0xd4362868b001d 0xd626b86650db6 0x1821dac69b0e79)) (q (w 0x199416a846301de 0x26ec3864061884e 0x3a1b6c34906da 0xdb456143b7895a) (w 0x444089893307a2 0x10a1e0c4270cca 0x4c02143c381fe 0x2f82006c017001a))) (q (q (w 0x381419840138da6 0x1b7c030401792de 0xc2c303406188d6 0x94e006825f04a6) (w 0x1dc3f2814f0ad1 0x1cc1b2837700aa 0x15645583ff0692 0x15423480ef1721)) (q (w 0x94c00984271156 0x3f1c3e440558cca 0x4fc0a78a1d0fee 0x1cc1b2805d0616) (w 0x35c3a4405d8692 0x1fe41b187bb092a 0xe4407f81010636 0x1ff40cd83ff035a)))))))) (q (q (q (q (q (q (w 0x9fc48589c70fee 0x11a40778149143a 0x109c357805500ba 0x1563328013064a) (w 0x15402ec861114d 0x33c14340558026 0xc141f1865b08d2 0x1b4c5b1898d0a52)) (q (w 0x109c33286850a1e 0x2e7c4d840cf801a 0x20140a3820d12fa 0x1abc22488ab11a2) (w 0x15406783c5064a 0xdfc00b89b08337 0xddc30f8109020e 0x11a43b28349046a))) (q (q (w 0x109c33280ef034a 0x1c1200bc02107fe 0x125c1c48045033a 0x268c06d88ff093a) (w 0x3940d6839106c6 0x1abc0e1890b138e 0x11601083ff04ee 0xd7c022801704fd)) (q (w 0x33c1e283250892 0x1540cd8a1d0fee 0x18402a80cf00ba 0x52c78b40178206) (w 0x262c099836e808b 0x1b4c0f64055964e 0x1f3c2a4405d801a 0x1861948f6102ba)))) (q (q (q (w 0x1d1c4be8beb06ed 0xa7c39c83d31a2a 0x26846f6861711e6 0x182083c3ff0b4e) (w 0x1861948983077a 0x271c17d818d10a9 0xd6c23480ef1216 0x66e21386650bf6)) (q (w 0x18741108391165d 0x199435786cb0bae 0x235a0cec05d0616 0x126451c8f870442) (w 0x3844d8897d12de 0x1a841cf8805028e 0xffc02a819d0d16 0xd7c02e86af0892))) (q (q (w 0x67600b854f0336 0x1d1c07a81c30499 0x8841c88053135a 0x16bc2d385d70c3a) (w 0x9dc35786f90d96 0x3d602a82fb07fe 0x1a8408380610ff1 0x193c33b868b136e)) (q (w 0xd7c33286af01ea 0x216400b854f0336 0x1741928861033a 0x2cc4554061802e) (w 0x18600b805d00c2 0x12bc60e83af0a29 0x242c17d86df04ae 0x11ac22d86650cde))))) (q (q (q (q (w 0x34940778017084e 0x140200bc00d00c2 0x5c081406187fa 0x4411c8b90802f) (w 0x502083c6dd0d5e 0x1cc53583651976 0x3944209808a8283 0x3fc0e180430f92)) (q (w 0x50423480ef0202 0x3c33b810712d6 0x284c1918b870d8a 0x1b7438d84270616) (w 0x5c33287a103d2 0x5c38d801f001a 0x2bc44e3408b801a 0x5c14d808a820f))) (q (q (w 0x2e7417c408b8206 0x9520cdc33b0283 0xcb4118419d8262 0x349400a819d001a) (w 0x199400b808b0db6 0x37dc5e4808e802f 0x22ac45086850cca 0x4e06780128117)) (q (w 0x236c6fb8bc91379 0x19940458013118a 0x2132009c017084e 0x43c0d18aad092a) (w 0x243c23480ef1216 0xffc03d83490a82 0x109c33286af137a 0x2132045c01702fe)))) (q (q (q (w 0x359460587ad03ae 0x1ec0db80f115e2 0x22c46081951bee 0xd7c13b817f01a6) (w 0x4c0598017064a 0xffc5b585408027 0x109c332805d0117 0x236a047c013002e)) (q (w 0x23e009808f00ba 0x4c047805d1155 0x1d9421e833c8027 0x68c0c986f70cfa) (w 0x43c48589c701b6 0xd24096846901de 0x1ec4de802b0a82 0x1abc1ff8021121e))) (q (q (w 0x5fc1af84270cca 0x21740098325002e 0x4e00980b30026 0x1c6c00b838b04fd) (w 0x4c5d3800d0dba 0x1b7400880588027 0x199404588da8023 0x11244e88285084e)) (q (w 0xa14008800d002e 0x5c357844913a2 0x68a008c00d0026 0x744c2805981ca) (w 0x6e07780ff0036 0x3945ac8b7b0345 0x5740138495066e 0x11a40778559021e)))))) (q (q (q (q (w 0x2ef409a8349066a 0x1abc1ff89bd15d2 0x5c03d84270cca 0x274c45f81c0803b) (w 0x39c1b680f10782 0x19942a08a151416 0x2744295807b084e 0x3cd4045c0170892)) (q (w 0xc94008835f003a 0x18241ca40118026 0x2647b0800f0a4e 0x11a409f8aab00e6) (w 0x7600684270cca 0xbcc045814316c1 0x4c33287a104ce 0x460068011064a))) (q (q (w 0x25a419e40738452 0x274c3b2867b0936 0xdb40d287050712 0x22fc06c83f107f2) (w 0x28a419d85410222 0x21a445184270cca 0x7c453807b1156 0x443fb801700e6)) (q (w 0x227c077801c8117 0x9145da8a91073a 0xec433b868b03f6 0xcbc0ca8e151bd2) (w 0xc2c45186af1142 0x1f5c03d87f7029e 0x5c00f88a7047a 0x4400980731156)))) (w 0x11f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(2,119989651124392436487471108),(3,17047003262),(6,163),(7,14631420108),(8,1148541065181716577),(9,1148541065181716533),(10,1153054010859249824),(11,140202632470568),(12,140753663434967),(13,2397535661658787057073588461058074038717743145),(14,42373787587154701514169496907518451764),(15,9408974517204153983072),(16,62128916963333),(17,37936372719621),(21,5369266217),(22,16979533911),(23,127008962027560),(24,563012082002665501),(26,9408924968811555815614),(27,1031448024290271352),(29,117656200806486),(30,5192928284428608822634516821246167),(33,9798992004),(34,6509723665),(35,15717806727084234682548232),(36,2535563674272599457812123129888772),(39,9445818456959444811921),(40,56631493320757),(41,973058653721331985961728704552),(42,4169423581150825586728),(43,9408979023553701060770),(44,311995045965390008783888285718),(45,21103786607840337464059820811810414598),(46,1148557009308410071),(47,9408924972111030116393),(48,2515281263460538589216845594886172),(50,62127104729095),(51,1062975421308510260),(53,170159960956072910154040706893463100211204),(54,62126970511365),(55,47831977369605),(57,9408979011457798299769),(58,963839046244286517),(60,1117018609252900881),(62,77380661375804778315702324),(63,2292174758727433505135374113062921),(64,2039848),(65,75325540171817),(66,1026944425064693846),(67,15905955972),(68,572024229395554336),(69,9408848405968622395424),(70,7674633752568625463336),(71,9408875428666368778361),(72,13221798029),(73,309517048311104395588531273732),(74,1139543212245262498),(77,69825900978223),(78,60480052076566),(79,136904298946775),(81,16980074643),(82,140204713017396),(85,7181475876),(86,1459221259547115524),(87,1031443076353261701),(88,8228184702363708260488),(89,123153691705397),(90,609131486839280785672988925960),(92,1148544363515281623),(94,117654254436385),(95,2072801),(96,32040039488516880866050069),(97,69521425955105634350530710),(98,1108007568621101203),(99,9076834030941080043654),(100,77380661402826375878246562),(101,10000326709),(102,118761685901447),(104,16711860310),(105,29140413915141),(106,38388006936217796809031732),(110,314474553042897657139131244610),(114,508950742586220566),(115,2751725575),(116,10000425012),(117,10000310324),(118,1764745442952505436583216841670674),(122,2843685336057839263846607103914627371756855336),(125,118760409899029),(126,6308945927),(129,426024),(131,1787965339506884612),(140,105181158474429108314538012),(141,32038821890800980639055879),(142,118210050556051),(146,459414994304696340),(149,9335137992517187469517),(151,9298167939327409668244),(153,4161183751),(154,563012081197359145),(156,8032148676692188619361399119315010),(160,1823994135116488710),(164,3556950021),(168,69827176079407),(171,55529901105197),(172,222108194734179),(173,218259904036963),(174,120960709066900),(175,9408924972110761443368),(176,1117015317967151224),(177,122609976574048),(178,1148544363917926534),(180,2292174759633242354063866572644372),(183,2535578531065519451496867065626632),(186,563012082002927676),(187,10773348923201055662084),(188,69823768099481484590203084),(189,9335097462319832473640),(190,4630945797),(192,125905692565556),(193,125905155432500),(194,136347831435317),(195,1026915284114505769),(196,139104395993141),(197,77380661434356521542279330),(203,7969939264491938611253),(204,67103352950386161659199511),(205,222655534071837),(207,10847144907794660253702),(208,127005338427432),(210,213859440975876),(211,1117024664621449257),(212,16643432489),(213,225206922155171862),(215,37782953708079925550268453),(217,79172018282525),(221,119688342092277902438055995),(222,563009329264042005),(223,567044548113810797914298974310),(226,27204004155144888637243396),(227,122110879294578822356574254),(228,9076811514592278274198),(229,970583076575296010303868387350),(230,9445818456959042035872),(231,64682217299812275660013609),(232,508960090381066257),(233,136904097587406),(234,14905541237436584550453),(235,110016861775403971802210345),(237,13221101609),(241,1806001728584532012),(242,1153060609606910004),(243,1085494519159013581),(245,6375989316),(247,2535603291982110013561476381073474),(248,1416241616946128259159331978041594020624482310),(249,130306959990909),(250,62129789599789),(251,102266259734690),(255,30225580694793182190428181),(256,4685977454512118865961),(259,68727664771117),(260,170161456479584663999728471862468642512942),(261,563012083211083824),(262,508960089374457885),(263,38387305919393552608239636),(264,1393962651480716977909279152454275181629136940),(265,8523595835),(266,7674764372901878702132),(267,103915527094324),(268,1139543212245614780),(269,1085494519158989007),(270,21104029996760417836154294109888528428),(271,633898146602546530435076145214),(273,980486294215325730432828850208),(275,3355828239),(277,3557064724),(279,4685968424769251753998),(281,633901471333153047983961800845),(282,11954053171846933250118),(283,9445818463005751959728),(285,5192928284428498142169525345026258),(286,67704458129435344933036049),(287,60480052248617),(288,77380144799410672119767247),(291,279807698249605407915045617680),(295,1013430876867526816),(296,139104328851662),(298,77380661402825826324111550),(299,77380661375804778315612350),(300,8154397733216836526132),(301,139104395944152),(302,123709756727444),(304,9445746380120664449076),(305,1135033558256771113),(306,9445588744786985230388),(308,77380587593332631719485585),(309,11879456808),(310,16174686248),(311,117660428451893),(313,3557007377),(314,69823103926602493841539094),(317,9298167872246260146196),(319,138553900974133),(320,12550823988),(321,12013690932),(324,9335083949869669654580),(327,1148550411634606176),(330,1031446924644434117),(332,32038674262801896899411984),(334,9445746398265492471968),(336,846774597487591476),(340,633882126121629180568633876501),(344,33853944789819433645621292),(345,9076870068535266394199),(346,8449599697538260811982),(347,72544109497576520995094580),(348,1787985682753929225),(350,38388006967750141965844546),(351,4094124054),(352,53881573187643),(353,1044962115666501694),(354,1013427571419430965),(355,982961267046061886760135213060),(357,1153045214162247885),(358,62127776178221),(359,277332120254960645426268094510),(360,252565762797351157964002607108),(361,1108009767241474203),(362,77380661330763833635692734),(369,9408924972660920402007),(371,277331515718263861816842534956),(373,69827176570927),(374,314474553079610977659002355718),(375,53882311630898),(376,1139514621251829812),(378,68177841971287),(379,2555860942179922658157416654684178),(385,4686036006804967260237),(387,139102583201820),(388,139646433239073),(390,508960090381574231),(391,1013427571419430952),(393,633902075796035834801705967778),(395,69521536662592224732111008),(396,132506789388328),(398,109408319684649),(401,1153061707776196823),(402,67),(403,4685936918816468164630),(404,128108608659496),(405,216060880781411),(406,132506789404712),(409,633902377437149885506078302368),(412,1117024664621465641),(413,262151),(414,1459221259950268420),(415,218256615145492),(417,1044961018638082147),(419,1080992019110461481),(426,508963389251969103),(427,463926292795170823),(428,4686035973815725793288),(430,1135033558256451625),(431,16107004001),(433,309517050045152387211523686404),(435,34156065568772145859969028),(436,62128917159965),(437,138555176222816),(439,279805280065803178243910680582),(445,77077913344507014826090704),(446,170159960956097680743144508894847502196764),(447,29140346839060),(452,15053020595190753755202),(454,9076811514592278274183),(455,9076870068535266418775),(456,38085332759447022556651566),(457,932334193106534532),(459,563017031214809165),(460,8855477553422544478225),(461,218257487446025),(462,4649056913427028819990),(465,119989097627480888594112533),(467,68727664648261),(470,572010484828798980),(474,262463237744553761983762071556),(475,139103053660364),(479,123627312162239812714364957),(481,118207634522244),(484,139104395952301),(485,69827377635407),(490,69826572378191),(491,138003475005509),(495,9445881510652964102334),(496,16980090932),(498,4685909891718393954325),(503,69825901289513),(505,67798659899040244571357978239244173341),(506,108312969494662),(524,262470492037476332792856092678),(530,1751949738842415122),(532,9445854485756463734944),(534,4685981958108189401125),(537,252559717245821291247094112262),(542,563017031214538760),(549,8523669591),(556,963839045505884213),(557,8523409190731657134287),(558,1085491219751608480),(560,999917878962077846),(562,1116961435118477405),(563,1148550411634614491),(574,262472305979617089645590052891),(577,74962182511230067832856615),(583,9408956502255955804280),(585,4612163447820537733161),(603,67625804152854),(614,140204712886324),(616,9445881510652964200638),(637,9445872497402301284404),(644,56631425908743),(646,7674638256168252833927),(648,69823015378970),(652,81922609283100),(655,37782842842948655171092521),(658,213861857525859),(660,15436906723),(664,986406527840714899),(667,38387305766268417840873500),(672,74357129229057795259965472),(673,9076770979996205965335),(674,1085494519158644788),(684,968356943012200476),(686,1121518367771648162),(689,633893310382759229058416877628),(690,1121531563320582360),(691,1153060609606778932),(692,594278926303732231058777817224),(695,72846303883324159557943441),(697,5838807072),(700,896305396288897076),(704,584376917884796147473044504628),(707,68725651185693),(708,1148557009375387855),(710,7969556451925133008937),(713,262474118076930293647676858374),(719,140754603065569),(720,995365344221339735),(728,8523726907),(730,572025878931587117),(732,110621398517234025747955790),(733,37480722248663321169739820),(744,1139543211641258146),(755,171521090464356158835883649262087309901865),(756,13503521126143398363182),(758,262473514794756239832709087236),(766,83023128199221),(773,1144045712428351662),(777,283753167957860360),(784,5838807047),(786,103365100068916),(788,7181492294),(789,4685950429613470851101),(792,314468810091802611547631706116),(815,2576175536713659888931101622157374),(820,1946337297),(822,1134975282328559657),(823,1108009218291196102),(839,69827377618952),(840,8214690355266556165292224770646037),(842,33854018585804027250196524),(845,1787965337292046340),(848,131956026753228),(849,572024229395554372),(853,1139548160517578940),(856,1000293939306824141793743487026),(857,999917878962077719),(858,9408924972111030304974),(860,140204713058509),(867,1153061708313116862),(872,7181492262),(874,270245117720600596),(880,9408956492909435781240),(890,4686035960620042592264),(891,1751936540138848260),(893,1769950938648330244),(894,1787965337157812228),(895,5838708753),(896,1751958533056086060),(897,1823994134176776196),(899,6383050865151618236420),(900,529876724821110505599297830978),(901,163847),(903,6510116881),(907,1787965339506745350),(908,8523702366),(910,8560329651540451844118),(912,262463237744544753136515039236),(913,2576128482901691196567571035996166),(915,3318049),(918,9150665990447714500640),(923,2039860),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(933,3285297),(935,140202832879703),(937,4685950432912005832745),(939,37480611392548597035008028),(940,1819512526996881452),(943,123709823836368),(945,14647106646730057334788),(947,3252549),(948,3318085),(950,140203907317905),(951,8449622216636043550926),(953,8117540285410570313781),(955,1148550411634589886),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,77078356160951921304895650),(960,1837518131762454546),(961,2271892347914856037619194541916176),(964,9187478466033005797508),(965,140204712960173),(967,172884213875445636268416117091897860112430),(968,3219805),(970,3318109),(977,3285359),(978,1044962115666698327),(984,9076798001593970188423),(1012,38388006967750141831471170),(1013,38388006967747942472499229),(1015,138554572144693),(1028,9408924968811891458255),(1030,2576175537922954643422806941384748),(1031,69825900986415),(1035,572019281996005417),(1038,508966686712733734),(1039,140202833838288),(1042,47834124582919),(1045,314470623664994976676175855620),(1047,1144011620587798544),(1051,1031448572636463213),(1057,77380587593332631518183569),(1062,68725651234869),(1064,37480611392544198384386070),(1065,172883715414947216320500868356935667630124),(1067,2150190453584585937943940529537028),(1068,68725986730013),(1069,6912925703),(1071,1080932088410931287),(1073,8854982152514658033717),(1079,56630687809558),(1081,1117012568181407864),(1082,56631426277455),(1084,1013430327178821792),(1085,1769950940997263366),(1087,77380587633869427754893516),(1091,68723033800733),(1093,8523395679932774629508),(1106,62128917299292),(1113,5838544903),(1119,22542136090629),(1125,69825901322327),(1129,572025879400980509),(1131,62128782958640),(1138,504463087085592613),(1140,69827377741886),(1142,140200551743650),(1143,110621398472192531379150926),(1144,3557031941),(1145,7449518127),(1147,56631157776406),(1148,628947897750361596845895565510),(1149,572024230469492798),(1155,1139537163924217958),(1156,9445872500154771898583),(1157,4161183766),(1159,508950741915131945),(1160,1139533865389334624),(1162,68177841807427),(1163,141303955292256),(1166,12819202210),(1168,140204712886460),(1169,136350247354464),(1171,140754601959511),(1172,262472306053458114634320543810),(1176,1148557009912398040),(1178,141295700902008),(1179,53331481591837),(1181,572017632124526614),(1186,9445872508951536042172),(1187,1153060608666992819),(1188,262470492037476332793191841836),(1189,572019281995571222),(1191,120960776331412),(1192,140202833264782),(1193,55528894136325),(1195,9445872508950931939516),(1196,139100904914972),(1197,69825498669118),(1198,9335052421375286984858),(1199,1139536064412590180),(1200,140204712927420),(1204,563017031214735452),(1207,4026966036),(1208,1108009218291196054),(1209,69827377725500),(1213,10133602312),(1214,62128917299232),(1215,1044961022799651021),(1216,1139547611433074904),(1224,56631627259945),(1226,609131789255712054971575115808),(1228,68725986926624),(1233,4026966052),(1235,38388006873148707509223452),(1237,119989097627480888594112530),(1239,1153025970023956541),(1240,62128917282848),(1242,140754200363223),(1243,563017031214342189),(1246,62128917102633),(1247,5369282601),(1248,109408991060009),(1251,3557081110),(1253,1144040757645729833),(1254,9076838533990616522902),(1256,1026874047126208553),(1257,4698177577),(1258,1139547059999326328),(1260,2751643668),(1261,8892262985418631422092),(1265,53332421566486),(1266,69827377602630),(1267,7584096323),(1271,1117016417478754424),(1272,1108005919353659542),(1275,53332153065494),(1276,5839142982),(1277,1143983582974189665),(1280,12684009492),(1284,131948911960085),(1288,1044961022799282309),(1290,2751725590),(1291,9999556640),(1293,68723033915421),(1294,8389042205),(1295,139646433468469),(1296,53329870954518),(1297,572025878662783005),(1300,2751725588),(1301,999903581619470359),(1308,311992929939422362203222278210),(1312,1153058410315186401),(1313,3221561382),(1314,139646432878613),(1315,1143983578611621938),(1317,2068969203677620443952951140073476),(1318,69827377619015),(1319,68010194893611054185111712),(1322,123151745196053),(1323,118761685811348),(1327,495452589698629654),(1332,572025877991931983),(1335,9076811514592278274246),(1336,1108004270018969750),(1337,262472305979671133941301526556),(1338,1153054008510218385),(1339,55530907574277),(1344,1013423728363749521),(1345,60480052314153),(1346,4685981960860659458085),(1348,69827377872990),(1349,77380144799411771631329440),(1353,20605184105320900974636625557790441476),(1354,1144032512986611838),(1359,1765480327390117934),(1361,9445872513900143747260),(1364,572025879736934494),(1370,69827377856604),(1371,8892371100950437871782),(1372,1842008535035191302),(1378,999917878961684551),(1380,1139534415280095380),(1381,139100905914530),(1384,69827377872958),(1387,495452589698629695),(1390,69827377405997),(1391,68725852823612),(1396,62128917086216),(1398,1153045214363582624),(1399,102266460979345),(1400,218257487486980),(1402,572019281996062761),(1403,9408852906269715611783),(1404,1085494518219399313),(1406,16912310332),(1407,572025879736918076),(1409,1117010915222388856),(1410,32038784983802034472189980),(1411,37782916774036839080493084),(1414,60480052568105),(1417,572019282331623504),(1418,7584178224),(1422,138553499295951),(1423,9445872508951535780027),(1426,572025874367619093),(1427,507923),(1429,56629546967087),(1432,117653515968533),(1441,56631426072617),(1442,56631627399209),(1446,77380661434360918045065336),(1447,1117015317564457080),(1448,1823994134915096582),(1450,69827176046639),(1451,8523227183),(1452,4649056922774018572332),(1453,2617507847),(1457,1148557009710989502),(1458,74356870952059543270793248),(1460,7584178256),(1461,138546787393569),(1465,8389484636),(1466,572013784035156009),(1467,1026940575633998021),(1468,8412697201091672653972),(1470,68725651234845),(1473,62129789829217),(1475,1153061708849963198),(1476,122408425186410819356295234),(1477,141295700902000),(1478,119688342092277903713206338),(1481,1260136399559208892119734373530681077569470468),(1483,486444287844851717),(1484,314470623812366244741155962896),(1485,136903963369620),(1489,1148557009375502556),(1492,68726255362056),(1496,68726255394893),(1497,1080987069898653895),(1502,68725986951197),(1504,55531578957860),(1507,9076798001593969721415),(1509,454917444944371744),(1511,1148550411634647254),(1512,1010196854899879905402200621122),(1519,1416249785052263776943936160365091802350731305),(1524,172884213875445634454658452788479907061801),(1528,8892267488468502978700),(1533,68726255534157),(1536,463924644199129120),(1539,56629009989679),(1541,2150190453584585924434242635448324),(1542,98414478770258),(1546,68725651431484),(1551,68725987065885),(1555,9445872513900143747292),(1564,62129319985231),(1568,572025879736918108),(1579,7583858705),(1586,120960776290437),(1589,8187830325),(1591,9445881516150320775343),(1596,5839020054),(1600,5839020053),(1603,88255274414892394825711620),(1605,1153061708313141438),(1611,9076770979996205965462),(1620,9076798002144061571207),(1625,9076838537839242788999),(1635,5838979125),(1639,7181320242),(1653,454892702778163205),(1655,314468809833471633322033012780),(1660,563017031214538822),(1661,508963389252026455),(1663,6308945982),(1665,252559716987521837668862312452),(1666,563000534513369133),(1667,131957436235919),(1671,563012082607030308),(1673,463926289976598566),(1680,572025879535558743),(1682,140202833797270),(1683,9076798001593970114583),(1691,131957302001805),(1692,14647174208971610841094),(1693,53328260284424),(1696,16912310364),(1697,1044962115666583639),(1702,139103322169492),(1705,1148557008704381090),(1708,56631627538473),(1711,6912925715),(1712,1842020080779714564),(1713,4094124070),(1714,6912614447),(1717,60480052568151),(1718,5838635016),(1719,311992929976338370547801489474),(1720,56630687973398),(1722,5838782483),(1729,68726725271643),(1731,53332421533776),(1732,62127776063527),(1735,1801492083522560018),(1736,47833453936662),(1738,1040455223477985427),(1750,62129789739056),(1754,60480052051990),(1755,69825901010991),(1757,549710667369995814319500083332),(1759,572024230469533775),(1762,119687567288493311217205314),(1764,1824010627858006032),(1768,572025878663061566),(1769,5839044670),(1773,1148550411634647206),(1774,69827377856572),(1775,5838807060),(1776,139103322169477),(1780,56628070391816),(1782,68726724976693),(1785,309519165997544756919495245870),(1786,2662693),(1787,56628405936150),(1789,14610330271413866733609),(1791,2150190453584585937947240675246101),(1792,6241755206),(1794,68723436593172),(1802,6912548900),(1804,3221561380),(1811,572019281996062807),(1815,55531914207237),(1818,279807395833728110513388732462),(1821,9445881521099398504638),(1822,1148557009375502524),(1823,1085497268072390852),(1829,2150173131189928839054456693186604),(1830,9298172442926566744188),(1832,10804756496),(1833,141304357847136),(1835,47834259169287),(1836,10805313564),(1840,1153061708514320559),(1850,572024230469156911),(1851,51132458631176),(1855,572019282331172911),(1859,7181320245),(1865,5838733332),(1867,7382818823),(1874,572024230469533743),(1893,38085074311364760412979222),(1894,311992929644143834490854539286),(1896,262473513614020486333089488900),(1898,37480611392548597034950684),(1899,37480611401557445557133340),(1906,1148557008569884834),(1909,9445881522749001294014),(1927,47831507533831),(1933,508967235126427693),(1946,131948912320545),(1949,136347495702561),(1953,9445818437715709255840),(1955,8191286718314249896081),(1957,62568921720526574835605640),(1958,1139536614974398628),(1959,62129789829197),(1960,139103053660188),(1962,14905446626656480772125),(1968,125908712800453),(1974,69825095983126),(1975,126450683093025),(1978,69822545518633),(1982,1139543212379906212),(1983,76473450461723493535613024),(1988,47832312840221),(1994,29139809861661),(1995,53329871052829),(1996,53332152655892),(2002,53329065648150),(2003,53332152754205),(2017,1143983581094649897),(2039,6912925737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742652 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec093869b0ef5 0x25a468781710d3e 0x122c00e889f0b4e 0xfc41fc815d092a) (w 0x15e44e989bf066a 0x228c234813b0692 0x1f5c0a7830b10d2 0x22c00f88a7047a)) (q (w 0x1ec3fb808f1966 0x5c03988ab0026 0x3433284270022 0x6c390881c8027) (w 0x49c5be80310d3e 0x43c06c80df0252 0x23c659801301de 0x7c45387f70116))) (q (q (w 0x1abc03988ab00f6 0x228c00b84270cca 0x6d2008c01110d2 0xb2c350401391ca) (w 0x95426883df0eee 0x199448582fb0dbe 0x4469280ef08d6 0x295c19a89d28037)) (q (w 0x2bdc00d85790692 0x109c23586650cde 0x4600680170022 0x1740c585290475) (w 0x199435c84b50da6 0x57200bc00d084e 0x13ac008401b9ec2 0x8ac76a896e8023)))) (q (q (q (w 0x7e206800e803b 0x17617f88f30d7d 0x16c417e85d900a9 0x22e5aa81b680e7) (w 0x23e1488ed70525 0x193c2fc897f001d 0x1b82067c6370c5e 0x34332877f0d72)) (q (w 0x17f406580c6825b 0x4ee1948546818f 0x21ca0b8c46511bd 0xa520bfc21b03ce) (w 0x3194063419d89d2 0x4213846d1736 0x68e24a80c78cc2 0x4ac4848241001d))) (q (q (w 0x1dcc220412b8dce 0x3c23380b8835b 0x7061bd8809081e 0x33e61385bd019d) (w 0x10620e1c2e10da9 0x33a0f4c34d06a6 0xa419e40cf8d0e 0x2204466820e83db)) (q (w 0x86e40180e1028e 0x21fa114c1a31152 0x1a14096818b002e 0x125411488e1126a) (w 0x5e00686930346 0x199c659802f0085 0x199c659412d884e 0x22a400b81708317))))) (q (q (q (q (w 0x38c14940178346 0x293a0b8c33d03da 0x32c2308dbb1246 0x12546328441035a) (w 0x5c235842709e2 0x13543b740cb801a 0x136406541a3899e 0x1bcc00c40cb802e)) (q (w 0x3424a855c835b 0x5e00b80cb09b2 0x15a2065c6f30029 0x28c7a581f70132) (w 0xbc0bd8043123a 0x3413583290a4e 0x89c6c4822e83db 0x286c46f422785fe))) (q (q (w 0x51c00b89b08453 0x8be454880311b2 0x199402b85891699 0x34374821b11c2) (w 0x22a413b88030452 0xb8439e4057845e 0x8a6578821b85b6 0x237a117c04d06ed)) (q (w 0x200c02b80bf143a 0x8c600688ec80af 0x24720fbc00d03ed 0x3410b4239801a) (w 0x8ee0068aca842f 0x2bba11ec00d05e1 0x341c94241801a 0x956006857884a7)))) (q (q (q (w 0x354a12fc00d1dc9 0x342e84267801a 0xa1e006888a850b 0x25214ac00d0f11) (w 0x341894095801a 0x96600682588537 0x57a10ac00d0429 0x34064415f801a)) (q (w 0x12c40d1812a801b 0x94415a40c988d6 0xa7e2138c9713e2 0x6da15ac2db1be5) (w 0x2c9a04dc1910136 0x15a0c8c0f11d96 0x20402b41b788da 0xbc6330829e8597))) (q (q (w 0x67406280cd04a5 0x2bc2218b9b04a2 0xbc4077810f01ae 0x316213807b0cc2) (w 0x260201ec6cd0079 0x433080c5068e 0xab4077829e818b 0x29c2128c277032a)) (q (w 0x1ec4bd86611382 0x35c0ed844284a7 0x76e1ff842704a6 0x36dc6fb80d30451) (w 0x4460827712de 0x8a650488c910fa 0x94e00086d90645 0x76c46d822911ba)))))) (q (q (q (q (q (w 0x198412840c5818a 0x15c06282ca83b7 0xf41a340c5836e 0x74a01ec0b91262) (w 0x15c0638b1d09d6 0x40ed88a083a7 0x12c40d1829483b7 0x109c0ed8ac91bc2)) (q (w 0x76c059836a83b7 0x10a450e8e588453 0x12bc00742518de2 0x68e26a81a3052b) (w 0x8a404f805704a2 0x3140db81db06d6 0x245a04fc2cb00ae 0x229c456889f1882))) (q (q (w 0x27c1a386750de2 0x3140db8661002e 0x5e02b80010596 0x5c0e980010079) (w 0xf602b81b70596 0x1b5c16a83150665 0xf400080b909ae 0x5e02b81b7002e)) (q (w 0x47b78f950ff5 0x3c2a182ac807b 0x22e4063825b096a 0x109c13b80170cc2) (w 0x6544c8805708da 0x288c3fc409f8596 0xf404f89911176 0xb2c00b80570b06)))) (q (q (q (w 0x15c00b86ef136a 0x227c10088ac807b 0x2e63778018813f 0x405c809f1141) (w 0xf44da85830c1a 0xb2c00b80570dde 0x5c2368252802f 0x61446f401780ae)) (q (w 0x15e07089d8807b 0x15c6b0816d110d 0x15e24d84a30712 0x130424b849d10a5) (w 0x131c544409f8cf2 0xdc43940b98bbe 0x63c52140c5837e 0xe6c41240c7848a))) (q (q (w 0x3a4c1c480db1572 0xffc27a89f71b8a 0x27dc1c4416d81f2 0x3e44b780fd1572) (w 0x3e413b8ecc81fb 0x149c09d418585c2 0x2884401413b8b4a 0x3e401e80bf1152)) (q (w 0x268a01ec0171132 0x29c14c41b782e6 0x14cc30b861f0bc2 0x3bac5a640a782e6) (w 0xa1411c8f42837f 0x20dc55a41d38792 0x5c7c480d083b7 0x202068c147007a))))) (q (q (q (q (w 0x8a645082019fde 0x1fd400082010ff5 0x344128c03d002e 0x8a6000822881a3) (w 0x34401e8017111a 0x358437e83f2802f 0x34610680f701e6 0x13c401e80bf06d5)) (q (w 0x5e1288a1d002e 0x130c10482b512dd 0x36dc1ff8303097a 0x8d201ecaa90cf2) (w 0x2e340f48b130ece 0x2aa41ff8303097a 0x341c515403d807a 0x3de260832681e7))) (q (q (w 0x3a067c0cf184d 0x734576829d1516 0x736376815308e2 0x1f2403180ff03d9) (w 0x2ba4096818b1ca2 0x152419a819d0e1e 0x20043fd83290a4e 0x1fdc4028063884e)) (q (w 0x19ac23980e10ff2 0x268c0b382770522 0x42c4d841e9802e 0x125403188db15d2) (w 0x109c52b8441066a 0x3843fc87f701ae 0x268c0b381e91662 0x3772031c2770522)))) (q (q (q (w 0x59c403827f0276 0x4ee50e86931346 0x2b740f4c2ff1da1 0x22ec44f807300aa) (w 0x4ec03141ed916a 0x18c3498afd03da 0x9dc4d18291004a 0x238c2d088aa80c7)) (q (w 0x10740cb844111b6 0x340c0268e57096e 0x331c23982ad044a 0x18c224802d01f2) (w 0x94192866b0a56 0xa4406d80d71346 0x227a09dc01704ee 0x9403188bb075a))) (q (q (w 0x4ec13b82911346 0x1bf411782ac80c7 0xbfc39e8af10736 0x9dc03983ff00aa) (w 0x2824403813b864a 0x36c07089a3004a 0x65e1af82770522 0x6bc299877d0271)) (q (w 0x377433c849d092e 0x268c192827712e6 0x268c0b981968273 0xa4407087f700c6) (w 0x1cc0f4406384ee 0x7da0b9c0550042 0x28c0a7813f0132 0x1c3c09687e101fe))))))) (q (q (q (q (q (q (w 0x5ec19a819d0472 0x225c19485270a92 0x59c1af81731182 0x65e0a3820e8133) (w 0x9dc14982030131 0xffc166813a8133 0xd7c09dc0db01c6 0xa4a04cc0991412)) (q (w 0xffc09d82cd02e6 0x26446888db035f 0x88430f409984ee 0x149c2a383910b4a) (w 0x1c1ff80550652 0x7a646e88c711aa 0x23ba0f6c3e50249 0x5f432286a31b1e))) (q (q (w 0x5cc0ad87c10006 0x1cf40f1874306c6 0x54456e81ed06be 0x5ce13b82930cf2) (w 0xab4106c04d0159 0x1d9c37e8af10736 0x83e192835f0e7a 0x5440b980e301b6)) (q (w 0x26456e867905b6 0x26613b81e903da 0x22d445d88b1035d 0x7da04cc2770132) (w 0x2ecc13d808d02f6 0x11a408e87f7010e 0x1f5c07f843b029e 0x67462b812d050e)))) (q (q (q (w 0x151c2a483b9066a 0x22340b384270cce 0x229c13b81250526 0x2284293802f0652) (w 0xbe04c889f14aa 0x358a043c325032d 0xba439881dd033e 0x69407887510df6)) (q (w 0x236101832510a2 0x86c04cc593020d 0x23433c82db02a2 0xa4c6758203010e) (w 0x21e19282770e16 0xd7c043813b1411 0x8846d64107805e 0xffc02a839111e6))) (q (q (w 0x41e1af810711ba 0x26619280990e79 0x235c73f85a91251 0xbac02e8b570902) (w 0x9dc04682d90132 0x26202ec203064a 0x17433c82db02a2 0x1c2c1498ceb0406)) (q (w 0x228c52a8277024a 0xbc08388a7115a 0x9dc4798226805f 0xbe017806280bb) (w 0x1cc2ec81f51815 0x94407832507fe 0x9dc14880db1346 0x45c578871e80c7))))) (q (q (q (q (w 0xbf416484bd1216 0x9419286810426 0xa4406d80e11346 0x18c400410784ee) (w 0x9dc1af829101c2 0x91c139875680c7 0xffc03985d9059a 0x9dc4078325007a)) (q (w 0xc940708196807b 0x18c01e880080e7 0x291a01ec35f00e6 0x35946d6406384ee) (w 0x1c0c0e3411791e6 0xb345ac8133164e 0xffc010811700c6 0xd7c192803d11ba))) (q (q (w 0x302c1028a84807b 0x268c148802501b6 0xb1a012c32504ee 0x252467585230cfe) (w 0xfc41fc86190b76 0x741398247049a 0x1d1439e8e97064a 0x16c413b880f0e02)) (q (w 0x5c462b40638bb2 0xaf40a683970b4e 0xcfc0318a1d0cf2 0x1c9c39e8767064a) (w 0x203c2ec85b10e82 0xc9439e871704ee 0x16c474b8277101e 0x7f478d40638bb2)))) (q (q (q (w 0x16c40128063022f 0x22b445185d9101e 0xbc13b803d114e 0x19146c38424804b) (w 0xbe0bb87290a4a 0xf6038802915d1 0x25f208ec06906ed 0x2002099c3ff16ca)) (q (w 0xc943a9413b8c56 0x1c0c10681b482e3 0x1a743a0828d0ed2 0x39d20b9c325109a) (w 0x6a20bbc2450c26 0x1ec20bdc0170cd6 0x5ec012419789d2 0x25f425c8b62804b))) (q (q (w 0xbec00889070cc6 0xb405e801700aa 0x47205ec0170022 0xab4072836f01da) (w 0x15409280f901b6 0x4405e889b04ee 0x2f600b83ff13ce 0x2884089807101a1)) (q (w 0x92068c9e701c2 0xf5c07a40bd817a 0x224451c866303d6 0xd7c4f380110d5e) (w 0x12544be84b91332 0x39600b89b1092e 0x25f44cc89e702d9 0x11cc07289b1092e)))))) (q (q (q (q (q (w 0x4433580bd06be 0x1fd2072c017004a 0x3d600b88590022 0x15407c8d0500b1) (w 0x13d442683ff04ee 0x39407a835f0d5e 0x3f202ac025017a 0x125c24e89e7030a)) (q (w 0x1abc07a8055114a 0x15601280bd06be 0x4402a8863112d 0x231202ac017004a) (w 0xc1c4024059920e 0x3e5c0128011017b 0x83a072c01700aa 0x9dc1af851f0322))) (q (q (w 0x381407d884c81eb 0x243c01080f481f7 0x163407d83ff026a 0x1abc574833501ca) (w 0x19ac012801108e6 0x200400b805500f6 0x2482010c0551f2e 0x226c00b801104de)) (q (w 0x5c4d884950022 0x344700806080ab 0xffc4f3834f06aa 0xd7c01280551362) (w 0x51c05e40558042 0x94008805500c3 0x217c44b4055802e 0x5c012801100aa)))) (q (q (q (w 0x88c08484b680ab 0xddc25d82b903de 0xd3c4f383ff19f6 0x15442c80751002) (w 0x841af80250022 0xcec2194021802e 0x15613b812501f2 0x5c008888d10d2)) (q (w 0xfe420f8d6e80eb 0xddc4fc845707e2 0x42c4e3822501da 0x49407c8cc701b6) (w 0x229c357807501a3 0x4444688691146 0x1d60108017004a 0x3961a583f1137d))) (q (q (w 0x228c3fb80570b0d 0x39448888ab10d2 0x94008888d00ea 0x15e00b8021114e) (w 0x30e420f89b70421 0x1444fc88f7096e 0x1d61a780f9198e 0x4444689111156)) (q (w 0x5c45388a310d2 0x86010802500ae 0x271a012c4970619 0x25c4077810d1496) (w 0x231402e866709b2 0xcec47880bf11c6 0x93c43c829480af 0x1f9422d805d82aa))))) (q (q (q (q (w 0x109c23580bf118a 0x3ee6a6880481eb 0x3f61f6840301e9 0x1364143405780ae) (w 0x42c053822a823b 0xdc4155837705fa 0x19bc45c80ef0692 0x365426c812d12e2)) (q (w 0x2fc47188c50cce 0x8407e846b04ee 0x15e192802100ae 0x15c053c0bf1135) (w 0x2fc46840578042 0x4b605f802081fb 0x39344df834914dd 0x11ac07a816d87da))) (q (q (w 0x226c33383990fca 0x3f402b8017118a 0x26202bc12d0042 0xcec478815105da) (w 0x28744038679136e 0x1b40a640f5864a 0x1d0404c872702fa 0x2b7450e8e050e16)) (q (w 0x3722036c67902a2 0x340c0ea804d00ca 0x36c08289c70556 0x19e40a8806d01c6) (w 0x201c032ca1d04ee 0x1b607a84f1143a 0x25bc38582e10131 0x84192806c81eb)))) (q (q (q (w 0x5e43fd406d80ae 0x109c12e894f095e 0x35c070812d88d6 0x38141da41799452) (w 0x24c0c98722830b 0x36c08289c70556 0x24e13b80d3030a 0xc9433c8177136e)) (q (w 0x1b4010817900f6 0x1b602b8a1f00ae 0x12940da828b05dd 0x1bf43ca80ad009a) (w 0x1cf43a0876702b6 0x5cc06d807b064a 0x36c03d843d136e 0x34e50e87f4815b))) (q (q (w 0x932036c05700da 0x13243ce874b0352 0x2da458a8a890806 0x77c1c3859711aa) (w 0x15c036838503b2 0x5c01084f10cd6 0xdfc216829680af 0x35c07080fa80db)) (q (w 0x1b62ec811700da 0x29c03684f100c5 0x238a036c0570042 0x8403680fb817e) (w 0x19e44db806280db 0x84278806d143e 0x5c407d406380ae 0x1b603180570042)))))))) (q (q (q (q (q (q (q (w 0x18c0368171143d 0x234c3fe405780ae 0x15c2ca88d501fa 0x99c44d40578042) (w 0x34a031c0170022 0x8403180170022 0x15c008889100ae 0x28044b04063802e)) (q (w 0x1b600b80111136 0x1f541358a010641 0x2544077810f00ee 0x54c1858c8b1a0e) (w 0x153c00b80110dbe 0x70c22c816881a7 0x224c010806d01a6 0x18c02b801110ca))) (q (q (w 0x445984063802e 0x15e02b801700c6 0x15c6ef8063824a 0xb422588e280db) (w 0x3ee01688e281a7 0x5c02b80d300d9 0x2dcc46984a481a7 0x16541c0838711aa)) (q (w 0x45e6ef812481fb 0x18a407c8c7900e9 0x13c408b8075869e 0x34e02b802101a6) (w 0x34c070802d1009 0x15208bc01700ae 0x1d8c1ba406580ca 0x10f40b4c5ed0ef6)))) (q (q (q (w 0x9e40ac82ee82e3 0x5cc0b880ad0d22 0xf5406d80e101c6 0x1ec21e8177136e) (w 0x360c10440ad8cf2 0x2b42d3804906ce 0x19403d8177087a 0xf5433c80db01c6)) (q (w 0x12607087fd1902 0x201a02ac0d100a9 0x38401084f10092 0x12602b80d3022e) (w 0x232c4f2807f02e1 0x18a433c83d51c4e 0x32040248807069e 0x38c07080db022e))) (q (q (w 0x167a024c05701a6 0x1d3c03640658dbe 0x1b602b80490042 0x1b403fc0e10179) (w 0x1b600b80570892 0x1abc27887fd00a9 0x8403180e11902 0x1d40bd80570092)) (q (w 0x84278805700da 0x1560c580428093 0x1fba02bcf750125 0x860248021017e) (w 0xe9c0a683fb06e5 0x75a031c7270093 0x124c55c884d0f66 0x1fea036cddf0c42))))) (q (q (q (q (w 0x22aa03ac8a100e6 0x2340a58ceb1efe 0x9dc03b82730226 0x8ac0b3870b12de) (w 0x1f5c03987c8811b 0x12b400f82688127 0x53c53a81d30472 0x1ba4421801f8dd2)) (q (w 0x2b616b826d065a 0x2b445580731009 0x2b64b7808d0126 0x2d60a584010169) (w 0x2cc43fb84270cce 0x15ba068c07701c2 0x7c11d83110342 0xcb413686e91086))) (q (q (w 0x3440498805003f 0x8403a80ad01c2 0x1bcc00c830e80eb 0x8403a80198c1a) (w 0x231c008889080eb 0x23400f87e68127 0x5c00888e3148a 0x5c049860d0076)) (q (w 0x440c488e2811b 0x1d40468017014e 0x6cc3fe40758042 0x1d445e88d1003e) (w 0x79c007401f8042 0x238c008889a80eb 0x112403f8124811b 0x2ada00fc01f002e)))) (q (q (q (w 0x6d44e9818d0692 0x3df471f8167066a 0x7a03fc07b0b7a 0x524415401f82f6) (w 0x17a425e880c815b 0x19e44cc80890b72 0x36c27c802e8113 0x25bc4d1897301c6)) (q (w 0xbe56e82770cf2 0x1df46c7838311dd 0xc06d80f481a3 0x78c0ad864501a2) (w 0x22401782db0436 0x2b7413b80530f6e 0xcfa001c67902a2 0xcec3db87b910f6))) (q (q (w 0x19e40a88add0112 0x4140438138805f 0xf2c2dc405381e2 0x1344f283771712) (w 0x3d404c87c10216 0x271c17e81d50e86 0xbc02981491216 0x28743fe8002809b)) (q (w 0x13450e87fc8007 0x19e40a88add0006 0x7c30680b3064a 0x15c01740038042) (w 0xd6419288bd005f 0xc94017404d80f6 0x1502017c07b06b2 0x12e427a84f3083a)))))) (q (q (q (q (q (w 0x2dcc38c8ccf0cce 0x13413b802f1126 0xc00f80210c1a 0x52001c01f0166) (w 0xbe27886f31cb2 0xbc010860d0589 0x7c010802f943a 0x1a402440038006)) (q (w 0x3b42638e4b0e4e 0x2b40ea870316b6 0x38c06d8f6d138e 0x3e466381511146) (w 0x7b450e812515ba 0x7c010860d0cf2 0x392a024c3250006 0x2b7433c81d500c6))) (q (q (w 0x1bcc13689ae809b 0x2d6c0a1804d15fa 0x340c07684c700d2 0x3db44e380ad05f6) (w 0x331c0a880e301b6 0x1a4c50e812501f2 0x124278860d0cf2 0xc00f8021064a)) (q (w 0x165c69088a28093 0xc94306806d009b 0x2ae43cb80fc80a7 0xc94310806d1bbe) (w 0x7c024805309e2 0x8430680030d5e 0x12603b80b48007 0x183401d8011143d)))) (q (q (q (w 0x447e14053802e 0x14c01040578076 0x201a031c003003e 0x4445640778022) (w 0x21643fd4087911a 0x149c5bc40899142 0x35c27684e50caa 0xcb409282e30566)) (q (w 0x11cc04485ef0cc6 0x7c00b80210cd6 0x9fa044c0630892 0x8450f808902be) (w 0x226001801f0d26 0x21ec0f081df153d 0x18840368ddf198e 0x17bc032406d864a))) (q (q (w 0x84306806c8133 0x18c0448003003e 0x3d44067860a8007 0x16f4317863707ba) (w 0xcfc0dd401f8632 0x13f2031c325003a 0x1bf41c48b8d05de 0x2f2c03180db1572)) (q (w 0xc9440788f11802 0x9dc291850900e6 0x256c0e282c080c7 0x23c1488953164e) (w 0x1cc1928277003a 0x302c16b81b6803b 0x242c17d82fd0642 0x7407180db020a))))) (q (q (q (q (w 0x148c28480630286 0x2014374801f0ff2 0x9dc40786af0a9e 0x841368073064a) (w 0xc6414d401d8006 0xaac5788ceb113e 0xb6453a873d05f6 0xa443eb82d705be)) (q (w 0xc9413b80e104e6 0x7445586e90fee 0x203c357854f0042 0x1ff200ec00304ee) (w 0x1aec2ad82a71442 0x166c2cb85991146 0x8200ec003003a 0x4aa00cc01d0032))) (q (q (w 0x3d5200ec46b0962 0xc8440382fb180e 0x3c416b8703029e 0x2354444827712de) (w 0x44c3f3806900e2 0x29141848045021a 0x9b400880bf115a 0x64046803b1716)) (q (w 0x5c00180210c1a 0x7e16d81068033 0x872022c2771bfd 0x148c5fd86450846) (w 0x1140a4885706c6 0x203c56e867918d6 0xac455a406384ee 0x33ac1bc83f709f2)))) (q (q (q (w 0x18c578810902fa 0x203c39e8045067e 0x19e46358add04ee 0x2ae43c0401f803e) (w 0x13d4153810d01b6 0x3a1c5688e970ab6 0x165c2cc8b730e32 0x19e4635801f070e)) (q (w 0x2a242a882ee803f 0x1de41588d83156a 0xdd41bc834d07f6 0x4240a6817d19d6) (w 0x18c393833f15e2 0x203c70287410e7a 0x31ac50e8add04ee 0x178c23e40638cf2))) (q (q (w 0x21342d885110756 0x18c02282db1bda 0x2874635801f1146 0x19e413b880f15ba) (w 0x6400180210c1a 0x7e00c8021005e 0x14a017c0cb1159 0x660108019003e)) (q (w 0x7e449801111a9 0x22aa022c0770fe9 0x21d417b4053805a 0x23dc52f8b2b083e) (w 0x3e4663805113f2 0x18342258d5f069e 0xc0108019064a 0x65436887528033))))))) (q (q (q (q (q (q (w 0x183402b8051864a 0xec008802f002e 0x18340288a290286 0x640018021002e) (w 0xbe6c786448043 0x5c02880e10089 0x3fbc00c80030042 0xeda001c0030032)) (q (w 0x17c1ef4017896a 0xba00cc6db0d6a 0x29c44640218656 0x4405f88ac805f) (w 0x223a028c08d005e 0x237202bc8bb0022 0x3d1a02fc8970022 0xbd4449406389d2))) (q (q (w 0x1b6016802e80d3 0x2232039c49d17a1 0x398400b4077861e 0x1b3c71e8ba3047a) (w 0x18ac4024089913a 0x2b60018102811f 0x23e4688885011d 0x226c04781ad1155)) (q (w 0x83a059c0ad011a 0x22ac70a8249007a 0xbfc230846b06ba 0x3c415184b90692) (w 0x16c4541823f01de 0x153c2ec894b102e 0x5b402e40b591b6 0x23c455846b08b6)))) (q (q (q (w 0x231433380790fca 0x14ac05988db016a 0x226c213808d0cd6 0x96453a405d815a) (w 0x19a43f28415009e 0x22ac25c86f3017a 0x238c6a1871d0472 0x98c2bb8545179e)) (q (w 0x17422480f90206 0x1bc37d408d8006 0xe7418082490eba 0xab415785dd04fa) (w 0x216c0ca809d1aea 0x40c07c88d1110a 0x16c05e406f8006 0x377c072862111a2))) (q (q (w 0x3e4081807b0222 0x44202dc0030892 0x40c07c807b00c2 0x186001805d0892) (w 0x137c18582650019 0x18445586df011f 0x50c02d88e30cc6 0x1ec03c81110fca)) (q (w 0x3e404688db04c6 0xc335805d0206 0x252c318881680bb 0x67402a4061864a) (w 0xf0a02ac427068a 0x23627480630316 0x10c00b84390199 0x2ce00180e901d6))))) (q (q (q (q (w 0x4dc27182d30241 0x22f431587fa816b 0x193c2c081671c2a 0xf844a28aa3128e) (w 0xc2de83250dd2 0x28a40ff8a14819b 0x6541848003064a 0x1fc29580cd118e)) (q (w 0x336056801100ba 0xf45c183a900c1 0x385440085d915d2 0xc941af862b00f6) (w 0x3bc13a82a0819f 0x5c04680630306 0x18e001842702ba 0x11a4046c0970169))) (q (q (w 0x18c07485590a32 0xd2419a82890472 0x1f244de8ae9029e 0x199c29380491002) (w 0x18ac4ac80cf0ff6 0xd7c192807b084e 0xf3454940498006 0x28544be89b10096)) (q (w 0x51c45f89371452 0x12402f89bd008a 0x17401680cd06be 0x1602024c0ad064a) (w 0x2a8c4a386ad0c9e 0x38540b386e907c2 0x1fc45080030b7a 0x17405680490192)))) (q (q (q (w 0x4fc04b82b68097 0x12e417d85210c4a 0x8fc2ad816701de 0x38544a588170672) (w 0x19ac2a785d9032a 0x3fc5e3407f8006 0xcd40ce805513a6 0x62a04bc667084e)) (q (w 0x43c02180ef011a 0x109c06b80e901d6 0x5a046c0030cce 0x234031815d06b6) (w 0x149c04b82890472 0x1f5c0a7807f1142 0x2fc1f088a700f2 0x2b403d805d0cd6))) (q (q (w 0x144001804b0092 0x12602e802d0092 0xb4025c865039d 0x12402e8069015a) (w 0xb4024808900c7 0x37ea03fc00300ba 0x18640fb8af10576 0x1642eb8601013a)) (q (w 0x3bac25c86630d8e 0x5c0a388bf09fa 0x1e2c2d287f5092a 0x29436984cd04be) (w 0x1fc44b886500d2 0xb4031889d015a 0xbc001804900ba 0x12602e802d0092)))))) (q (q (q (q (q (w 0x159446d8b6b1329 0x1984040836b084e 0x17602488df08da 0x191c15080b30d51) (w 0x2ba031c0030c9a 0x2c0c234407f81d6 0x7dc2fc863302c2 0x8dc03385810302)) (q (w 0x251c00b86470c9e 0x25410c8b1f03ca 0xf8421385bd0dd2 0x2d3c23440678006) (w 0x195c15b8f4d0202 0x20600184270c9a 0x18940408a170541 0x26f41a48e1502ce))) (q (q (w 0x2364461833907c2 0x2b405f88a900ce 0x3cec001804900ba 0x12402e80bf1152) (w 0x1f8c0a7813c8103 0x7dc0e881210142 0x125425680170472 0x2d3c14084450512)) (q (w 0x18947a682a100aa 0x2fc45483e1084e 0x22600188030a4e 0x273200dc9d50035) (w 0x47c02a40958cce 0x6c0ae84e312ba 0x60c581809513aa 0x285c00184270112)))) (q (q (q (w 0x20479d806711b2 0x17405680bf1152 0x6e00187370092 0x22a40568fa71005) (w 0x12446f8899017e 0xc39b401b8036 0xc39b801a8093 0x15617d831c8037)) (q (w 0x1d202ec2830a61 0x1fa2033c4dd09a6 0x284203ac3250bb2 0x1d62040c0030306) (w 0x22615782ab031e 0x137c18582610019 0x2ef4022409d8dbe 0x3dc06e40a187fe))) (q (q (w 0x2e4a052c0f9064a 0x4446a080d91166 0x12841b48f9901be 0x3e41928693028e) (w 0xc03f40af8006 0x107c2ed8d6e80ff 0x18a456b84b719f2 0xd3c47b886f1ae2)) (q (w 0x200a059c0f9064a 0x349205ac3ff177a 0x30a064c8e11606 0xbec49184d91606) (w 0x17bc1c740cd89e2 0x33e2bb88ad0cc6 0x660678019100d 0x17a43db87a30041))))) (q (q (q (q (w 0x19e43478ad111d2 0x6540c780930043 0x2ec0ff82a7054a 0x1ec1928a290222) (w 0x7ec5cc40cf8006 0x38546f4809b0da2 0xcf204dc07b032a 0xa41d38c871bea)) (q (w 0x37a404d80a90056 0x19e403d81951c2a 0x33c3fd80298006 0x116022852b0036) (w 0x2a644880cb1141 0x26c01d80cb010d 0x1140a381450152 0x6c29580cf0286))) (q (q (w 0x1c04b8548808b 0x376c010803b0153 0x6340c782a7054a 0x28a408880bb03fe) (w 0x1ec00d83250a56 0x1142bb85270a9e 0x7cc0ae40218006 0x8e404b808d1c7e)) (q (w 0x1ec00d87c9011b 0x52c0a185450a4e 0x1fda068c7f50006 0x50c06887f50196) (w 0x6c04687d681a3 0xc2a2852700f6 0xb5c2b1408d8196 0x105411c806714ea)))) (q (q (q (w 0x23444687d50de6 0x6c0688147028a 0x19e00181430a8a 0x19c01d80110151) (w 0x11429385770042 0x230401480ce8043 0xc9409d402980be 0x1fc08e40459192)) (q (w 0x114453806788d6 0x8402f88970052 0x2282010c01b0a56 0x1ac40a08b89025a) (w 0x22f456888e90182 0x7fc0ca82a7054a 0xcec514811101ae 0x19e421e868f064a))) (q (q (w 0x182014c00300f6 0xd7c7b78e15007a 0x1ec33c843d0c1a 0x14ac00d80210052) (w 0xaf41a1855a807b 0x38542ec86d102ce 0x30a022c325032a 0x13640778461062e)) (q (w 0x11ac3fd8b25021e 0xa40a1803d1142 0x84022807b0a56 0xce402288910036) (w 0x2b4010801b0c1a 0x46c69c8b8c8053 0xc944b980d5134e 0x84c3a1403d8006))))))))) (q (q (q (q (q (q (q (q (w 0x4d401e84f500e6 0x4cc1ff89bd028e 0x1a3c306832506be 0x1ec33c843d02ee) (w 0x15043078d82807b 0x23a42cb84b91252 0x4440ff82a715a2 0x10f434783251452)) (q (w 0x116001807b0cf2 0x68a030c0670fed 0x19e23589710392 0x2df430a802300d5) (w 0x26fc0ae8495156a 0x62c1a4825513a6 0x1ec33c817708d2 0x1ce0018667084e))) (q (q (w 0x290c24d86111569 0x2a2410982a70f1e 0x25c03984b911d2 0x3bc07880671146) (w 0x1140308b25021e 0x14ac2138667007a 0x10f40bb868f064a 0x6c010807b0cf2)) (q (w 0x224c025403d8a9e 0x1ac40a08046808b 0x197c6c1847f0c22 0xa9c1528ad111d2) (w 0x28a408880bb03fe 0x19e421e83250676 0xaa023c00300f6 0x183c308806b0046)))) (q (q (q (w 0x2b7c6c1847705ba 0xc9456888e90cbe 0x1ec33c843d02ee 0x3d840ed40238006) (w 0x6d423a849b02ce 0xbf41538a810f1e 0x3bc078802305f6 0x11c3fa8b25021e)) (q (w 0x224c3ea8045111a 0x10f40148527007a 0x14ac33c868f02ee 0x6c03c807b064a) (w 0x6a011c0ad0042 0x154230402993f6 0x1fc54a84d90186 0xa4043846b02aa))) (q (q (w 0x1e400887e70126 0xf601180ad0042 0x11ac033807f1529 0xf43338029010e) (w 0x8c05680210022 0xf6050801a8053 0xc2c03284df01e5 0xf40438155073a)) (q (w 0x38546f481fb048a 0x1ec3068093032a 0x1f54011889d003e 0x2b401080790052) (w 0x28404e8086807b 0x22743ea803d0cc6 0x8403c80230052 0x8600180ad0036))))) (q (q (q (q (w 0x8e07c86f51ad9 0xa6278804d0149 0xf653983a71ced 0xb9c1d283a70055) (w 0x11633c8ab5040e 0xa402287fd0079 0x14ac03d868f0046 0x3e47b68679064a)) (q (w 0x128c55a40478036 0xffc1af8be88097 0x13630683251ba2 0x1c943c881190e7d) (w 0x10f4011804d029a 0x2e403d80790222 0xc9433c8f6d008e 0x6c01080f9015a))) (q (q (w 0x11245e78806808f 0x3fbc0a38f6f1002 0x2b4023807b0222 0x85a026c02101f2) (w 0xc2c26f876d18de 0x1b743fd86690fb6 0xc46088c71142 0x2004224801880ab)) (q (w 0x6607c8fef00aa 0x1bec34e8c150395 0x36406f8129024e 0x377c088804d0032) (w 0x2b4192807b0c42 0x11c00d802101f2 0x12542d68b068033 0x9c22382450bda)))) (q (q (q (w 0x11cc09a837d066a 0x2bc1ff835f15d2 0x112419284f113c6 0x3fbc03d860d01f2) (w 0xc6ef80d701ca 0x8400c87f7004f 0x136295801b015a 0x198c36f808f0f91)) (q (w 0x11c02687fb100e 0x4440a180791fde 0x8400c80f900f6 0x321a023c003015a) (w 0xc45be872f0e42 0x37c0948b5116e6 0x377c088804701b2 0x3e400c807b0c42))) (q (q (w 0xc9400d852b0042 0x44a00cc003015a 0x64401402183fe 0x1ec19280208063) (w 0x4440018195028e 0xc4295814700f6 0x1740214021815a 0x2c0c659846904aa)) (q (w 0x15dc0bf808109c6 0xc3338527084e 0x6c25081470e5a 0x226401088c30062) (w 0x23ec46c40218032 0x11ac33c80cd035a 0x1fc00d80c90a9e 0x226401088a908d6)))))) (q (q (q (q (q (w 0x95453740318032 0x27bc0628441071a 0xc4461866708b6 0x109c01088a908d6) (w 0x8600180191132 0x1f8c20a821514e9 0x22a437980f90cd2 0x15dc2a282391a86)) (q (w 0x847f788c31006 0xc60018019015a 0x248c018803708b9 0x230c2bb8d431152) (w 0x6401080ad1fde 0xc45e788e08063 0x847f788c30892 0x222018c019015a))) (q (q (w 0x11e19287791c96 0x13605685730041 0x1bdc3b281750679 0x36406f8129024e) (w 0xac4df83511bbe 0x3db40b44055864a 0xfe46ef80d901be 0xc94295804d00aa)) (q (w 0x236403d83d5119a 0x200c056801b0062 0x6e00c802101f2 0x95a02ac1f90111) (w 0x1b7c247830b006e 0x238402681471152 0x230c40180310036 0x2b400c80211fde)))) (q (q (q (w 0x1ec01e80448033 0xe8c514401b8cf2 0x24dc6a08dc48043 0x128460f81470042) (w 0x62010c3250d26 0x3fbc45040198092 0xde00182a08063 0x3aa022c00301d1)) (q (w 0xc1f0404d8006 0x186001821680bb 0x2742033c00309f5 0xc2b3406b8006) (w 0x1e60018b0480e7 0x14da03fc00304e9 0xc5c940818006 0x23e0018264811b))) (q (q (w 0x962049c0030c49 0xc15440978006 0x28600181e4813b 0x1f2052c00304c1) (w 0x165c32f40038006 0x25c027407d95a2 0x2a6379841514ea 0x237a057cfef1131)) (q (w 0x6646da40b986d6 0xd242eb84828177 0x3066c882af15a2 0x1c82043c0871151) (w 0x1ec70c81b50492 0x11402680428187 0x13a403187b0808b 0x1cc2e28017030e))))) (q (q (q (q (w 0x2402e84270142 0x61a004c0190dd2 0x641e48445007e 0x2a2417f8694807f) (w 0x64035404d91d2 0x255c00740a1815a 0x191c3438197002e 0x17421386e90012)) (q (w 0xecc18f850c8013 0x53c03986ab1a6e 0x1f5c00b81630c9e 0x2540c5836111f2) (w 0x2bd445086670732 0x40400488a7034e 0x17444f84270d5e 0xfc01b40098032))) (q (q (w 0x194c0a18a2901ae 0x1ba402e807303a6 0x19a40318d26801f 0x385404d834902ce) (w 0xfe21385231686 0x2543eb80ef0cd1 0x13a401f88a115f2 0x1834374800f002e)) (q (w 0x6402e889f084e 0x19c18f80b6801f 0x10c1fa80390066 0x90404880b08067) (w 0x28c049808308d2 0xd24019800b01fe 0xcd401589d307da 0x53c02e8427088a)))) (q (q (q (w 0x14440b380c28017 0x3640938123006e 0x444087807f01be 0x5c04a835b01de) (w 0x1f5c0a780450016 0x2bd445086670732 0x174004800f114e 0x227c21388a310d2)) (q (w 0x1442004c01900f6 0x1d043bd82dd022a 0x514334814115e2 0x26c2f28bfb1c5e) (w 0x6545868d130a46 0x2e03d868f0fd6 0x134167849b040d 0x84c544839f05fe))) (q (q (w 0x62c25c816311d2 0x19e4020800b1142 0x1a3c45188690fd6 0x3e00c807b113e) (w 0x148c5a183530015 0x39c07882d08017 0x5e0a28669117e 0xd041dd8083016d)) (q (w 0x9c457c847516ee 0x5c3eb8783029e 0xac4e983ed1762 0x227c4518869066a) (w 0xae00c88a1114e 0x3c44e987210025 0x19a400b88bf0a82 0xda009c07b028a))))))) (q (q (q (q (q (q (w 0x5bc0b3852f181a 0x12e4494847f0026 0x81c2d982d7009a 0x125434c869d16fa) (w 0x2284333802b088a 0x1a3c00780450016 0x2445586790fd6 0x228c43487f700f6)) (q (w 0x2b4050889f084e 0x1ac05640098032 0x24050888c801f 0xb9416e87428013) (w 0x2400788a88027 0x2312004c0490032 0x3dc461400f87de 0x3e07c800f005a))) (q (q (w 0x22e42298a771055 0x6419280f90982 0xb47d28802802f 0x3e4007854f002e) (w 0x5e42f88d8801f 0x3e004800f0159 0x3e00780290011 0xa6116832517bd)) (q (w 0x1fea007c049001d 0x257c45c402b983e 0x237a019c019116e 0x69c6a1403780b6) (w 0x2dd401b802d1186 0x24056800f0c1a 0x27a01bc0490032 0x36fc2cb863f0b6a)))) (q (q (q (w 0x13045448453156a 0xbf401385a70cf2 0x3e419280ad1ba2 0xe6004800f006e) (w 0xe40008aa90055 0x3c00484c1006e 0x14c11488a8801f 0x222015c00f0012)) (q (w 0x1de4103803799de 0x8c3478ba9007a 0x3e47b680ad00f6 0x19e445188690012) (w 0x64007889f0056 0x148c6af81f08013 0x21400e400f86ae 0x6445a888f0012))) (q (q (w 0x22ba00ec0191172 0x112401980010402 0x2200ec019003a 0x6445a802b835a) (w 0x6a01cc019111e 0x2b403d80230d1e 0x21b427880f91eda 0x2400e80391162)) (q (w 0xc940cd401b8032 0xa44948a88803b 0x13c4251849b00fa 0xa600d83250012) (w 0x3643a087210115 0xc9445f8a29003a 0xbec10f401d80f6 0xe620a82710152))))) (q (q (q (q (w 0xcd42828ac513a5 0x35c0778a570882 0x540a18a290222 0xfe03d842708d6) (w 0x12e40a280390fa9 0x2df42d2804d003a 0x2c0148ab5040e 0x1dc03d868f0fea)) (q (w 0x13c4379802f0cf2 0x224c432801b0012 0x12a45bc401d8056 0xa1c22d804518ca) (w 0x11ac21384d90316 0x2c46040298032 0x21f400d80291002 0x2405f88db1192))) (q (q (w 0x2e00e8897015a 0xab42da8ad70b25 0xbf4321863f0d6e 0x374c4fc845705fe) (w 0x7600580f90036 0x8e2015c5b30095 0x12e405482fb0e0e 0x19a406f87e51056)) (q (w 0x3e41f780bd1bbe 0x13c417a891500da 0x2c05680090892 0x1a3c3bc8036805f) (w 0xc943fe807b1752 0x2c00d80f91eda 0x29cc31f8a68806f 0x5ac10385b51782)))) (q (q (q (w 0x24278803703b2 0x3e47b683250cf2 0x8a01bc00b0036 0xde005803700f6) (w 0x3e005800f0035 0x101c087844f137d 0x1e142dc8145164a 0x1dec39f87bf077e)) (q (w 0x2427883890ef2 0x2ea4347800f0cf2 0x3e005801b00f6 0xbe0568037005d) (w 0x8ca01bccff0015 0x13c4f789db0be2 0x1bfc3f1841504e2 0x200c05f80370972))) (q (q (w 0x54c37980af1186 0x2c22480ad0012 0x2fc201bc019005e 0x29d403085f30466) (w 0x54c379841504e2 0x19a43f140398032 0xdc17d80390083 0x112405788031186)) (q (w 0x2fc00580f9015a 0x240e68009005e 0x14526877a805f 0x8c4598071003a) (w 0x232443e88010056 0x3e47b6844b002e 0x16005802f0036 0xb0c539820719dd)))))) (q (q (q (q (q (w 0x69c0078ba90d1e 0x3db4460800500f6 0x21f427880f90896 0x5c33c80091192) (w 0x6400d802f0016 0xa400440058092 0x6405f88b88017 0x2fc01488c4801f)) (q (w 0x2bd40564017814e 0x3e004800f000a 0x3e00780170011 0x2ea005c00b115d) (w 0x205c0ca84b908d6 0x2c00480050bb2 0x6e2005c019015a 0x23a4040816b0492))) (q (q (w 0x13c403d803d1b06 0x169c6df8aff0012 0xc943f58c410cf2 0x1400780ad0016) (w 0x2da41f6875e802f 0x2c6208495002e 0x2e002800f0012 0x1c2200bcaf50009)) (q (w 0x2c447889310ca 0x2e00c800f000a 0x69c161400f8896 0x2b400780590c1a) (w 0x2c224866b000a 0x19040d5401b8032 0x11c1d085350a76 0x24ec30b8249098e)))) (q (q (q (w 0x1400484f10c32 0x1c7200ec00b1eda 0x16430686b7034e 0x1407c80ad001e) (w 0x6c335800b0892 0x131c71a400f8032 0xbf4007893b003a 0x3e47b6801b05fe)) (q (w 0xcc17a8915015a 0x14335800b0892 0x1e41d38156801f 0x2427887eb0f1e) (w 0x169c33c8ea51b7e 0x3db415f8005001e 0x142d38ddd01f2 0x1e9200dc00b001e))) (q (q (w 0x1d43f488af034e 0xc94335860d1162 0x3c0058005015a 0x8c3fe401d8032) (w 0x6c0558b150362 0x3c002801d064a 0x2e2007c00b015a 0x3c00484f1017e)) (q (w 0xe240098afe8013 0x1c747b686b71e9e 0x69c06383d50182 0x142d380f90c1a) (w 0x2c46680171186 0x2419288b7015a 0x3c4018019001e 0x36404640058092))))) (q (q (q (q (w 0x2e6c18d6e8013 0x3e00c8927115d 0x2b417d80550461 0x2ef45d88dc48027) (w 0x238c06c89ab183e 0x222446a802d021a 0x51c03580f91176 0x201c00c8005015a)) (q (w 0x1ac4e5800111c2 0x2b40028019115a 0x6e328812e802f 0x6a00ec66d0159) (w 0x35c3318e3b170e 0xc2c7f78ddf0ff6 0x11cc00e80210dba 0x2b401680110cd6))) (q (q (w 0x6c14780308037 0x14008803b015a 0x3e469d88028037 0x6c03d80490142) (w 0x124454401d815a 0x5e00b801b003a 0x1ac07c8f350221 0x2b400b88a700f6)) (q (w 0x4c401a40178032 0x11ac0e08015095e 0xe200ac6db1a4a 0x1f9c417809d0622) (w 0x43c08886690286 0xfc44e80f91396 0x2fc40386f300f6 0x5c00380ad000a)))) (q (q (q (w 0x35643fd4007800a 0x1bfc3ed401b815a 0xc2c2eb80a91ad6 0x3c00d84df00ca) (w 0x230a007c0990db6 0x6e0568049015e 0x1400a800f0075 0x2902003c017000e)) (q (w 0x432e86d7068e 0x1f82000c0ad0032 0x198c00680a50dfe 0xc2c2eb8d6b1182) (w 0x394c40084df00ca 0x22d400088d900be 0x5c278800711ba 0x22da000c0050032))) (q (q (w 0x1e002801900ae 0x64002806b010d 0x3c3c004400f815a 0x51c7cc88bf06d2) (w 0x1a40168053100a 0x3c22483250002 0x643fc4009815a 0x2b40138000802b)) (q (w 0x169c5d485e6802f 0x26f41af834f002e 0x1ec306802507fe 0x2b400080e5064a) (w 0x2c1b34017800a 0x3e46b6800b972e 0x227c45185a71752 0x40728009002e)))))))) (q (q (q (q (w 0x14007832500f6 0x6fa004c019015a 0x238449a88df00ba 0x198c18580b5000a) (w 0x238445480af1186 0x400784490012 0x32004c005015a 0x2d4400984df014a)) (q (w 0x19a43f286211bbe 0x3e402c80bd0cc6 0xbd407d806f0dbe 0x40288449005a) (w 0x2b4192800909e2 0x1acc1ce400f800a 0x2d142ee8d130692 0xa44638195161a))) (q (q (w 0x444e846b09b2 0x2b400280070012 0x1f5404b881e8027 0x90c12583ed0642) (w 0xc2c2eb820b0c2e 0x4c00886df00ca 0x1c00f85a702a6 0x2b400780090002)) (q (w 0x2c6ef4007800a 0x169c5d487fd01f2 0xc9400484f1002a 0x3c00080e500f6) (w 0x2e0568005000e 0x198c006808f0fb1 0x54c26f830b0cd2 0x2cc36f80f9115e)))) (q (q (w 0x2400584f11176 0x64003800f0002 0x6f40884011800a 0x2b403d80f91bbe) (w 0x1c00580110b4e 0x592003c001001e 0x199421380031952 0xe36f846b09ae)) (q (w 0xc2c006808f0081 0x3e4331892309be 0x200c36f84f10036 0x2447080031132) (w 0x1400380010c1a 0x92 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h27 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3957 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u36 Z2029 36),Z2852⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4097,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 Z1268 121),(R u37 Z2290 37),(R u57 Z3118 57)⟩,⟨(R u79 Z556 79),(R (R Z1577 u15 15) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3323⟩,⟨Z927,(R u37 Z1876 37),Z2682,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u57 Z2080 57),Z2887⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1339 u122 122),Z2345,Z3198⟩,⟨(R (R Z669 u69 69) u78 78),(R u96 Z1656 96),Z2488,Z3446⟩,⟨Z969,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3765⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1180,(R (R u106 Z2166 106) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),Z4150,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1456 21),Z2388,Z3258⟩,⟨(R u79 Z776 79),(R u106 Z1756 106),Z2583,Z3524⟩,⟨Z1022,(R u101 Z1941 101),Z2792,Z3825⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,Z1220,Z2218,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z471 12),Z4166,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1518,Z2420,Z3301⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3610⟩,⟨(R u21 Z1057 21),(R u101 Z1995 101),Z2815,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),Z2045,Z2856⟩,⟨⟨(R Z272 u5 5),Z4101,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨(R u12 Z570 12),(R u96 Z1588 96),Z2472,Z3372⟩,⟨Z933,(R u37 (R Z1888 u5 5) 37),Z2691,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2096 106) 121),Z2901⟩,⟨⟨Z373,Z4138,Z373,Z373⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u106 Z2356 106),(R Z3207 u122 122)⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),Z2537,Z3488⟩,⟨Z989,(R u37 Z1911 37),Z2765,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1195,Z2170,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1470 u157 157),(R Z2404 u15 15),Z3262⟩,⟨Z792,Z1765,(R Z2591 u122 122),Z3547⟩,⟨(R u92 Z1029 92),(R u37 Z1960 37),Z2796,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4085,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1224,Z2222,(R Z3050 u91 91)⟩,⟨(R u106 Z495 106),(R Z1524 u32 32),(R u79 Z2426 79),(R u96 Z3305 96)⟩,⟨Z894,(R u36 Z1819 36),Z2639,Z3639⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),Z2829,(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),Z2052,Z2863⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4126,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3155⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 (R u92 Z1633 92) 96),Z2478,Z3384⟩,⟨Z943,(R u101 Z1892 101),(R Z2699 u100 100),Z3743⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u106 Z2144 106),Z2908⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,(R u96 (R u92 Z1431 92) 96),(R u106 Z2367 106),Z3225⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1703 65) 101),Z2551,Z3500⟩,⟨Z1001,(R u101 Z1933 101),Z2769,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1208 u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1490 85),Z2411,Z3293⟩,⟨(R u79 Z812 79),(R u36 Z1774 36),Z2606,Z3598⟩,⟨(R u92 Z1035 92),(R u37 Z1971 37),Z2802,Z3904⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4089,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u96 Z1228 96),(R u106 Z2261 106),(R u92 Z3096 92)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1533,Z2435,(R u96 Z3309 96)⟩,⟨Z899,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2644,Z3645⟩,⟨(R u85 Z1068 85),(R u36 Z2017 36),Z2838,(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R Z2059 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4130,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1317 92),Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 Z1640 96),Z2484,Z3415⟩,⟨(R u27 Z953 27),(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u106 Z2156 106),(R u57 Z2923 57)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2382,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),(R u36 Z1725 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3517⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2777,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1216 96),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z460 12),Z4162,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1506,(R u79 Z2415 79),(R u96 Z3297 96)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3603⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),Z2811,Z3910⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4093,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1242 57),(R u37 Z2281 37),(R u57 Z3106 57)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1544,Z2450,Z3318⟩,⟨Z908,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2675,Z3663⟩,⟨Z1076,(R u36 Z2023 36),Z2842,(R Z3953 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3958 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R u36 Z2030 36),Z2853⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4098,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1271 121),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨(R (R Z562 u76 76) u91 91),(R u96 (R u79 Z1582 79) 96),Z2462,Z3325⟩,⟨Z929,(R u37 Z1879 37),Z2684,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u57 Z2083 57),Z2888⟩,⟨⟨(R Z349 u69 69),Z4135,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1353 27),Z2349,Z3204⟩,⟨Z672,Z1659,(R u57 Z2490 57),Z3449⟩,⟨Z972,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R (R u106 Z2167 106) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z421 1),Z4151,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1458 21),Z2390,Z3259⟩,⟨Z777,Z1757,Z2586,Z3525⟩,⟨(R u92 Z1024 92),Z1957,Z2793,Z3854⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1221,Z2219,(R u121 Z3036 121)⟩,⟨⟨(R u12 Z473 12),Z4167,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1519,(R u79 Z2421 79),Z3302⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),Z2626,Z3613⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z2823,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1105 85),Z2046,Z2858⟩,⟨⟨Z285,Z4102,Z285,Z285⟩,Z1296,(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨(R u12 Z576 12),(R u96 (R u79 Z1589 79) 96),Z2473,Z3373⟩,⟨Z934,(R u101 Z1889 101),(R Z2696 u100 100),Z3703⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4013,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1143 21),(R u121 (R u106 Z2100 106) 121),Z2904⟩,⟨⟨(R Z375 u136 136),Z4139,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,(R Z3209 u122 122)⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),Z2541,Z3489⟩,⟨Z990,(R u37 Z1913 37),Z2766,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2181,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1475 85),(R Z2406 u15 15),Z3263⟩,⟨(R u12 Z795 12),(R u36 Z1770 36),(R Z2592 u122 122),Z3548⟩,⟨(R u92 Z1030 92),(R u37 Z1961 37),Z2797,Z3899⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4086,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u96 Z1225 96),(R u106 Z2250 106),Z3052⟩,⟨(R u106 Z505 106),(R Z1526 u32 32),(R u79 Z2427 79),(R u96 Z3306 96)⟩,⟨Z896,(R u36 Z1822 36),Z2641,Z3641⟩,⟨(R u85 Z1064 85),Z2009,Z2830,(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),Z2053,Z2869⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4127,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3158⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 (R u92 Z1637 92) 96),Z2479,Z3385⟩,⟨(R u27 Z944 27),(R u101 Z1894 101),Z2700,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u106 Z2145 106),Z2909⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,(R u96 (R u92 Z1433 92) 96),Z2369,Z3226⟩,⟨(R u79 Z759 79),(R u101 (R u65 Z1704 65) 101),Z2560,Z3501⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2770,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),(R u79 Z2412 79),(R u96 Z3294 96)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u36 Z1775 36),Z2607,Z3599⟩,⟨Z1038,(R u37 Z1972 37),Z2803,Z3905⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4090,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1231,(R (R Z2274 u76 76) u100 100),(R u92 Z3098 92)⟩,⟨(R u12 Z516 12),(R u96 Z1537 96),Z2437,(R u96 Z3310 96)⟩,⟨Z901,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2645,Z3649⟩,⟨(R u85 Z1069 85),Z2019,Z2839,(R Z3948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R Z2060 u100 100),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1325 92),Z2339,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z644 u5 5) u15 15),(R u96 (R u92 Z1643 92) 96),Z2485,Z3417⟩,⟨(R u27 Z954 27),(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R u106 Z2158 106),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1447,Z2383,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z773 79),(R u36 Z1728 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3519⟩,⟨(R u92 Z1017 92),(R u101 Z1938 101),Z2778,Z3822⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1217 96),Z2205,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z462 12),Z4163,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1507,Z2416,Z3298⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3604⟩,⟨(R u21 Z1049 21),(R u101 Z1986 101),Z2812,Z3911⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4094,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 Z1245 57),(R u37 Z2284 37),(R u57 Z3111 57)⟩,⟨(R u27 Z528 27),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3319⟩,⟨Z922,(R u37 Z1873 37),Z2677,Z3665⟩,⟨(R u21 Z1077 21),(R u36 Z2024 36),Z2849,(R Z3954 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3959 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),Z2031,Z2854⟩,⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨(R u12 Z566 12),(R u96 Z1583 96),Z2465,Z3327⟩,⟨Z930,(R u37 Z1880 37),Z2686,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R Z2086 u42 42),Z2889⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u27 Z1355 27),(R Z2351 u42 42),(R Z3205 u122 122)⟩,⟨Z674,(R u37 (R u1 Z1666 1) 37),Z2511,Z3470⟩,⟨Z981,(R u37 Z1908 37),Z2753,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R (R u106 Z2168 106) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z429 u137 137),Z4152,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1461 21),Z2394,Z3260⟩,⟨(R u12 Z788 12),(R u106 Z1758 106),(R Z2588 u122 122),Z3545⟩,⟨(R u92 Z1026 92),Z1958,Z2794,Z3866⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4083,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u96 Z1222 96),Z2220,(R u121 Z3037 121)⟩,⟨Z476,Z1520,(R u79 Z2424 79),(R u96 Z3303 96)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),Z2630,Z3632⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z2824,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),Z2047,Z2859⟩,⟨⟨Z289,Z4124,Z289,Z289⟩,Z1305,(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2475,Z3375⟩,⟨Z936,(R u101 Z1890 101),(R Z2697 u100 100),Z3706⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z2906⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u106 Z2361 106),(R Z3210 u122 122)⟩,⟨Z689,(R u101 (R u65 Z1692 65) 101),Z2547,Z3491⟩,⟨Z992,(R u37 Z1914 37),Z2767,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u32 32),Z2183,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1478 85),(R Z2408 u15 15),Z3291⟩,⟨(R (R Z801 u15 15) u32 32),(R u36 Z1771 36),(R Z2593 u122 122),Z3550⟩,⟨Z1031,(R u37 Z1969 37),Z2798,Z3900⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4087,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u96 Z1226 96),(R u106 Z2252 106),(R u92 Z3087 92)⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1527 96),(R u79 Z2428 79),Z3307⟩,⟨Z897,(R u36 Z1825 36),Z2642,Z3642⟩,⟨(R u85 Z1065 85),Z2011,Z2832,(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),Z2057,Z2875⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4128,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1313 u58 58) u154 154),Z2329,Z3166⟩,⟨Z628,(R u96 (R u92 Z1638 92) 96),Z2482,Z3412⟩,⟨(R u27 Z945 27),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3747⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R u106 Z2148 106),Z2910⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,(R u92 Z1435 92),(R u106 Z2372 106),Z3227⟩,⟨(R u79 Z768 79),Z1712,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3505⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1935 101),Z2771,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,Z1496,Z2413,Z3295⟩,⟨(R u96 Z823 96),Z1782,Z2610,Z3601⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z2804,Z3908⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4091,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1235,Z2276,(R Z3099 u122 122)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u96 Z1539 96),Z2439,Z3311⟩,⟨Z903,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2646,Z3651⟩,⟨(R u85 Z1073 85),Z2020,Z2840,(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1129,Z2064,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,(R u92 Z1326 92),Z2343,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z656 79),(R u96 (R u92 Z1644 92) 96),Z2486,Z3443⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R u106 Z2161 106),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1449 21),Z2385,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z774 79),(R Z1737 u42 42),Z2579,Z3521⟩,⟨Z1018,(R u101 Z1939 101),Z2790,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,Z2206,(R u121 Z3026 121)⟩,⟨⟨Z465,Z4164,Z465,Z465⟩,Z1510,(R u79 Z2417 79),(R u96 Z3299 96)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R (R Z2617 u52 52) u179 179),Z3608⟩,⟨(R u21 Z1050 21),(R u101 Z1987 101),Z2813,Z3912⟩⟩,⟨⟨⟨Z173,Z4095,Z173,Z173⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨(R u27 Z532 27),(R u27 Z1566 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3321⟩,⟨Z924,(R u37 Z1874 37),Z2678,Z3666⟩,⟨(R u21 Z1078 21),Z2025,Z2850,(R Z3955 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3960 u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),Z2035,Z2855⟩,⟨⟨(R Z271 u5 5),Z4100,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1282 u91 91),(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨(R u12 Z567 12),(R u96 (R u79 Z1587 79) 96),Z2466,Z3328⟩,⟨Z932,(R u37 Z1885 37),Z2688,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u121 (R u106 Z2093 106) 121),Z2896⟩,⟨⟨Z370,Z4137,Z370,Z370⟩,(R u27 Z1358 27),(R Z2354 u42 42),(R Z3206 u122 122)⟩,⟨Z683,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3473⟩,⟨(R Z983 u91 91),(R u37 Z1910 37),Z2764,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R (R u106 Z2169 106) u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1462 21),Z2399,Z3261⟩,⟨(R u12 Z790 12),(R Z1761 u100 100),(R Z2589 u122 122),Z3546⟩,⟨Z1028,(R u37 Z1959 37),Z2795,Z3868⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4084,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u96 Z1223 96),Z2221,(R u121 Z3039 121)⟩,⟨(R Z484 u42 42),(R Z1521 u32 32),Z2425,Z3304⟩,⟨Z883,(R Z1815 u100 100),Z2636,Z3635⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),Z2827,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),Z2051,Z2862⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4125,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2476,Z3376⟩,⟨(R u27 Z941 27),(R u101 Z1891 101),(R Z2698 u100 100),Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),(R u121 Z2106 121),Z2907⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u106 Z2366 106),Z3211⟩,⟨(R Z695 u142 142),(R u101 (R u65 Z1698 65) 101),Z2548,Z3495⟩,⟨Z995,(R u101 Z1932 101),Z2768,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1206 u32 32),Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1487 85),Z2409,Z3292⟩,⟨(R u96 (R u79 Z811 79) 96),(R u36 Z1773 36),Z2594,Z3551⟩,⟨(R u92 Z1033 92),(R u37 Z1970 37),Z2799,Z3901⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4088,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1227,Z2255,(R u92 Z3088 92)⟩,⟨Z512,(R u96 Z1530 96),Z2429,(R u96 Z3308 96)⟩,⟨Z898,(R u36 Z1831 36),Z2643,Z3644⟩,⟨(R u85 Z1066 85),(R u36 Z2016 36),Z2837,(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),(R Z2058 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),Z4129,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,Z3178⟩,⟨(R (R Z640 u5 5) u15 15),(R u96 (R u92 Z1639 92) 96),Z2483,Z3413⟩,⟨Z946,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u106 Z2154 106),Z2911⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,(R u96 (R u92 Z1438 92) 96),(R Z2379 u78 78),Z3231⟩,⟨(R u79 Z771 79),(R u36 Z1724 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3506⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2776,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1500,Z2414,Z3296⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2613,Z3602⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),Z2806,Z3909⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4092,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2278 37),Z3105⟩,⟨(R u12 Z521 12),(R u96 Z1541 96),Z2444,Z3317⟩,⟨Z906,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2674,Z3661⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),Z2841,(R Z3952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z345,Z4133,Z345,Z345⟩,(R u92 Z1328 92),Z2344,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z657 79),(R u96 (R u92 Z1650 92) 96),Z2487,Z3445⟩,⟨Z959,Z1905,(R u101 (R u85 Z2742 85) 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R (R u106 Z2164 106) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z4149,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1452 21),Z2387,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z775 79),(R u106 Z1755 106),Z2580,Z3522⟩,⟨(R u92 Z1020 92),(R u101 Z1940 101),Z2791,Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1219 96),Z2217,(R u121 Z3027 121)⟩,⟨⟨(R u12 Z470 12),Z4165,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1517,(R u79 Z2418 79),(R u96 Z3300 96)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3609⟩,⟨(R u21 Z1052 21),(R u101 Z1988 101),Z2814,Z3913⟩⟩,⟨⟨⟨Z179,Z4096,Z179,Z179⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2287 37),(R u57 Z3117 57)⟩,⟨(R u79 Z551 79),(R u27 Z1571 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3322⟩,⟨Z925,(R u37 Z1875 37),Z2680,Z3668⟩,⟨(R u21 Z1079 21),(R u36 Z2028 36),Z2851,(R Z3956 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
