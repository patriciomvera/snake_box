import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 56630687883271) (lf 16175145191)) (node (node (lf 11342520455) (lf 12080021539) (lf 11342520455) (lf 11342520455)) (lf 1417261) (lf 8707854109071898083468) (lf 8855513644349823500462)) (node (node (lf 10268876947) (lf 16107044931) (lf 10268876947) (lf 10268876947)) (lf 8855234388183685070992) (lf 52232641470535) (lf 16980598971)) (node (lf 6241394709) (lf 12685107381) (lf 140202699612375) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 13356277897) (lf 893035)) (node (node (lf 1216014783430647814) (lf 13087604776) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992653) (lf 16040845519) (lf 132507057660081)) (node (node (lf 10256777027746147745798) (lf 139652339056726) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33538661834789) (lf 1794139) (lf 2089087)) (node (lf 999887088542466190) (lf 1564855) (lf 436900847076114464) (lf 3244315))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 876623) (lf 139104396091597)) (node (node (lf 2951695242168969052168) (lf 125356405981236) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11879702671) (lf 14027448465) (lf 2023635)) (node (node (lf 14429905047) (lf 15435915366) (lf 14429905047) (lf 14429905047)) (lf 34638307680279) (lf 9224371956933029675162) (lf 141304359002361)) (node (lf 10805780625) (lf 17248542897) (lf 59930162520101) (lf 3260715))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 7315529805) (lf 69826438291535)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 11216124826914795126824) (lf 12470404365078690807826) (lf 16577781975)) (node (node (lf 720660063086346376) (lf 139654083887216) (lf 720660063086346376) (lf 720660063086346376)) (lf 8254890043) (lf 53332690001999) (lf 141303956250849)) (node (lf 88253503491431971867082756) (lf 811075) (lf 61029808136231) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3293523) (lf 548871) (lf 548871)) (lf 30239321546759) (lf 14430101703) (lf 15638257833)) (node (node (lf 10268778629) (lf 14362001443) (lf 10268778629) (lf 10268778629)) (lf 7315267629) (lf 7449747535) (lf 62129856946257)) (node (node (lf 12147957909) (lf 2064451) (lf 12147957909) (lf 12147957909)) (lf 3557187603) (lf 51682885648454) (lf 9372081034554964132026)) (node (lf 270233571573268492) (lf 16980091061) (lf 14967038159) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 15637979273) (lf 1941739)) (node (node (lf 13892722831) (lf 126455112319016) (lf 13892722831) (lf 13892722831)) (lf 1433647) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 15772418144) (lf 118207768879251) (lf 118207768879251)) (lf 29140413874196) (lf 6376087635) (lf 69826438225983)) (node (lf 999903581216882830) (lf 2089151) (lf 1153045214564942032) (lf 3227941))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (lf 26391030824968) (lf 1679555) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 15101206733) (lf 2056371)) (node (node (lf 18143619768341) (lf 16913317990) (lf 18143619768341) (lf 18143619768341)) (lf 30239925518358) (lf 1567305453124927564) (lf 141304358969585)) (node (lf 319523) (lf 17248526497) (lf 59380406452260) (lf 3211569))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 385059) (lf 5167947789) (lf 110621361574202983892762670)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 14698602707) (lf 140754200477928)) (node (lf 87971199107208) (lf 4501284810151336230938) (lf 69825364418639) (lf 9482770506747171700960)) (node (lf 125905692598437) (lf 1859779) (lf 60480052314150) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 14430036103) (lf 16712016101)) (node (node (lf 11342585993) (lf 876579) (lf 11342585993) (lf 11342585993)) (lf 7315234829) (lf 7449862223) (lf 62129789829200)) (node (node (lf 30238247673875) (lf 123159664394326) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 423386199232135190) (lf 141304224653501)) (node (lf 414364152811913228) (lf 69823216705591) (lf 1843297) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (lf 819750800968704134) (lf 127556637982856) (lf 1941613)) (node (node (lf 13892968591) (lf 136350717116456) (lf 13892968591) (lf 13892968591)) (lf 4228243495) (lf 62128917192781) (lf 1007699)) (node (node (lf 100615582834823) (lf 139653010145376) (lf 100615582834823) (lf 100615582834823)) (lf 103915996881045) (lf 14967087323) (lf 69826371108926)) (node (lf 6509830161) (lf 12819292335) (lf 1153045214564843680) (lf 3211559))) (node (node (node (lf 2582715319200744800263) (lf 126453501706256) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 97318121808009) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 16175079633) (lf 1126035161941164210)) (node (node (lf 144128933447761928) (lf 16643981419) (lf 144128933447761928) (lf 144128933447761928)) (lf 1107989974220161190) (lf 15101305037) (lf 17249067249)) (node (lf 29140078370853) (lf 140750240579744) (lf 130307497435301) (lf 3326257))) (node (node (node (lf 13745036271621) (lf 126454038577176) (lf 13745036271621) (lf 13745036271621)) (lf 10994736881380318609442) (lf 14832771277) (lf 140203907735759)) (node (node (lf 1677893651) (lf 15301640259) (lf 1677893651) (lf 1677893651)) (lf 11879686313) (lf 14161584277) (lf 17181909224)) (node (lf 12550627475) (lf 16845873339) (lf 140202833862875) (lf 3227907)) (node (lf 99517413499013) (lf 15369609413) (lf 9076870068535266394278) (lf 3162443)))) (node (node (node (node (lf 106662426886276) (lf 3195235) (lf 106662426886276) (lf 106662426886276)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 16175145129)) (node (node (lf 5167521805) (lf 17046683683) (lf 5167521805) (lf 5167521805)) (lf 15906250925) (lf 14027448463) (lf 132507192107217)) (node (node (lf 47832447000599) (lf 15772336214) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 1108007568553951382) (lf 1153060609606910140)) (node (lf 10805764239) (lf 12819325111) (lf 53332555735073) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3195259) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 630851) (lf 13429720636300764741676)) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (lf 7449600047) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 14429642899) (lf 131956697071716) (lf 14429642899) (lf 14429642899)) (lf 846776247694688404) (lf 16846151899) (lf 9445881521099733975230)) (node (lf 15100813465) (lf 12819341489) (lf 106993846205060452603936802) (lf 3326247))) (node (node (node (lf 13355786375) (lf 136349106503696) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 8855446076609906966672) (lf 16712130743)) (node (node (lf 17593863946248) (lf 17046683755) (lf 17593863946248) (lf 17593863946248)) (lf 9076653868811560468630) (lf 1135030266232520908) (lf 17249050873)) (node (lf 55528088969221) (lf 1597507) (lf 1062975421309026468) (lf 3309887))) (node (node (node (lf 84122371432583) (lf 136349643374616) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 13758931085) (lf 140203773452463)) (node (node (lf 3556974613) (lf 876611) (lf 3556974613) (lf 3556974613)) (lf 11879653521) (lf 14094467220) (lf 8255135803)) (node (lf 2214813717) (lf 9224227824150620029082) (lf 15101321431) (lf 3318163)) (node (lf 810742502202318980) (lf 15369609413) (lf 9076870067985174806694) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 1368103) (lf 12027736550504854511682) (lf 132506789404841)) (node (node (lf 84122371432581) (lf 12214255651) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 12147925139) (lf 16107724912) (lf 12147925139) (lf 12147925139)) (lf 1466419) (lf 52232641470487) (lf 17114816731)) (node (lf 6241624097) (lf 16980091067) (lf 14967070935) (lf 3227913))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (lf 100616656707719) (lf 15638077639) (lf 909419)) (node (node (lf 9731956871) (lf 117659019165736) (lf 9731956871) (lf 9731956871)) (lf 15906349229) (lf 14966972559) (lf 9445818464107210014928)) (node (node (lf 10256777044238822162438) (lf 125359358771296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 33538661720085) (lf 6376104027) (lf 69827243663455)) (node (lf 999903581619568790) (lf 17114325175) (lf 53332622835744) (lf 3277083))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (lf 26391030841380) (lf 876635) (lf 139104396091565)) (node (node (lf 114910844690577) (lf 126455917625396) (lf 114910844690577) (lf 114910844690577)) (lf 16040468655) (lf 132506252353743) (lf 2023603)) (node (node (lf 118209782145159) (lf 15772467302) (lf 118209782145159) (lf 118209782145159)) (lf 34638307581975) (lf 1810525) (lf 141304359002353)) (node (lf 15100813465) (lf 17248542881) (lf 59380406698052) (lf 3309867))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 5436448781) (lf 69826438291503)) (node (node (lf 14161191059) (lf 136351656640566) (lf 14161191059) (lf 14161191059)) (lf 11216124826914795126800) (lf 1761491) (lf 16577781943)) (node (node (lf 720660063086346376) (lf 16913465464) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341811) (lf 69825498701911) (lf 17249018097)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 60480052543558) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3342675) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 15503843527) (lf 136905372803301)) (node (node (lf 11342520453) (lf 15033172003) (lf 11342520453) (lf 11342520453)) (lf 4094009381) (lf 6375989319) (lf 62129856946225)) (node (node (lf 12147925125) (lf 2064579) (lf 12147925125) (lf 12147925125)) (lf 3959873587) (lf 51682885648406) (lf 141304224768237)) (node (lf 414348759649124364) (lf 16980091053) (lf 17114587351) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 127557309087940) (lf 1958123)) (node (node (lf 113811198713999) (lf 11275165736) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 10268893319) (lf 131956428636256) (lf 10268893319) (lf 10268893319)) (lf 32988905898004) (lf 8255168603) (lf 69827176546398)) (node (lf 1318945) (lf 12819325111) (lf 1013431976714698912) (lf 3309861))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 1794253) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 16174948557) (lf 1859795)) (node (node (lf 13745439023113) (lf 139653412798566) (lf 13745439023113) (lf 13745439023113)) (lf 34088551759894) (lf 15101305051) (lf 141304358969569)) (node (lf 417827) (lf 17248428193) (lf 130307766132933) (lf 3244337))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 483375) (lf 7315628109) (lf 140203907735783)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 11879702673) (lf 14430134419) (lf 140754200477928)) (node (lf 87971199090824) (lf 12819341499) (lf 12913153249393756520526) (lf 3162371)) (node (lf 99517145063557) (lf 1613893) (lf 131407277777063) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 15503777927) (lf 15638241449)) (node (node (lf 11342651529) (lf 1925155) (lf 11342651529) (lf 11342651529)) (lf 11879686309) (lf 14027448519) (lf 62129789829168)) (node (node (lf 47830433718291) (lf 125358687682646) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 135804653068487) (lf 141304224522429)) (node (lf 414364153214566412) (lf 69823216672815) (lf 53332690051153) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (lf 1035927981531660455) (lf 127557309087880) (lf 62129722662989)) (node (node (lf 927837190414786694) (lf 16912810024) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 53331750395921) (lf 1007667)) (node (node (lf 118207768879239) (lf 126459138850916) (lf 118207768879239) (lf 118207768879239)) (lf 103366241173668) (lf 14832853203) (lf 140204578824383)) (node (lf 53328528744465) (lf 140200551833775) (lf 1153045214430625952) (lf 3227943))) (node (node (node (lf 9597689991) (lf 9664552976) (lf 9597689991) (lf 9597689991)) (lf 128104984289445) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 26941189333009) (lf 15101206673) (lf 17114800375)) (node (node (lf 144128933447761928) (lf 16644923512) (lf 144128933447761928) (lf 144128933447761928)) (lf 1107989974220161174) (lf 16980386013) (lf 17249067233)) (node (lf 55528357437477) (lf 1153025970829394080) (lf 1062977070778040516) (lf 3227955))) (node (node (node (lf 22541666164741) (lf 10201423896) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 15906513101) (lf 140203907735727)) (node (node (lf 29138736029715) (lf 15302418532) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 14832672917) (lf 2056315)) (node (lf 14698111123) (lf 12819325083) (lf 15101321435) (lf 3252619)) (node (lf 125906229502117) (lf 1876165) (lf 8781695141208057757862) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 127008023044231) (lf 16712016041)) (node (node (lf 9887797121270329483268) (lf 98967321215016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 14966972615) (lf 132507192107185)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 1108003719927611542) (lf 1153060609606779068)) (node (lf 14966595735) (lf 1564859) (lf 53332622934096) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 745549) (lf 139104396091621)) (node (node (lf 44533509398541) (lf 13087703092) (lf 44533509398541) (lf 44533509398541)) (lf 4058562945784431820814) (lf 12396716465226540220432) (lf 67076786634802)) (node (node (lf 118209782145171) (lf 136354743648356) (lf 118209782145171) (lf 118209782145171)) (lf 103366241058964) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 1319057) (lf 12819341473) (lf 15504023779) (lf 3162411))) (node (node (node (lf 10134610055) (lf 16912613392) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 1679437) (lf 62129856897071)) (node (node (lf 3025491222364862709779) (lf 126456051843126) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695672361) (lf 1728595) (lf 17114783975)) (node (node (lf 17593863929864) (lf 17047576702) (lf 17593863929864) (lf 17593863929864)) (lf 1531963) (lf 1826911) (lf 141304224686305)) (node (lf 29140078338053) (lf 565315) (lf 1062977070777794724) (lf 3326271))) (node (node (node (lf 9731907719) (lf 16912678936) (lf 9731907719) (lf 9731907719)) (lf 1925295) (lf 15906611405) (lf 131407143362735)) (node (node (lf 29138736029701) (lf 1925187) (lf 29138736029701) (lf 29138736029701)) (lf 16174686377) (lf 120960373522580) (lf 13946306040904549089338)) (node (lf 4093911067) (lf 1548349) (lf 140202833862863) (lf 3326211)) (node (lf 1026919682631073957) (lf 15369543813) (lf 132506789404901) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 548869) (lf 548869)) (lf 30239724216359) (lf 12027664488512300269574) (lf 16712016103)) (node (node (lf 9731907717) (lf 548899) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 99516071190661) (lf 16643981379) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 47834326425623) (lf 17114816699)) (node (lf 6241296397) (lf 139100906021045) (lf 17114587355) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 14027382921) (lf 876643)) (node (node (lf 113809185431687) (lf 123156577386536) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 16040714383) (lf 9445818464107210014896)) (node (node (lf 10268893331) (lf 126458870415456) (lf 10268893331) (lf 10268893331)) (lf 32988906012708) (lf 6241869907) (lf 69827243663423)) (node (lf 999903581619568782) (lf 1564847) (lf 53332488618016) (lf 3178789))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (lf 22542538801160) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 123709085573265) (lf 2056419)) (node (node (lf 7896026202252887867526) (lf 131956831289446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34088551858214) (lf 6510321755) (lf 141304359002337)) (node (lf 15100813457) (lf 12685025441) (lf 59380406698020) (lf 3326251))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 6241755205) (lf 110621361578709332567834702)) (node (node (lf 10403111059) (lf 16912924726) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 1794259) (lf 16577650871)) (node (node (lf 87971199107220) (lf 139654620758136) (lf 87971199107220) (lf 87971199107220)) (lf 4228341787) (lf 69825498701903) (lf 17249018081)) (node (lf 99517413531813) (lf 1630403) (lf 60480052543526) (lf 3342661)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 13893165191) (lf 16175145189)) (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 7449731143) (lf 62129856716849)) (node (node (lf 810731505810817156) (lf 17046683715) (lf 810731505810817156) (lf 810731505810817156)) (lf 3691405331) (lf 47834259308566) (lf 141304224768221)) (node (lf 414364153214615572) (lf 139100905971885) (lf 17114587343) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 127005338427527) (lf 114362498449544) (lf 1925347)) (node (node (lf 11745222791) (lf 15771959336) (lf 11745222791) (lf 11745222791)) (lf 4228259887) (lf 53331750412305) (lf 9445818463007429755056)) (node (node (lf 12282175639) (lf 136354475212896) (lf 12282175639) (lf 12282175639)) (lf 103915996995749) (lf 6376087579) (lf 69827176546366)) (node (lf 2214797329) (lf 140200551866551) (lf 1153045214564941984) (lf 3326245))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 92919941079177) (lf 1925325) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 16912908340) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 14027432081) (lf 1859763)) (node (node (lf 18143619768329) (lf 16107044971) (lf 18143619768329) (lf 18143619768329)) (lf 105015642742935) (lf 139103322218715) (lf 17249067257)) (node (lf 811043) (lf 104466222547104) (lf 130307766132901) (lf 3260721))) (node (node (node (lf 22541129293831) (lf 123155503644696) (lf 22541129293831) (lf 22541129293831)) (lf 876591) (lf 3984911095072614285324) (lf 132507192058063)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686383) (lf 14698569875) (lf 17181909238)) (node (lf 1269787) (lf 12685107379) (lf 12913288357382577635406) (lf 3187075)) (node (lf 125906229469349) (lf 1459208065340948484) (lf 128108608413863) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 127008023109831) (lf 16712081641)) (node (node (lf 6198790635083801870468) (lf 16107044899) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 14966989007) (lf 62129789599792)) (node (node (lf 30238247673863) (lf 126458199326806) (lf 30238247673863) (lf 30238247673863)) (lf 12148170899) (lf 1108007568553951430) (lf 139104127525053)) (node (lf 10805797015) (lf 1432179320012849198) (lf 53332690051105) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 127557309071496) (lf 62129722662957)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 62127843418129) (lf 811091)) (node (node (lf 118209782161559) (lf 15301697636) (lf 118209782161559) (lf 118209782161559)) (lf 103366241173652) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 10805780625) (lf 17114325175) (lf 1859683) (lf 3260711))) (node (node (node (lf 10134560903) (lf 15771762704) (lf 10134560903) (lf 10134560903)) (lf 128104447385737) (lf 1794243) (lf 1957999)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 16174948497) (lf 16712130791)) (node (node (lf 17593863946260) (lf 2064491) (lf 17593863946260) (lf 17593863946260)) (lf 1107986125593821334) (lf 139103322218701) (lf 141304224751857)) (node (lf 29139809902597) (lf 140750240481440) (lf 1062977070778040484) (lf 3211583))) (node (node (node (lf 22541666230281) (lf 15771828248) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 14832738501) (lf 132507191861423)) (node (node (lf 3556941843) (lf 15435874371) (lf 3556941843) (lf 3556941843)) (lf 11879686289) (lf 14765670596) (lf 8523833435)) (node (lf 14698373275) (lf 12550824091) (lf 123710025162959) (lf 3260675)) (node (lf 125905692565637) (lf 1613957) (lf 9076843046387410583718) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 8486466157489704943750) (lf 9150666052579048063144)) (node (node (lf 112161729912964) (lf 100066832859176) (lf 112161729912964) (lf 112161729912964)) (lf 11611185293) (lf 16040714439) (lf 132507057856689)) (node (node (lf 47832446984199) (lf 136353804124246) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 1108007568553853078) (lf 1139548160517701820)) (node (lf 14966841495) (lf 17114325179) (lf 436900847076114464) (lf 3293463))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 876621) (lf 132507057823949)) (node (node (lf 44533509529617) (lf 117659824472116) (lf 44533509529617) (lf 44533509529617)) (lf 11879702695) (lf 15101206735) (lf 2056439)) (node (node (lf 12282159239) (lf 16913301604) (lf 12282159239) (lf 12282159239)) (lf 1499191) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 15100813457) (lf 17248542909) (lf 1053968771944571074) (lf 3195179))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 5436448837) (lf 69826572574799)) (node (node (lf 10134659219) (lf 12214689846) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 6107619411) (lf 17114783959)) (node (node (lf 88520954929301) (lf 136355548954736) (lf 88520954929301) (lf 88520954929301)) (lf 4228358203) (lf 53332690034775) (lf 17249050865)) (node (lf 55528894341157) (lf 581699) (lf 1892455) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 139648178307096) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 14832738445) (lf 140203773255855)) (node (node (lf 3556941829) (lf 1597547) (lf 3556941829) (lf 3556941829)) (lf 132503030800529) (lf 14765555860) (lf 17114833147)) (node (lf 6241345557) (lf 4094124085) (lf 15101321423) (lf 3350935)) (node (lf 1026915284316102788) (lf 1630279) (lf 15638257893) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 12027736546106338197510) (lf 136904835915945)) (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 3288702989) (lf 6376005711) (lf 1974385)) (node (node (lf 10268876933) (lf 16644595832) (lf 10268876933) (lf 10268876933)) (lf 3959857203) (lf 52232641372183) (lf 16846119099)) (node (lf 6241624085) (lf 12685058221) (lf 140202699579599) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 15637995657) (lf 1007723)) (node (node (lf 11745239183) (lf 125355600674856) (lf 11745239183) (lf 11745239183)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 15033262176) (lf 100615582834835) (lf 100615582834835)) (lf 32988906012692) (lf 8255152219) (lf 69827243532351)) (node (lf 999903581619536014) (lf 17114325167) (lf 123710025212065) (lf 3195173))) (node (node (node (lf 4764803079) (lf 9664225296) (lf 4764803079) (lf 4764803079)) (lf 26391030841352) (lf 1695949) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 132505178595473) (lf 2056403)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 34088551858198) (lf 6510321741) (lf 17249067261)) (node (lf 303139) (lf 17248526513) (lf 55531914428452) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876589) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 139650191573046) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 1728659) (lf 2039929)) (node (node (lf 84122707067016) (lf 17047715966) (lf 84122707067016) (lf 84122707067016)) (lf 8254906427) (lf 69825364451415) (lf 17248952545)) (node (lf 95119098552453) (lf 1728707) (lf 56631426072614) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 30239724199943) (lf 15503909063) (lf 132506789388457)) (node (node (lf 10268844169) (lf 15435874339) (lf 10268844169) (lf 10268844169)) (lf 7315365933) (lf 5302181903) (lf 62129722499121)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 92484965266054652776169490) (lf 51682885550102) (lf 141304224653533)) (node (lf 414364153214615564) (lf 1564735) (lf 9371954918371161194702) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 1044949476048404616) (lf 2056427)) (node (node (lf 13892706439) (lf 131952670539816) (lf 13892706439) (lf 13892706439)) (lf 7449485359) (lf 62127843434513) (lf 1007715)) (node (node (lf 14429659287) (lf 16913268832) (lf 14429659287) (lf 14429659287)) (lf 99517816152213) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 6509830169) (lf 17114325179) (lf 9445746397716005126304) (lf 3162407))) (node (node (node (lf 4765048839) (lf 125353990062096) (lf 4765048839) (lf 4765048839)) (lf 128104984289447) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 132506252353741) (lf 1728691)) (node (node (lf 18143619751945) (lf 16108052592) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 16980353243) (lf 141304358904033)) (node (lf 1351717) (lf 140750240579760) (lf 128108474179749) (lf 3309873))) (node (node (node (lf 22541666164743) (lf 125354526933016) (lf 22541666164743) (lf 22541666164743)) (lf 876603) (lf 14027432133) (lf 132507192058031)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 14832787605) (lf 16712122600)) (node (lf 1270064576834265106) (lf 12685107355) (lf 123710025195735) (lf 3195139)) (node (lf 125905424130181) (lf 1679557) (lf 9076870068535266394310) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (lf 88859811120685952419553314) (lf 118211393151111) (lf 136905372803241)) (node (node (lf 1155085) (lf 2064419) (lf 1155085) (lf 1155085)) (lf 11879686285) (lf 16040730831) (lf 62129655382064)) (node (node (lf 47830433718279) (lf 14362173526) (lf 47830433718279) (lf 47830433718279)) (lf 12550856883) (lf 999917328870719638) (lf 1153060609606910172)) (node (lf 12819112091) (lf 1432213954964701230) (lf 53332689952801) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 647245) (lf 13429734148749316948012)) (node (node (lf 26939175837705) (lf 100067638165556) (lf 26939175837705) (lf 26939175837705)) (lf 4228243471) (lf 62128917192721) (lf 811059)) (node (node (lf 12282159251) (lf 15772450916) (lf 12282159251) (lf 12282159251)) (lf 99517749035156) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 1319065) (lf 17114325167) (lf 6913040483) (lf 3309863))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 1925339) (lf 69826572574823)) (node (node (lf 5570207763) (lf 123157516910646) (lf 5570207763) (lf 5570207763)) (lf 62125695688721) (lf 132506252353681) (lf 16712130775)) (node (node (lf 13745371906056) (lf 2064619) (lf 13745371906056) (lf 13745371906056)) (lf 1107989974220062870) (lf 16980353229) (lf 141304224751841)) (node (lf 55528894308389) (lf 140750106263712) (lf 1044961022799544484) (lf 3277119))) (node (node (node (lf 9740061023700435124228) (lf 131951596797976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925293) (lf 15906480325) (lf 140203773452495)) (node (node (lf 1677893637) (lf 15436636262) (lf 1677893637) (lf 1677893637)) (lf 16174686381) (lf 14765670548) (lf 8523833403)) (node (lf 119859250946194) (lf 16845856923) (lf 140202833862871) (lf 3293443)) (node (lf 125906229436549) (lf 15369543813) (lf 9076870068535266164902) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 15637995717) (lf 1925227)) (node (node (lf 1216014783430656015) (lf 11274838056) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 15906218149) (lf 13893165199) (lf 141303419347153)) (node (node (lf 10256632912558071889926) (lf 16913186902) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1482805) (lf 9076798001593970114710) (lf 1153060608667254972)) (node (lf 855771900466610318) (lf 12819292335) (lf 53332622934048) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 9663963152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 745551) (lf 132507057823917)) (node (node (lf 2951623176328392572936) (lf 123157382692916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819243183) (lf 16174948559) (lf 2023651)) (node (node (lf 14429642887) (lf 139653278580836) (lf 14429642887) (lf 14429642887)) (lf 34638307680295) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 1843361) (lf 12819243169) (lf 1876069) (lf 3244331))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 6241787981) (lf 69826572574767)) (node (node (lf 10403094675) (lf 15772074038) (lf 10403094675) (lf 10403094675)) (lf 11215841098488869093392) (lf 5839151123) (lf 17114783927)) (node (node (lf 88520954912905) (lf 16913399920) (lf 88520954912905) (lf 88520954912905)) (lf 4094124083) (lf 69825498701915) (lf 17249050849)) (node (lf 55528894275589) (lf 680003) (lf 56631493189671) (lf 3178821))) (node (node (node (lf 10268778631) (lf 11274616867) (lf 10268778631) (lf 10268778631)) (lf 128655344124076) (lf 15906480269) (lf 9372026984762366017742)) (node (node (lf 99516071190675) (lf 1925315) (lf 99516071190675) (lf 99516071190675)) (lf 16174686353) (lf 1761367) (lf 16980599003)) (node (lf 4093911061) (lf 4094074925) (lf 17114603743) (lf 3178761)) (node (lf 1026919682362613892) (lf 56630687948871) (lf 128108608659625) (lf 3211601))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142237dc6270df5 0xd5a4b4c3ff0ac2 0xd4a1a7c34f0d86 0xe9c13f43578622) (w 0x1ac4397496b873a 0x25be3a985b292db 0x25c636e85870a29 0x9c41c982050689)) (q (w 0x1dcc3d287bf03c6 0x343b587710eda 0x1b0c36685f092e7 0x27405280c892eb) (w 0x1acc1a340a588b2 0x15f42b9845892ef 0x25ee35c850a92f3 0x25f638b86c709ed))) (q (q (w 0x1c5a4bfc305068d 0x1b7428c49818dfa 0x624c2c12f1307 0x14724c3c1250256) (w 0x102428bc5170d82 0xfd427c49898aea 0x1b1c4c6c10b1317 0x264607c8326931f)) (q (w 0x264e18c831702ed 0x26023dac82f0f69 0x265643e887b0e8e 0x265e3ac8765125d) (w 0x9fa4ccc1bf125d 0x5a24cdc39b074a 0x16dc2f1499d836e 0x1bf43a3871a933f)))) (q (q (q (w 0x268e08484f69343 0x259a4d2c1bf1259 0x1fca4d3c74d0eb2 0x1bf438d49a99076) (w 0x26b61c489a09357 0x6fc2bf87530b59 0x26c63a086e8935f 0x269c4b1874712c9)) (q (w 0x26d630d86f09367 0xd4a4dbc89d11c6 0x174a4dcc6df076a 0x184c2e949bb8c76) (w 0x26fe20785f4937b 0x146a4e0c6e506a5 0x1ac439549c3881e 0x271e1f784f4938b))) (q (q (w 0x14724e4c6fd0e31 0x147636e858b0822 0x26aa4e5c4110a2d 0x1e5c08f49cd8e8a) (w 0x274630a86f0939f 0x4824e9c6c30669 0xbc413f47978f2e 0xadc159834493ab)) (q (w 0xade1f784fc8567 0x16ca4ebc2fb07ad 0xc1419449d989a2 0x150c318871c93b7) (w 0x1b4c36b892093bb 0x2786084889a93bf 0x1bba4f1c55b0b41 0x279e30d89e58db2))))) (q (q (q (q (w 0x1e724f4c63b0e3d 0x1b2438c47798ef2 0x27ae08488ce8f3b 0x1fe24f6c1091191) (w 0x9c422287c31026 0x18ac339827e93df 0x1bb24f8c3830716 0x88c1aa49f38dae)) (q (w 0x27de36c86ec93eb 0x27e608183150669 0x1bba4fdc1030031 0xbec1e749fd8c36) (w 0x2806208801893ff 0xf52501c3890e35 0x1c6a502c1b70752 0x62c0c4854306f6))) (q (q (w 0x9c43be87c48313 0x281e27184f68f8b 0xd3a504c6df06a5 0xf3a505c3a10446) (w 0x28361c481e512d6 0x9fa507c6b70b8d 0xb941788a118e02 0x26162c589849427)) (q (w 0x1e7a3ccc8350f31 0xa4c13f479f8efa 0x241e4838018942b 0x168a50bc4110a35) (w 0x8741a74a198ac6 0xeb61d6827e9437 0x280250ec1c3117d 0x18c438f4a0187ca)))) (q (q (q (w 0x288637a872e943f 0x288e36086cf06a9 0x67a512c6ff0a81 0x6dc0b04a2781be) (w 0x1f0e3e182709453 0x16c2515c6d30dd9 0x1cc2516c1b90afe 0x14dc2d64a2f8cae)) (q (w 0x1824113825e9463 0x28d623b86a29467 0x28de32182f30d59 0x261e09788eb130d) (w 0x28e609881270031 0x28ee30c82fb04bd 0x28e64878a3911cd 0x27ea51ec3030691))) (q (q (w 0xc1419349fb8216 0x290629a86d0947f 0x10d22d0c1b10b41 0x5a2521c4a900d2) (w 0x138c28c4a45811e 0x292638686d0948f 0x175a525c1d70649 0x75c4378a4d87e6)) (q (w 0x3bc1954a4f839e 0x294e2b1850894a3 0xc141a24a5589b6 0x296637e873494af) (w 0x1dc252dc1ab0b45 0x343df8a5d906a 0x175c14f865094bf 0xe3413f4a618ba6)))))) (q (q (q (q (q (w 0x29960eb824294c7 0x1fd2531c38514c5 0x2976222800d14ba 0xc92533c1770351) (w 0x20d43fa4a69860a 0x29b6188833694d7 0x171a537c6470ba5 0x1df43bd4a7183ae)) (q (w 0x1df618a80ec8ef7 0xcd41d5829b04fd 0x29ce1888357066e 0x1caa53ac3170da1) (w 0x3940a24a778d12 0xe3c379872e94f3 0x29f618b827e94f7 0x1a94249864508b1))) (q (q (w 0xd2a53fc3e50d56 0xa643514a818232 0x1a8c3298a838d56 0x2a16382827e8ca7) (w 0xd22543c1190a1d 0x158c5434a89860a 0x2a2e07c815a950f 0x168a546c10f02b1)) (q (w 0x12a42d24a8f896e 0x1dcc3b8800c9523 0xb1415e83ce8ee3 0x2a4e03a81588ee7) (w 0xd4a54ac10f02a9 0xcca54bc22b14fa 0x88413f4a998622 0x297e52f82709537)))) (q (q (q (w 0xd123dfc7bf04e1 0x1abc2e14a9d8d6e 0x1fd63fa8444953f 0x257a550c38104fd) (w 0x56a551c7410e92 0xe419a4aa580d2 0x2aa614d8334954f 0x1752555c3030671)) (q (w 0x1acc3974aad8c92 0x1db43b5800c955f 0x1db60d7859e8ed7 0x1cda558c1190a19) (w 0x43c2874ab38746 0x2a163178a84956b 0x56255bc0751095 0x6ec1e64ab9822a))) (q (q (w 0x2af607781549577 0x1bf439b4abf821e 0x2b0e0dd884a9583 0x5da562c0fb02b5) (w 0x1ae41a44ac781be 0x175a564c1190a1a 0x156427d4acb87f6 0x2b3e1da873e959b)) (q (w 0x166a568c303064d 0xff455a4ad38ac6 0x2b562a185a4956b 0x167a56bc0f902a9) (w 0xc0c1a94ad98ac6 0x2b7607784fa95b7 0x2b7e45185631169 0x29e60d28a79034d))))) (q (q (q (q (w 0x1b42570c0df0341 0x14321bac37706ea 0x26a44074377821e 0x2b8e2b689a9888a) (w 0x5aa572c2c70165 0x4940bb4ae78126 0x2a82574c1a7034a 0x197c3954aa1870e)) (q (w 0x2bb603a884c95d7 0x13e2577c6d50dd1 0x4b41a94af189c6 0x2bd635b85c495e7) (w 0x11cc3524af78652 0x145445e4af98d56 0x2bf635a85e295f7 0xbac5504aff8a1a))) (q (q (w 0xcca580c3d507a2 0x1af436187190b9a 0x25aa581c6f10dda 0x2c161e883d705ea) (w 0x1c6436482930665 0x29c0664b078532 0x2c2e32b872a9613 0x2a62586c7650dd9)) (q (w 0x146a553c311154e 0x1b9409d8b0f89d6 0x2c4e271851a9623 0x5da58ac13b120d) (w 0x255c5504b1789ca 0x15fc39c4b198712 0x2c762db85e49637 0x1ffc3f0c83b0fc1)))) (q (q (q (w 0x2c8630886ee963f 0x9d418981fd0665 0x2c9624e86829647 0x27ea593c6b50bcd) (w 0x16ec2f849fb87ca 0xd4c16282349653 0x17a2595c6cf1446 0x2cbe32b8b2d8416)) (q (w 0x1792598c6571639 0xbb41ea4b338cae 0x2cde35785e2966b 0x16ca59cc109066d) (w 0x2cf62aa8b3b8992 0x25e259fc6310e31 0x266a4bcc8bb118e 0x2d061e883d705ee))) (q (q (w 0x16c25a1c5790b61 0x8d25a2c4c30aea 0xd441a982bd0262 0x19541fe85f8968f) (w 0x1cdc2f583509693 0x43c1aa4b4b8746 0x5925a7c203169b 0x13e25a8c169005a)) (q (w 0x2d4e083816b0062 0xf525aac1090669 0x2a844cd8b57857a 0xbd44cd4b59870e) (w 0xb3a5adc3d107ae 0x266c1758b5d814e 0x2d6c1c38aa116b2 0xe7c17b827e96b3))))))) (q (q (q (q (q (q (w 0x2d7e1e883d70732 0x14325b0c22b06a1 0x154c38d4b27964e 0xe6413f4b638ebe) (w 0x2d9e2a9871e96cb 0x2da636f83a306a1 0x1c625b5c3eb0b8d 0x1c644ab4b6d8c76)) (q (w 0x285615f8a1496df 0x28525b8c0590be9 0xf5c19a833b0626 0x2dd608484f896e7) (w 0xcda5bbc6cd0665 0x1dec0064b798d9a 0x2dee2b785168ef7 0xbb41ea82cb0d51))) (q (q (w 0x2dfe37085f496fb 0x2d5e1cf8b5706a1 0xf5c1ea839f1541 0x258416e885c9703) (w 0x2e1605180cc9707 0xcda1d6c3b30759 0xb241a84b8783ee 0x1bf41d987371713)) (q (w 0xb141aa4b8b8dbe 0x9fc5c6c31106ae 0x1a525c7c6bd0e02 0x1b8c5b04b918cae) (w 0x2e5637183569727 0x260a554caa9066d 0xe3c1a745778aee 0x195c34949838406)))) (q (q (q (w 0x2e6632a873e972f 0x179a5cdc2bd069d 0x1bcc38e4b9d8b6e 0x29ca5d0c631173f) (w 0xb7443b4a73971a 0x1b7c1ab4ba3907a 0x2a42534ba58746 0x2ea65428736974f)) (q (w 0x13e45d5c3f303f9 0xb744af4bad866e 0xb744274baf90b6 0x266c1ea4bb19272) (w 0x1841a84bb3837e 0x2ede2a984f6976b 0x2ee61c5838304fd 0x2eee5dc82c31581))) (q (q (w 0xf525dec6c90e6d 0x2d4a5cdc39f1736 0xe841a74b538d82 0x2f062e58716977f) (w 0x1cf439c86731509 0x111453587e29787 0xe1c17b83d694d7 0x2f1e36285d8978b)) (q (w 0xebc39c4bc98e2e 0x1c625e5ca8504fe 0xcd45b986c90c52 0x1cf25b9c38907a2) (w 0x7f239dc73b0d7a 0x2b9239ec035053a 0x18bc3844ae580ba 0x1a1631586848e13))))) (q (q (q (q (w 0x107233fc62b0cfd 0x18ac340441d87ca 0x16f61f485bc8d03 0x193a341c62b0d05) (w 0x18a4328464f8c52 0x2f3636c83568ca3 0x1bba5e7c6d70dd1 0x18ac5924bd18dae)) (q (w 0x18e63108638964b 0x85231bc6210c6d 0x72410d42158392 0x85e0e482168437) (w 0xc3a10cc1c90431 0xf7c270430f8396 0x10161ee840489c3 0x101a201c3dd0805))) (q (q (w 0x71c0f0440787ba 0xfb61ed83ec83c3 0x1992334c6230cd1 0x188c33346658c46) (w 0x16e631285b88ccf 0x282a0f1c1c703c5 0x4fc28e4a0b827a 0x28ce0408a328a3b)) (q (w 0x2c1a579c6d915e5 0x1b8c54b4b07871a 0x29fe13b8a7e952f 0x2caa5adc1bb16b5) (w 0xf1c5dd4b2b8d82 0x2d2e36f8b4a9777 0x2925acc1bb16b1 0x71c4b940a5802a)))) (q (q (q (w 0x1dde3bb800c92e7 0x323b7c76f0019 0x1eec138400d8eea 0x1eee3de82708eeb) (w 0xc3a138c7c104e1 0x1fc4222430f8fa6 0x1f063f984448f7b 0x11123e9c7f70889)) (q (w 0x1fec22247f18ff2 0x1fce40484e0888b 0x13823fbc80709c1 0x201427047f99016) (w 0x1fee40e85b889c3 0x16e2402c8190b71 0x205c2dc48079036 0x1bee41c86fa8b73))) (q (q (w 0x1e523c8c8370f21 0x20dc3d74795906e 0x1f9e41b87e68f5f 0x1dd2404c8371051) (w 0x20dc3de4775906e 0x138641b84e08f7b 0x1e9a2dcc8370b71 0x20ec41047a79076)) (q (w 0x1dbe41d876e9017 0x1f023ddc83b0f75 0x20ec40247c19076 0x1bee41d86fa900b) (w 0x1ea23c1c8350f05 0x20d43d947a9906a 0x1f8e41a87e28f67 0xc3a3f5c8350fd5)))))) (q (q (q (q (q (w 0x20bc3e6430f906a 0x36417800c8f9b 0x1f4a138c82f04e1 0x204c3c247d3905e) (w 0x1e36409878c8f0b 0x1dda3f6c8130fd9 0x204c3f847779026 0x1fce40987f28fe3)) (q (w 0x1eb23edc7dd0fb5 0x1f743dc47ad8fba 0x1e1e3ee87868f73 0x1f423c7c7dd0f1d) (w 0x23fc00c47d18fba 0x113e22780188fbb 0x621f3c3e70031 0x221c00c43e387c6))) (q (q (w 0x205e47e80189027 0x621ecc3d90031 0xfa400c43e587ca 0x1126224801887d3) (w 0x6222ac4550031 0x23cc00c48199142 0x207648580189037 0x62410c90f0031)) (q (w 0x23ac00c48299206 0x20d64698018905f 0x6241bc8f70031 0x23bc00c483990d2) (w 0x21a645d80189077 0x116200cc8490031 0x4422c4017802e 0x5600a84588023)))) (q (q (q (w 0x201a22cc1cd0ff5 0x7342dc47fb839a 0x20160e688048b73 0x2eea403ca97069d) (w 0x3c05248498772 0x221e35b8328814b 0x1722450c1d715ed 0x283c19248bb83ae)) (q (w 0xfd41f348d383ae 0x154c27b84fd09ce 0xc241838a5e91d7 0xcac19381d511df) (w 0x18341f9843491e7 0x5c48348f789a2 0x23f64a98011002a 0x17d247fcaf50649))) (q (q (w 0x242e11289038dc6 0x243e2b8857b0029 0x193c507c2a30e35 0x13f423b86c7152f) (w 0x25f62a9897d09ee 0x28cc12e82930401 0x282257bc2270c12 0x41c40c4a09875a)) (q (w 0x18642194bbb8202 0x119c4f74bd389a2 0x17142e386210512 0x232432b88c297ab) (w 0x2f660f5833697af 0xf8a54bca970e2d 0x2f6e27e89a309ce 0x2f7627a8477152d))))) (q (q (q (q (w 0x2f7e09881271031 0x9225f0c2250be1 0xf525f1c2dd00ea 0x21265dc8849074e) (w 0xf4417582f516c9 0xe7c1ea4b6587ae 0x2d945dc82eb17cb 0x2fa61f584fa97cf)) (q (w 0x1cb2424c84907a1 0x43c28d4beb8caa 0x2fbe01c833297db 0x9fc591cb230626) (w 0xf5c1e88b07057e 0xa7c3274bf196e6 0xccc5fac47b17e7 0x1af436187190e36))) (q (q (w 0x1c6c14c8a1097ef 0x83452f4a118e3e 0x1bf439c4bf9840e 0x2fc61c48bf097f7) (w 0xcd401c829f03f9 0x1c7c38d86c90666 0x73c101824297fb 0x2ffe1888a9906a2)) (q (w 0x2c8e1898b230669 0x300617a82eb04fd 0x1cf41248069019d 0x1dc2601c239039e) (w 0x82c2f24c058222 0x17e2603c5b70cae 0x74c3e14c09881e 0xe4c1a183910486)))) (q (q (q (w 0x28862af8a209817 0x303625584b10889 0x1a5c2b286330889 0x302c5108c0d0b46) (w 0x1bc088877b0eee 0x303e0ad815500e6 0x3032608c6f50a5d 0x1caa609ca210ef6)) (q (w 0x18cc3484c158dea 0x3066363851a982f 0x1a34606855f1829 0x1ca460b8444982b) (w 0x30542d185650abe 0x1f1260dc3910f8a 0x1a34606872d0dee 0x3dc0ad4c1d9442))) (q (q (w 0x2c72610c771183f 0x277434b4c238416 0xd0c12349dd8b4a 0x44452e4c2582b2) (w 0x19542ad8734984f 0x18c42a186930b3e 0x1b7437e89c90e36 0x17142da8c089853)) (q (w 0x195434582030476 0x1a5439485a29857 0x18843118692985b 0x7240e38242985f) (w 0x13ac09c80ec9863 0x211446f8c009867 0x30de0dd884e986b 0x1bc08887771815)))))))) (q (q (q (q (q (q (q (w 0x302e612815500e6 0x30e6091800d0f35 0x1b945ff4c3b8096 0x1fc4412863897ff) (w 0x30fe08a877a987b 0x3106039806f0ef5 0x1dec1858111068d 0x74c10482050f8a)) (q (w 0x310e124824703b2 0x444622c30d068d 0x311c6208c42988f 0x2ffe1d08bfe9883) (w 0xc440a083a106a5 0x6ac54a4c438dca 0x312e2af859e9893 0x2d3e1218b4f02a9))) (q (q (w 0x313636e858b17f5 0x287a627c6dd17f5 0x31462d286970a86 0x24342e186311391) (w 0x314e1ed83e111e2 0x31561d083a911cd 0x1c6462bc47b0c9d 0x316e2c088fc98b3)) (q (w 0x92262ec6b9068d 0x1c0438d4c5f80d2 0x318e05480ca98c3 0xf32632c0a3034d) (w 0xea46274c679802 0x31ae3a3858b18d3 0x3034625c5451895 0x303c078877b18db)))) (q (q (q (w 0xf8a607c06f00e6 0x1b0c18a8519027e 0x300c14981fc98df 0x167c2ad8c6f0672) (w 0x13dc27c854307ea 0x272601c4e30472 0x334216847905ea 0x20840518411018e)) (q (w 0x217460181030216 0x31be254807500d2 0xa0423cc4790139 0x90c4b980c7085a) (w 0xd0c1a080a30822 0x42c0aa881b0222 0x213c60180ef0206 0x12a46378391181e))) (q (q (w 0x1d4037807300d2 0x40c1f14c71984a 0x13dc27a898f0822 0x1af4386855b0a2a) (w 0x31c44ee8c510b46 0x300c42e470d89c6 0x3104601884e98a3 0x12a46288a21181a)) (q (w 0x304c6374c51896e 0x5540ad811500e6 0x304e6238c5101de 0x824628c0730ef5) (w 0x30f414682430492 0x151c24884451882 0x1a542d285a30a8a 0x1c346238c130d2e))))) (q (q (q (q (w 0x30dc607885c8e1b 0x1722609c4b70376 0x304c6124c6f87da 0x30346208c369827) (w 0x2172638c4b71442 0x12dc6098c710376 0x4540888c509827 0x1114077815502b6)) (q (w 0x15142a38491066a 0x27742d285a30d92 0x1c363868c130d2a 0x91c07880f71875) (w 0x1872609c15b02b2 0x104428d84330dc2 0x1a40aa8835021e 0x304c07781030216))) (q (q (w 0x138c34382391806 0x31461f585c89877 0x30ee5ff8c3b1089 0x170c2e281d907d9) (w 0x12a425b8c3a98e3 0x145261dc1af0e1a 0x195c46d8c73881e 0x156c2718bff0ada)) (q (w 0x3bc5a74c758922 0x2d3e54c8335039e 0x148c3e9881118e9 0x1a5435e846b0922) (w 0x27742d285a30d2e 0x6ec5ff884498eb 0x1b941888b4e97ff 0x12dc5ff8c3a969f)))) (q (q (q (w 0x30bc618870d18ea 0x1d1c614470d835e 0x552386c1af0e1a 0x179a5ffc11101e2) (w 0x30ee2db8c298416 0x103c63acbed02a9 0x300c47a80ef0dc2 0x12dc34488470bc6)) (q (w 0xf741f084e30952 0x145420788f498ef 0x1a5435e855b0cae 0x31da63cc9dd0b46) (w 0x103c28a851b0336 0x1a242f188f50dc2 0xf741f084e318f2 0x314c3a3890c98ef))) (q (q (w 0xf8447885c318ee 0x42c1ec4c5387b6 0x43c50b4c778206 0x6bc629870c98f3) (w 0x11146128c408e1b 0x12ac2588c4b181e 0x244c4748c2f1862 0x148c6208444981f)) (q (w 0x1a54616846b0922 0x30c42d285a30d2e 0x6bc4908c0f185e 0x1cea607c91311d2) (w 0x19542ad8c258752 0x18c42a186930b3e 0x1d1c37e89c90e36 0x10d2607c1af181e)))))) (q (q (q (q (q (w 0x1c7430e84a909e6 0xd5435e86e313ba 0x5541018069021e 0x3bc1218249053e) (w 0xcd40e7803903fa 0x6bc34382391532 0x1c3460788d50622 0x2776206842c8e1b)) (q (w 0x25c2607c47b0e35 0x153c47e4c2d8812 0x1bf44e4871b08f6 0x314e2ab89c69883) (w 0x23f263dc10b09ed 0x146463ec5890b06 0x138c62986e50282 0x3206078877698ff))) (q (q (w 0x16dc641c6570bc5 0x1c361c4870c990b 0x2e863488ba10e55 0xd22643c6b30689) (w 0x544104c898412 0xf4a645c95b0022 0x1d1c5fd4c8d8e8e 0x162c4a586dd191f)) (q (w 0xff42078c3b1296 0x32461d483d29877 0x324e3ed86f70729 0xf3264acc4311b1) (w 0x32344734c978742 0x2112646cc9718aa 0x223264cc1bb1886 0x326e0e381cd0b8a)))) (q (q (q (w 0x31ba602c1151809 0xf32637c0730482 0x1cb464ec38f05a2 0x2aac1b44c9f8d16) (w 0x3bc0c3817d039e 0x30ac637815b048a 0x195c39488db0dc2 0x1f1437b8c9f0d22)) (q (w 0x151c3fa84450fc6 0xb541688c95192e 0x15942d2852305b6 0xb4464b88830b46) (w 0x63c07b809a82fb 0xd943958593031a 0x1f1460e86f706ba 0x1a3c60a8c9b0f1e))) (q (q (w 0xb740be84b10d1a 0x2a620bec2db05aa 0x24d45ea818d839e 0x9bc221862511ba) (w 0xb540be84411122 0x23440c685c682fb 0x5f41ed83e111e2 0x1f120bec2d1191a)) (q (w 0x305460e872b06ce 0x30820c6c5a30d1a 0xc2c1a2823f0412 0x151c22287f50f8a) (w 0x42c20883e286cb 0x13dc28a84f50206 0x156c2d2854309c6 0x9042e443698b46))))) (q (q (q (q (w 0x13d407783eb02b6 0x1a4432b893309ee 0x1af4370871d0c62 0x16942a1836909c6) (w 0x30741c887c486d3 0x30fc0ac478f982a 0x2ffc12081d90fca 0x189449a8bd518e2)) (q (w 0x326c3c7826f0886 0xda425584b10d1e 0x5621b4c2db05aa 0x904370840f17da) (w 0x23c464285c711ea 0xda41ee83db07c2 0x43c4e5436989c6 0x40c085815507c6))) (q (q (w 0x156c27b84f501de 0x138c2d285a30a86 0x103c1d4894a9557 0x2fb627185151876) (w 0x103c3404c159846 0x2fec1d38515185a 0x305449f874714b2 0x3bc63a4c1589c6)) (q (w 0x308c4a584f7081e 0x167c2a189a1127e 0x30562718c150ab6 0x1b8449f8c231295) (w 0x1a3460acc150dba 0x5f41b48aab9556 0x2afc28c417d8d0e 0x168c2a1855b09ee)))) (q (q (q (w 0x169260ec4e30b4a 0x2ffc3c78c1b06ca 0x312c2b28c9711aa 0xb6c16a82d1031a) (w 0x63648b88e91112 0x63449087471921 0x1c34168817d1226 0xb7464c417d835e)) (q (w 0x2aaa1b2c369031b 0x2b0c1b2818d0d0e 0x1c3416e81af02fa 0x4fc4e5417d8712) (w 0x56407b8c3e831b 0x1f5a1b2c15b17fe 0xda61ae839704e2 0xff4207899f1291))) (q (q (w 0x239460389488e1b 0x1b7437286e112ce 0x2aae07784f68f1f 0x285a60dc38f07a5) (w 0x8f42e24a17827e 0x1a240ac85b70bce 0x103c386810f1292 0x1e3c28a851907fa)) (q (w 0x55463c881c8e1b 0x13dc07781030216 0x1c342ad859f0a86 0x24f43c781af183a) (w 0xc2c35d470d89c6 0x30862c485168f1f 0x30ae09f8411002a 0x5f448f817d0e19))))))) (q (q (q (q (q (q (w 0x1c361d4873e82fb 0x179261dc0ef09f1 0x241a61fc65b040e 0x2c52637c139027e) (w 0xabc3964b158286 0xabc3984c75855a 0x1d1c4e44c79855a 0x2fae3798bea993f)) (q (w 0xb8a650c6550d51 0x313a651c26704da 0x1d7464f864312d6 0x329e077815a994b) (w 0x1bc0ac804b0489 0x18dc40587c89953 0x32ae144846105c6 0x18da656c1410a35))) (q (q (w 0x1184657c7bd103e 0x912658c6210512 0x18846574cb380e6 0x32d64cd83d2995f) (w 0xa246574cb78c86 0xaac6438c749973 0x1d446484c87855a 0x16dc333872a9977)) (q (w 0xa0c5ea8cbd8d5e 0x1f2441582e304ca 0x1dd43e34cbf8f82 0x9c2e44cc185c6) (w 0x1c645f586a89987 0xf4c1c7899b0c86 0x2fae46f88e10eba 0x12ec662c7bd0ff9)))) (q (q (q (w 0x33264a68901198f 0x3304665c3910689 0x172435b82830476 0x3324666c45d0b86) (w 0xf846384cc9929a 0x12ec3ff87e10f82 0x1adc11d8344999f 0x328a668c5c30b92)) (q (w 0x12ec66788030fa2 0xf4c1c78cd108ba 0x32ac64d8cc90eba 0x12a41688beb190e) (w 0x33266668cce9947 0x321c41f88531956 0x310c6518c990376 0x1b8463948538712))) (q (q (w 0x121c2af885298e7 0x328e144863690a7 0x2fb260ac3891829 0x305465d894b0dc2) (w 0x328c63885b70cca 0x1ff43f0880b1012 0xe2464684bb0ffe 0x1f34171466585a2)) (q (w 0x33444088283055a 0x1174230856d0b92 0xb4464686650876 0x19961c484870ab6) (w 0x21743e6c75d18d1 0x156c33281bb10ae 0x5c1f1466590a6 0x145c2a784110812))))) (q (q (q (q (w 0x263462984f709f2 0x332a3fec8df09c6 0x171c3ba823b0616 0x22141ed83e1103e) (w 0x20463108caf0c6e 0x9c1f6877b0fc9 0x76452e485387b6 0x170c2e4862507c2)) (q (w 0x4544088c9b10a6 0xc4419a481181a6 0x20462af881094bb 0x209c486889906c9) (w 0xe243188637193e 0x2b8c296818e97db 0x334431283e106d2 0x2fb464d88530b86))) (q (q (w 0x29743fe81151022 0x564077810f01a6 0xb6416984b302b6 0xe2433280750176) (w 0x16942cf84870ab6 0xb4e1d88b5c8177 0x2fea332c74314b1 0x50452347fd876a)) (q (w 0x43c5234ae38dca 0x56411f834896bb 0x3056013815a97db 0x15b63b7880f0ad9) (w 0x2ee0d7817d0175 0x2fae1c48c9917d5 0x239c46f8ca511c1 0x18943cf844498d3)))) (q (q (q (w 0x323665485c50246 0x1efa652c6250b89 0x562187c363061e 0xb64259815b1022) (w 0x157c2438cc900ea 0x310c47282d9990e 0x157c658889712aa 0x2f0a408c909090e)) (q (w 0x1d441d183cf070e 0x8fc35b85e69993 0x103c0ac8bed1292 0x291c28a810f07fa) (w 0xb4466488e509c6 0x4ec40e4ccb8dba 0x291c4c68ccd8286 0x332c4b34ccf89c6))) (q (q (w 0x156c05d895f1022 0x5f40d785a50b3e 0xab4155834a8177 0x332e15683449023) (w 0x334633385b70d75 0x334e0e481c70489 0x12ea65dc1bb1975 0x170435d4b1f963e)) (q (w 0x335636e8a468b83 0x2fb266bc04d0bcd 0x1f24185876f022a 0x171266cc2e31982) (w 0x2c6419d4cdb8b6e 0x122c24885e299bb 0x33863f283ec99bf 0x1dea60ac0731829)))))) (q (q (q (q (q (w 0x7640ad815901a6 0xe2452e4ce38482 0x339e01c81fc99cb 0x171266bc04b19ad) (w 0x204412086b71956 0xfb2674c15917da 0x11846514ceb88ba 0x1f9467585c919db)) (q (w 0x33be3b8877b1046 0x32d2678c58b12cd 0x32d64ad885d0376 0x33ce1348cab1935) (w 0x252c300840f16fd 0x19ac3554b7f92c2 0x33de2db85c299eb 0x32ca661c1d91985))) (q (q (w 0x207c413876b19c6 0x33e61c489c89967 0x255467dc3891531 0x56c0778cdc99fb) (w 0x33ec5d2896699ff 0x10fc21d84ba9a03 0x5400b88349a07 0x14c423d85870022)) (q (w 0xe244d089c918d2 0x341647288e711be 0x2382683c3a3079d 0x1f02684c8e50eba) (w 0xaa417187c90a8e 0xa0c1208cfd19fe 0x11ac6574d0b839e 0x2f565ea85c504ca)))) (q (q (q (w 0x3436232846b0b91 0x343e3fa80f10ee1 0x994688c3950e59 0x20c463a82e30cce) (w 0x1fc435787d70fa2 0x171431287d3088a 0x342c6868cb919b6 0x342e2b285230b2a)) (q (w 0x344e484875d1201 0x12405fc185017d 0x12606981d91872 0x1246868cb91919) (w 0x5640ad8cd301a6 0x148c2b28d0b00ea 0x1382024c5950b26 0x33420c2c52501ae))) (q (q (w 0x1cbc395830f0912 0x1bdc0698809030a 0x33040ac815b0f8e 0xa0c1208cfd05c6) (w 0x61663c831f039e 0x199c41587e119d5 0x1abc60a872b0912 0x61466d85c50b92)) (q (w 0x168c63c8cab19e6 0x1b945c68cfe830b 0xc3e03a8159021e 0x288439786af17a9) (w 0x9141018359071e 0x334c087830f039e 0x61403a84ad02b2 0x12463c81af0b46))))) (q (q (q (q (w 0x2ec68486e50622 0x1dba3f0c17d1a26 0x5643e481150222 0xa0c12081d905c6) (w 0x309c5f642e3838e 0x172435b8625182a 0x343465c8c9b0b8a 0x28405f4b8d9952)) (q (w 0x454088876f0f26 0x764171815902b6 0x15945c681c70482 0x2862ca85930a46) (w 0x1cac41684890ccd 0x4443578c150ee2 0x336c2e285c91952 0x32ac67982e319d2))) (q (q (w 0x32f463840bf990e 0x32cc3f2883319da 0xb8e22f823b19c6 0x9145c683431441) (w 0x45408882e385c6 0x1d4256815919a6 0x2840d785a3017e 0x5f468987e1190e)) (q (w 0x190c4cd46678176 0x326465b871e8f27 0x239446f88e10712 0x1f862a182d10092) (w 0x32a2050cc870141 0x330c19c8c39039e 0x3bc06986310d92 0x5640ad871f0e36)))) (q (q (q (w 0x239444180750712 0x150c05080490fc2 0x12242a28cbe8093 0xe2438d86f30e56) (w 0x2fc0c288e511ba 0x117c63c854319e6 0x1b2438d40a18b46 0x6161c480bf8672)) (q (w 0x56c077830f11ca 0x330c677430f80ea 0x207c3ca81228fc3 0x73c65487e119da) (w 0x34c6698543061e 0xc3e03a815902b6 0x34c187811505c5 0x12b40ac815b19a6))) (q (q (w 0x31e42d180a100ea 0x199c05d817d0092 0xe2450f4049835e 0xf8448480a18b86) (w 0x150c333804907b6 0x1f1441340498176 0x1caa171c6211946 0x1cba187c6270c46)) (q (w 0x26b44ac44ad8dee 0x1d744b0466792aa 0x1d444b347958e8e 0x34123f0c79512be) (w 0x111240fc7e11a02 0x4543bd85450a8e 0x207a416c1590222 0x19ac39d481f951a))))))))) (q (q (q (q (q (q (q (q (w 0x257c4b3894919e2 0x1cec32a8c22971b 0x259c67883a9171a 0x207c0ad80ef030a) (w 0x1f842a181cf0482 0x2f560778a06903f 0x309e2a18c1582aa 0xc443728c5506a5)) (q (w 0x309c3f08d05021e 0xc3442985c6984f 0x32a45f681550d6e 0x214c2e44c719a1a) (w 0x32a43b888231946 0x56c63881111a1a 0x3362411c15b01ee 0xd14156839704ca))) (q (q (w 0x1f5c65185c50d6e 0x1d411f800d1966 0x31c4088882300e6 0x207c6138ca91a1a) (w 0x1242a18667035e 0x2262132c17d0176 0x2432333c897135a 0x199c1328909135a)) (q (w 0x12602480bb0a86 0x335a05dc40f0bdd 0x135421742658b6e 0x207e31887168ccf) (w 0x168c411c4890e55 0x18846524c278aca 0x31e601e83e298e3 0x13dc20881031035)))) (q (q (q (w 0x3236271851b131a 0x1c7c64cc64303f9 0x33ec672875d0072 0x150c11c88d90712) (w 0x329603983649947 0x4543fa84450ee2 0x151c60a8bff184e 0x1c6c49f86f30a8a)) (q (w 0x328c1c4875d1342 0x150c478888d126a 0x2ae60378ab89947 0x24e40d78ca31279) (w 0x912651c17d0092 0x32943bd4ca9804a 0x44455c88f1111a 0x1adc3948344994b))) (q (q (w 0x82c20285e70bd2 0x1b74370893f1266 0x43c65287ef148e 0x3296243855b1572) (w 0x20040c78d0302dd 0x1dc414382850f42 0xc3403980751982 0x20445f681590616)) (q (w 0x2ae42cf85a5194a 0x3254478888d126a 0x5c00a881a850f 0x6bc14348118022) (w 0x126024817d1946 0xa1e0ec80730491 0x2b8a5f6c6e5199d 0x8f41a44c958b16))))) (q (q (q (q (w 0x32ce37283569947 0x20d432186ff0149 0x40c629871f0e36 0x135427183890216) (w 0x21144728a0705fe 0x32cc46f88e11a12 0x32e6085881c996f 0x1d465b810f1829)) (q (w 0x80c1234cb780d2 0x1b94546831106b2 0x32f66538a5c951b 0x32dc1cf8b19169d) (w 0xe7c58c8cbc997f 0x2a362a18cbf151a 0x9fc60983a5196d 0x1c7c38d86430e02))) (q (q (w 0x238468488e50712 0x2a3444188d111be 0x2a362a1804902fa 0x135417f81bb1709) (w 0x2e164af885b1972 0x12ec24d8c271915 0x1bfc60e851b148e 0x304e27186bd0de6)) (q (w 0x170c3fa86af184d 0x1e543ae8631129a 0x2004609871b0e3a 0x268427184f507de) (w 0x5540878103170a 0x2e123caca0701de 0x281c08187950712 0x1dc43b587df07da)))) (q (q (q (w 0x242468980a08f2b 0x1e52050c3db07c2 0x28455c806900ea 0x2845ea815a8143) (w 0xa1c2a2854717fe 0x1240be8a8d1862 0x1cba050c1af0a86 0x156c28b4795871e)) (q (w 0x239a546c10f1003 0x1dbc2af811119aa 0x2e16087855b0f82 0x2002609c1cf0b91) (w 0x2112400c10f07fa 0x258260ec8e105fe 0x2c7a65bc85d05fe 0x2e3258fcceb08ba))) (q (q (w 0x16dc1018b7f189e 0x1aec1a4838f0b6a 0x1f8406a8d05068e 0x157c294852b02aa) (w 0x156c3b787c1170a 0x35624384bb0ffe 0x52c0888c0b0ad9 0x1adc11e8349068a)) (q (w 0x10ec23085c30b92 0x2c7c0378c3101aa 0x356143848700ea 0x15b631086250b85) (w 0x211463482ff17d5 0x12a406a88e511c2 0x1d458f856d0ab6 0x16d65a78287090e)))))) (q (q (q (q (q (w 0x74c3ff880b0c6d 0x10e42e185c70976 0x35447244bb87c2 0x12ec2da838917da) (w 0xa1c03a8b1f0ada 0x1cb206ac4870ab6 0x1b0c52344bb8dee 0x3bc0ac810f0672)) (q (w 0x15b612481cf02b6 0x291c10586e11291 0x15b41c48bed11ca 0x3540ac8247021e) (w 0x5f42d2859f0ab6 0x63a050c0a10092 0x11d42ac40d582de 0x190c4e4418f89f2))) (q (q (w 0x6bc050456d871a 0x30540878c8c8143 0x17263a189aa8b6b 0x16d2405c01707c9) (w 0x24e43ae871b0d7a 0x30dc60145b58712 0x5640778075109e 0x2d3c46c8ca502aa)) (q (w 0x150c2d2859f0952 0x16d649e83890b6a 0x16d24d5c7eb0fe9 0x5f402480a1035e) (w 0xf4c3c986ac8093 0x19bc11585f08143 0x1e4e61189148b6b 0xeb432a866b11aa)))) (q (q (q (w 0x1d0c48c8bfb14b2 0x2d3e3a1856c963f 0xe8c66482f71785 0x1e4a5bfc7510dbe) (w 0x2c7c39d86db0caa 0x4400a882e8f27 0x163458fc919002e 0x1e4c46a4b858a62)) (q (w 0x1d442b6896b16fe 0x327c23d8b851232 0x246c48f8389135a 0xe7c1e747939226) (w 0x56c661882c970b 0x2740198184905b 0x12fc05580c90e7a 0x20b403480751096))) (q (q (w 0x309c1768b8511aa 0x1c0437f8b1f04fe 0x18c432086430de6 0x8e42a1871f0e36) (w 0x245c47488891232 0x6163ae83891226 0x2352416c3a1079d 0xb44658882d05b2)) (q (w 0xe2448b88e91112 0x157c2d284870eba 0x246c48f81850b3e 0xb663c989211226) (w 0x33ec4168b0719cd 0x2fae1c48b8d99ca 0xff42f68b9d1229 0xb3c35584a70406))))) (q (q (q (q (w 0x9fc4cd86750162 0x190c38086ff163e 0x246438f871b0c82 0x19b45414bed8eba) (w 0xf4c48a899b0c02 0x212c2e181bb0b6e 0x1fd423084b308ba 0x153c58f8bff0ee2)) (q (w 0x222448c8bed0aae 0x1d741c4891711d2 0x167c243855b1236 0x2ae414385a50952) (w 0x12cc1b284449507 0x2a0c17f884b00ea 0x245c47488891236 0x23542d2859f090e))) (q (q (w 0x167c2af82d917d6 0x248448f875d030a 0x5f448d82390f26 0x1260d780491226) (w 0xc540818aa91759 0x50c28d417d931a 0x10b20c2c6e50822 0x80c12242d987de)) (q (w 0x118e231818a86cb 0x1e4e6378c7d0a2d 0x2a0e3a8896b1785 0xbdc176896b1751) (w 0x1b1c27a4ba98ea2 0x2f0e2db85c6975b 0xf4a5f5c55711f9 0x2ffe17f8bed8376)))) (q (q (q (w 0xbfc26a81bb0141 0x138c63940a18eba 0x180420784329807 0x12fc26588fc9817) (w 0x31a62288558982b 0x331a637c7010e31 0x1c62639c5450a8e 0x323613f8a630c86)) (q (w 0x31e2652c5430b3d 0x157c3f84cb1802a 0x157c3fa4cbd8aca 0x5c6454cbf8aca) (w 0x1d044e44c8b92b6 0x333e33486929993 0x2a82668c55b0b45 0x2d6c5ac8b010596))) (q (q (w 0xbb413f4b018376 0x15b44b54b5985ee 0x335665f872a8adb 0x202a66cc1cf17c5) (w 0x20a2405c4090822 0x338e4a78017002a 0x2632673c45d0b85 0x162428a4ce989c6)) (q (w 0xfbc4054ced8812 0x13e4523851b0a76 0xc54081813901da 0x20d2677cce909c6) (w 0x138c6748cef142e 0xb241184cef91be 0x16f2678c5f50bde 0xc421545bd8c5a))))))) (q (q (q (q (q (q (w 0x40c27c4cf38866 0x2fbe5f7833499fb 0xf9267fc20b0485 0x138c208841f19fa) (w 0xb2c3404d0199d2 0x313e6278a591a07 0x10b2607cc0f1991 0xdec59f4cc980aa)) (q (w 0x341650b8828967f 0x1a4a384c5350e11 0x342e2e28b1d0476 0x12436b8c4319dd) (w 0x343609f882099df 0x8e4680817d0a36 0x341268acce909c6 0x33a4271823902fa))) (q (q (w 0x206c60388369a0b 0x285c680851b0272 0x138c6748d151a0a 0x1814376874d0ec6) (w 0x12467786d70dde 0x19042ab898099df 0x341605380ca9a03 0x2d8268ac3eb1785)) (q (w 0x1d243744b618762 0x13cc19c47498da6 0x185437880489a2f 0xcca68cc0490ec6) (w 0x1b0c38c8bef1932 0x195c6854c998d7a 0x125c3414d0b8b6e 0xe245fb86ec9a37)))) (q (q (q (w 0x33bc68c891f0eb2 0x337c2d14cef8092 0x3466027840499bf 0x301468ec2130691) (w 0x347e3e187bf0eee 0x348624484850bc5 0xf842e14cdf99be 0xc0c35d4d2387b6)) (q (w 0x33401580ca9a4b 0x34a610e83509a4f 0x1bc2695c28d03c1 0x13ea696c6150ec6) (w 0xac04e4d2f8ba2 0xd3a015c0cb019a 0x33a698c203021e 0x34d60478d33813a))) (q (q (w 0x15f469bc4bd0b61 0x34ee3ab86ec9a73 0x27269ec10102c9 0x33414b803308fa) (w 0x126c20e4033818e 0x224082816a88fb 0x35062a984fc9a7f 0xf426a1c63b0e2d)) (q (w 0x4b41d08b9b1772 0xe8c36f88489a8b 0x2ee45ac8be49093 0x2dd25afcb5f0706) (w 0x19ac5d44d478d9e 0xdbc0bb4ba98db6 0x2dc602b8b709a93 0x59a515c74d1455))))) (q (q (q (q (w 0x35361aa8d4b80ae 0x327a6a7c6310b85 0x19cc5dc83cf0d36 0x8a41a7469b9582) (w 0x354e3a388489aa3 0x2d7a6aac7471581 0x20c0b54b5f8eba 0x355e3ac86ec8107)) (q (w 0x288e09a8a230a35 0xf9a6acc4b70d2d 0x12dc2d24d5b80fe 0x357e09581689abb) (w 0x6326b0c079036a 0x25ac1e84d638ab6 0x32645fb4d65978a 0xf42e781fc9933))) (q (q (w 0x59402a816a9acf 0x2eae1fa8baa9ad3 0x7f26b5c4a9085d 0x27ba6b6c3371552) (w 0x1cbc246865f0dee 0x13ea6b7c5090e62 0x16ec2ea4d7189ca 0x2e261658b889ae7)) (q (w 0x35d609b813d1031 0x20626bbcbab09f9 0x2f326bcc10b0206 0x35ee18886d9176a) (w 0x2e2c2f584a10d01 0xe8c6aa869b17f6 0x2da26becb690dbe 0x35fe1158679177a)))) (q (q (q (w 0x1a4a6c0c0610469 0x18440c4d8385a2 0x36161a9835101ba 0x1caa6c3c75913e5) (w 0xa641e74d898cba 0x363630286ee9b17 0x2fea6c7c4e309e9 0x17ac11a4d918da6)) (q (w 0x364e5548d668bd7 0x312633c1bb18cd 0x17ac5b44d95806a 0x1ce439d86c91712) (w 0x17ae36c874d0dd6 0xcda6cbc3f309e9 0x12a434a4d999aee 0x2f9e0e28be69b37))) (q (q (w 0xd52589c1431625 0x33244c44d9d827a 0x13cc2a88015097a 0xd12664c4110a96) (w 0x2ac26cfc1c90396 0x24226d0c3df07ba 0x16ec3684da38ebe 0x13d401d84f69b4b)) (q (w 0x36a60d785a49b4f 0xcec19a831518f1 0x36b60d78ad69b57 0xf626d7cda111d1) (w 0xc1435d4db181be 0x16b26d9c3e107be 0x19cc39d4db58372 0x1cec16681a69b6f)))))) (q (q (q (q (q (w 0x36c60838db09b73 0x13da6ddca531219 0x36f629b853d1b62 0x13d406f803b0219) (w 0xc7c29b853d09ee 0x31dc27b4dbd9b7a 0x36f445c85370a7a 0x18ec2e188f09b7b)) (q (w 0x36fe1f083db0c62 0x1c5a6e0cd2311e1 0x14dc29f875b1b7e 0x1d6c26b85ae9b87) (w 0xf7c1ee837689af 0x371620585ee86ef 0x5da6e3c6db0cee 0x1cd26e4c313062a))) (q (q (w 0x294a6e5c6db0cd6 0x1e3a6e6c3df07ba 0x138c4c2436186c2 0x261637080ba8f1f) (w 0x373e1ef83dd0a19 0x1cea125c24b0be1 0x441ec4dd18af6 0x37562618dd3802e)) (q (w 0x3946ebc1b702c9 0x6dc1bb81649bb3 0x4bc5a84ddb9b62 0xf640db8ddb11d2) (w 0x29c26d8cdb11bb2 0x13e26ecc3e107b6 0xa7c0fc4ddb87e6 0x377e0db816a9bbb)))) (q (q (q (w 0x270a6f0c09302cd 0xf7461449c38dc2 0x12546e94de387c2 0x16cc2d684fd08de) (w 0x37526f2c8fb0386 0x7b419d4dd5899e 0x36f46e483389bcf 0xf6c2e34dc98712)) (q (w 0x37a647881cf07c2 0x1b8420785fd19e1 0x23a46f188f50b76 0x37a46f3889f1b42) (w 0x36c443383891b92 0x270c47a4dc991a2 0x37266e489089bcf 0x37226f4c57f0e75))) (q (q (w 0x163439d4dc998ee 0x193a6f6c6711bd7 0x1c6c38c85571b7e 0x32140878de69bdf) (w 0x23b448681af02aa 0x37bc3af87471a26 0x23a427188f107ba 0x6bc0c54de79b42)) (q (w 0x1d7c2a1809711da 0x1c6438e82f1054e 0x24244ed81cf1bce 0x1bcc07c8a3f06f6) (w 0x227c1ef83050d76 0xf842e186311bb2 0x219c0b688f107b6 0x372445c88d11b62))))) (q (q (q (q (w 0xa9e55888e8812f 0x192437e838b0e31 0x379c4b58c4c9bcf 0x13da626c8fb0e8e) (w 0x1c6c1b7817701be 0x37be6d088e909c6 0xf841ef86f30d75 0x8f43d481e29be3)) (q (w 0x1c9c04d8a570f16 0x167c2d2837f0172 0x1aec0ad83270312 0x154c47681af13b6) (w 0x141ef8def0a86 0x16fc0b6843907c2 0x36844748c4d121a 0x6261828df101f2))) (q (q (w 0x270c21ccc8311e9 0x23b40d78155021e 0x3e40c4875f1a26 0x243427183e107ba) (w 0x24246d088e9189a 0x36f46e488b9012e 0x25e4688db110ce 0x10e20c4c3051321)) (q (w 0x23a42bc85190dc2 0x10e61f083dd1b42 0x13e23c5c3f30bb5 0x6dc1e84c4d8d82) (w 0x146424d851a9b63 0x372636b85189b7b 0x36423a4c6150e91 0x18145774d918e82)))) (q (q (q (w 0x13dc23a84f895df 0x63e0c784f69bdf 0x23d46f9cde3113d 0x375647d8dd49beb) (w 0x23a26fbc7650de1 0x154427e4df9881e 0x37f627185149bf7 0x37fe28a80630a31)) (q (w 0x25c27186d7142d 0x380e23b864e9c03 0x5409f84170a2d 0x138c6ff4e058aaa) (w 0x320c4864e078dae 0x125400a4e099202 0x3836030851a9c17 0x181437487411211))) (q (q (w 0x346c2194e0f8daa 0x37343b288ec9a37 0x23a47078aef121a 0xf742844e0f9c02) (w 0x156c2d44e1187be 0x15f42d44e138952 0x5270bc0151c2b 0x16cc29d8495099e)) (q (w 0x340c39c4e198b5a 0x386e3698d038e6a 0x37da288c55b0a21 0x320c4804df78c2a) (w 0x320e1f083dd1bee 0x23b26fbc119068d 0x320e70788f51906 0x65c30a8d391c35)))))))) (q (q (q (q (q (q (q (w 0x1b4c37e8d910dd2 0x320c48689090afe 0x65e70788ed0eca 0x1aaa641c3f30ba5) (w 0x1b4c4fe42fd85fa 0x36461ef83dd1b76 0x37ca6ddc0ef064d 0x383c47a81971b22)) (q (w 0x65e4688e0111d2 0x1fc6e7810f1339 0xcd26c8cda110ce 0x2dd427e86cf0e26) (w 0x23446c880969be7 0x150c6b1859e9b23 0x526b1c4e309ee 0x138c6294e018b12))) (q (q (w 0x386e0d98a8e9c1f 0x14ec2c48e0f0029 0x1da270ec18d11f6 0x16443438e1d0a3a) (w 0x364447480971a26 0x14fc0bb4197832e 0x14ec700451d8e02 0x23ec2088e0f0a2e)) (q (w 0x1c6a29fc9090266 0x14fc04b47698d8e 0x155c05780148a7f 0xea438d81a70a6e) (w 0xc9c379837b1212 0x42445c83051b66 0x4ac47d816301de 0x294c486807f036e)))) (q (q (q (w 0xf7c1ee85090ab6 0x14f429b84f69b23 0x150c0d5859e9c03 0x14fc6c888e89c3b) (w 0x14fe0cb88d1012e 0x10ca6c8c8fb1601 0x240430c8a3b00ca 0x6cc2d184a9096e)) (q (w 0x211e0408d91108e 0x23a26c8cda119dd 0x167c2a18da11b1e 0x227c6c883f3035e) (w 0x43427c4847908e 0x387e2c4818c9b23 0xfbc0868e011855 0x23a427188fb1b22))) (q (q (w 0x3c43388471b42 0x2afc28b48478026 0x156c0d784111ac6 0x211e43388471b5e) (w 0x211a55fc3030da1 0x25c46881970a7e 0x14fe2098430832f 0x14ec0df8377034d)) (q (w 0x2ee40bb83a5015a 0x154c3af871b06de 0x14740cb88ed11f6 0x382a1bbc0970026) (w 0x1c5c2d985ad08ee 0x15e429b8e04908f 0x543238dc09857 0x145c38e84170c62))))) (q (q (q (q (w 0x14740bb813f06de 0x23ec61580130af2 0x370c21c890086df 0xdbc29e8577121a) (w 0xddc474813f10ce 0x234404b819711da 0x105e3ad8e1886df 0x16b420b87451c11)) (q (w 0x23ec1ee81b91c0a 0x145c20d88f507c2 0x1d7c6da44178266 0x15e420b85370837) (w 0x25c1bb88e906de 0x63204bc19711da 0x373c47441978af2 0xdde29d8a3086df))) (q (q (w 0x1ab204bc0971211 0x1641f3441785f6 0x2934017842b09ce 0x134447b83f31b2e) (w 0x14763b385b28873 0x13f229ec0151ba9 0x28c6084857787e6 0x10e621c86cb1b2d)) (q (w 0x30ae2fd860f1be9 0x147221cc8d10872 0x13ac0764d638372 0x364609480ff062a) (w 0xf7455881b910cd 0x36be268851d07be 0xba43ba835b04fd 0x78435387a505e6)))) (q (q (q (w 0x18c41468655056a 0x171c2e185e30bce 0x23d46f1889f0c32 0xf746d788e91816) (w 0x1447c888511f6 0x134418f83e107b6 0x31dc27384f691f3 0xc40408daf87b2)) (q (w 0x234421c88f111f2 0x370627189c29b6b 0x564558810f11d2 0x378c6b188f510ce) (w 0x23e40348db5113e 0x10e447883df07ba 0x2344268851d0356 0x219c5588df88873))) (q (q (w 0x23d430081b90856 0xf7c1ee889f1bc6 0x22c6d748f989a2 0x23e430c84350102) (w 0x2344268851d0872 0x147660188f48873 0x31ba47cc0151ba5 0x23ec29e4c6f8c76)) (q (w 0x23e229ec4710986 0x156c28488e9168a 0x152c2a8853d0b62 0x23ec1ee81bf0ece) (w 0x23e221cc43907be 0x15f42d8453d91f6 0x17f43098df491f3 0x14f425e89dc968b)))))) (q (q (q (q (q (w 0x28c42a5855107e6 0xa943284d6380fe 0x7dc01f85d91b5f 0x2dd436584e707ce) (w 0x15441f981090aa6 0x36d621c8d631462 0x3fc6e1c4e71bb5 0x358c6da808907b2)) (q (w 0x138c66484f49ac7 0x23ec1ee8c77054e 0x2d1453042a787be 0x376c6a085510d96) (w 0x219c1f982a709fa 0x10e446888fb1ac6 0x6e42be85aa9993 0x546d084bd10ce))) (q (q (w 0x154c6a088eb07de 0x138c27288e91212 0x2edc4844d6391f6 0x15bc5124d639ac6) (w 0x243464288f49b6b 0x542ba8c2d1806 0x368447489091b6a 0xa9c1f784f309e2)) (q (w 0x358c0848c7710ce 0x234404b88fb07ba 0x10e44808cc911e2 0x10e63af8a02854f) (w 0x332624a84970e75 0x13940e188471bc9 0x3e427e8bb710ce 0x1c6c1bd832701de)))) (q (q (q (w 0x1bcc18288fb1212 0xa9c45c8da31b66 0x154c48442a791a2 0x37fc1f242a7854e) (w 0xdec6f8871c908f 0x1c5a6b1c305147e 0x11cc27a8da38d8e 0x6e42d9446f88de)) (q (w 0xf841ee85e29b67 0x374e15186509b6b 0x1bba6eac10107b1 0x195c6da46078c0e) (w 0x11be238846e9bcb 0x37526fcc4eb1385 0xbec3544dd5820e 0x178c318889f0caa))) (q (q (w 0xf6c1ee85c31bc6 0x1ab2700c8d107c2 0x30ac31d8c6f16b2 0x300c47a8e0111e2) (w 0x16942cf84a90ab6 0x23a447d8543035e 0x234415388ed1b42 0x380625f86aa9857)) (q (w 0x27a438f8d4f11e1 0x30ae1f083db1856 0x22e2702c4970d49 0x30ac1bd83890312) (w 0x1a1c46889091a26 0x38260778a3e9857 0x6bc0ad8a430b49 0x13d407785431487))))) (q (q (q (q (w 0x23a41f984e31bb6 0x23b44688da1168a 0x12dc6684e0b854e 0x1e1408780770a2e) (w 0x6bc3d5815502b6 0x33bc63b81e10822 0x140778d631172 0x348c31a86310012)) (q (w 0x171c4848da111d2 0xf8446882a711da 0x23c4615890107b6 0x281c47440059c16) (w 0x1600288d11b42 0x167c642855b0a39 0x14f461681af121a 0x150c70784e30a9e))) (q (q (w 0x368448488e9000a 0x30ac4808e0b11e2 0x234415388ed07ba 0x263708cec800b) (w 0x24341ee8c8511ea 0x2d1421841e1985a 0x41c080844f00fe 0x78447883f31bb6)) (q (w 0x1443388d10812 0xfcc21541e189c6 0xf6e20484bf0c1a 0x240228ecd130d45) (w 0x153c29e81e107b6 0x36fc28e47858aae 0x1476480849d0926 0x22e46798d9107b1)))) (q (q (q (w 0x1fc049889f1bb2 0x25c28e84bf0866 0x1476480800510ce 0x147430c86011be9) (w 0x784480878511e2 0x155c2a7853d11a2 0x6a4252873a83c3 0x43c3a380970752)) (q (w 0x14246e7890d0ab6 0x23b41ef83dd14a6 0x14f40f088e9054e 0x10b20d4c5570a9e) (w 0x145c03f81e1892a 0x6a4484451d8266 0xea40db81a28353 0x1424486810f0ab6))) (q (q (w 0xf7c1ee8a531b9e 0x23b40028867012e 0x18c46914097854e 0xdec5ea8a3e854f) (w 0x23440d4809711d2 0xc146f881a90e3a 0xa9e15388d11212 0x22e43c2c109140d)) (q (w 0x1443388f1054e 0x1604b88e90352 0x14153c3f31b1d 0x160d4809711d2) (w 0x59a04bc4e90a31 0x1b2c2e941a9820e 0x175c6ee85d291a3 0x4046e14b458d96))))))) (q (q (q (q (q (q (w 0x4c403f816897ab 0x31de0988d4c9857 0xdba668c2030bcd 0x1bb21b7c10f026a) (w 0x154c27a4d138e82 0x154c3a289809a9b 0x364611283549ac7 0x36fe018803b02cd)) (q (w 0x1b9402b80591445 0x373e21081669447 0x33926eecad106a5 0x153c29e4df18212) (w 0x146c27b8def0936 0x1437284e30a32 0x1d7c6a2453d9212 0xf7452988ed0386))) (q (q (w 0x351600283df11f6 0x146c29e84111ba9 0x351447486e509c6 0x272229ec0051212) (w 0x2ee413f8d459b16 0xd4c1a783170592 0x1b7c1d18d550e8e 0x1447d853d121a)) (q (w 0xdbe002836f1212 0x7e229ec09302d1 0x1b7c5674d8b853a 0x37d60b883789bab) (w 0xd22705c0850859 0xb0c3414e1992f6 0x388e18983329c43 0xb944ea4e2583da)))) (q (q (q (w 0x389e371835093ab 0x10d424e80590839 0x1b6c2f74e298856 0x29d63718a749c57) (w 0x38b61c8839313dd 0xa6c717c03d03f1 0xad410a4e318ba6 0x2e9a719c5e30bce)) (q (w 0x5c41c4ba78982 0x38d643a8011002a 0x38de27381030ef9 0x5da570c0dd15c1) (w 0x132400a437386e6 0x25ec1a34e39897a 0x9fa71ec1191c77 0x1c6c38b82a306d6))) (q (q (w 0x253c0088ce286d7 0x38fe096834e99c7 0x23bc1934e4195ca 0xdce1b981a091df) (w 0x390e360810109f1 0x1762722c75916e5 0x15444e34e478c96 0x47464481e2938f)) (q (w 0x1f0c3df87770f52 0xb3425286809c93 0xd24027850c859b 0x12142034e4b823a) (w 0x4b41a488829c9b 0x393e08781cb0392 0x2cc444a86150ddd 0x3744094e518392))))) (q (q (q (q (w 0x39565538e53866a 0xcd406e813d1025 0x204a72bcaa70622 0x42c4094e598206) (w 0x4dc4094e5b81ba 0x17ac0cd8b809cbb 0x223472888990e9a 0xaf4030834d0db2)) (q (w 0x224c550822b111e 0xd340fb8e5c869b 0x396c53680610472 0xc440308e5500c2) (w 0xd341d08350869b 0x34a21a6c6d90622 0x395c55085eb873e 0xc44449834d10fe))) (q (q (w 0xe845e6434d8db2 0x4d428d434d869a 0x2254599888e94db 0x7340e4860d0bfa) (w 0x2e060858bd89667 0x36724fac14313e9 0x1844dc4bcd8dbe 0x394a4dcc311179a)) (q (w 0x282c4094bcd97de 0xe245f78ce50206 0x225a5ecc311112e 0x394642f8d9d9be2) (w 0xc4444987471af9 0x32ac52d4d7d912e 0x9a4449868716be 0x150c5cf4269912e)))) (q (q (q (w 0x1a3c345859b0e56 0x18c41c48269112a 0x9142e2856300ea 0x2ccc44680491862) (w 0x21fc7288d7d1132 0x7340e381c917b2 0x30c2024c897069a 0x70c42f426985ba)) (q (w 0x91444a807516be 0x20fc0e381c904d2 0x21fc449875f17ce 0x124445889717b2) (w 0xd36084885e8093 0x168a52dc6e316c1 0xec41a74b338366 0x2dae5b584fa96c3))) (q (q (w 0x20fa5cfc3111701 0x225a169c65505a6 0x8ac5944cab99ca 0x296e1888a5a9653) (w 0x179403a82d105a5 0x72408781571862 0x223c65580ef039a 0x2d845ec887f14b6)) (q (w 0x3962169ccab069a 0x32ac16982290216 0xd3631885c485a7 0xb4c4498aa11cad) (w 0x27164e2850a94b7 0xfac1f985c71119 0x134c0e681c7086a 0x167c5858c7296c3)))))) (q (q (q (q (q (w 0x6ac4478cdf0b46 0xe3c1ab83cd0dc6 0x224444281cd0e5e 0x217c03a8c3105a2) (w 0x71c0e482451b3a 0x224c5508bd910fe 0x223e5d2889905a6 0x225c0a68ca50e39)) (q (w 0x223c37986b10a16 0x22645b0888b0ac6 0x224c52d8aa1174a 0x20fc03482d30092) (w 0x9146ce885f00ea 0x2f6443f81c70392 0x17446b585a298e7 0x142c54c83fd029a))) (q (q (w 0x223c3588c9b14a6 0x22645b0888b0ac6 0x224c5508a5b174a 0x20fc03482d30092) (w 0x9146ce885f00ea 0x2f6443f81c70392 0x2f322e8cc730c62 0x9fc1cc83570286)) (q (w 0x224c5508a9903e6 0xb4e37282d30622 0x222c1f584d30869 0xb4c4468cef0b8e) (w 0x1d441f85d11112 0x9140348d9d10be 0x1240e681c70392 0x56a024cbd910fe)))) (q (q (q (w 0x4245b942d380ea 0x223e2a987168ba3 0xd2252dc6cf066d 0x1c625b0c1cb0392) (w 0x300a5b9c5550c9e 0x38e470b4bcd8ab6 0x2edc62981031026 0x280c36386ff131e)) (q (w 0x263e3af88930aa6 0x2ab25ecc38f1b3d 0x138c6ed4c7383e6 0x19ac36d8ac09937) (w 0x27545ec83ce9957 0x12444188931c4a 0x284c38c4d6b8712 0x17141c78631079e))) (q (q (w 0x224c6b5888d1b3e 0x12444181cd038e 0xb441e7488d8712 0x367c618838f1427) (w 0x220c1c4888d10fe 0x1e7c606488d8092 0x18c41bd871c9ad7 0x36763a3888c9afb)) (q (w 0x2a3a05dc5bb0175 0xbe441f8e178362 0x263c44581b7079a 0x22343ae88950712) (w 0x394e3e987f69ca3 0x167c2d18c4b08be 0x2244442800b035e 0x220c728885f0232))))) (q (q (q (q (w 0x39464c7888b0092 0x30c441f82d11575 0x1aec728887f04d2 0x2d841c787290e4a) (w 0x7340e5865d1b3e 0x22643ae88950712 0x223402488831b3a 0x1a5425b883e84d3)) (q (w 0x20fa5b0c2d105f2 0x39460d581bb151e 0xb445b08c3110fd 0x1245ec888296c3) (w 0x11ac72986ba97b3 0x367c34885a50e4e 0x157c2b18565096e 0x6ac0dd8e51107e))) (q (q (w 0x9a45b08bd9079a 0x22641c4875d112a 0x73400581cb1b3a 0x1244418891110a) (w 0x2e446898f1116 0x12632a855b0e75 0x27ca005c00b112d 0x1d3437541cd8e9a)) (q (w 0x20fe36d873884d3 0x22160e1810915cd 0x38920bec4e702f9 0x6b40ad488d8702) (w 0x22560848a289123 0x2f14550896b1669 0x3e4194498f9aca 0x2c44081c71543)))) (q (q (q (w 0x72c5504b358396 0xfcc27d4b61838e 0x2d865b0885e97b3 0x9a2618c6711c01) (w 0x11cc2e942698da6 0x367608c8e189acb 0x287a700c31706a1 0xa943274a1f86f6)) (q (w 0x72c1944e2588fe 0x39460058881038e 0x2ee2729c6c709f5 0x5c40764e558ce6) (w 0x2754409831b09ce 0x5841e6808700fa 0x59a076c1b71126 0x21fc0b8ccd300d2))) (w 0x3bc192837b01da 0x22040e381cb1ca2 0x2c22076c85f0016 0x2e785ce))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,127008023134415),(5,1482787),(6,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(21,62871669684270893737582734),(25,66800826099900788803485832),(36,1153061705090981983),(65,720660062952104069),(75,1108007568822427798),(80,9335137997465660653713),(82,4746623651983288989274405549965447),(93,9076870068535266418903),(95,77380587498732848476881044),(106,698225990771489792647470661644),(118,104463671255064),(184,689133216292216867),(190,12148080787),(194,118211594346631),(196,32989040255001),(198,14899929223),(199,1135030266031128724),(203,15101255815),(212,84122706968709),(230,17114800343),(240,1004416529646256264),(241,10773348923201055662084),(266,10846928735012546469894),(267,10847144912193109426215),(268,10847144907794660253702),(269,10847144912193109417990),(293,609138438975003871658112262309),(306,56631627014151),(308,17114800360),(312,14794766160564486242338),(323,454889953395154949),(339,15369732311),(345,30239925592079),(347,14765629588),(358,131957436235919),(361,184665178586120209),(364,114362968227976),(369,277331514832676015145776152610),(371,7674633757517434462344),(382,77380144857964063808102545),(391,8523702366),(422,130298906689572),(423,104465886920854),(427,1107989974220185750),(432,441397847553171511),(434,91811972677640),(436,38085074311364760144543778),(437,77380587633866128682901678),(439,1253443),(441,67103426629303556386209934),(442,1108009767241474203),(443,1153045214363123867),(470,1148546560659218604),(492,80273342496835),(493,132506520838351),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(502,178125984538628),(513,1468229559387799623),(514,1468220762757849094),(515,1468229558850871302),(523,9445818463007429755049),(525,1139534415682830489),(526,1035945575865442438),(540,1139548159779504309),(546,15053020595190753755202),(548,112709740839044),(551,113809252466820),(554,120406322233476),(556,1837524729771876418),(561,3394565743465719873556),(567,140754468610253),(572,108313439215748),(574,1035950524204638342),(598,69825297104955),(605,69826370846779),(619,76473450434700800018350225),(624,1751949738842415122),(648,1004350551162929174),(651,122060220711062),(654,7933032305682778628231),(670,92919471218838),(671,1044962120297414791),(694,77380661434357071633440949),(699,15369732244),(720,436900847076114449),(730,74357830281905344559374511),(732,1751956336851836994),(734,15436906723),(736,4501496501875354517541),(740,1148557009375428796),(744,1153060604975775897),(757,1107986125593895081),(771,136905708331177),(795,1639371844329504812),(796,1639370194458083372),(807,1080994217999302828),(808,1135039063399170220),(809,5192920853161189796119410466488524),(818,9408979023553701462238),(819,8892375587506359509128),(820,13503584176538181550126),(831,1144046262788341966),(832,1080995317645164718),(833,1144046262788145326),(834,1144045712428351662),(845,77380661434359820882624702),(893,1769983931044282426),(900,1144052860663341242),(902,1148555360443678942),(925,1153061708313116862),(926,125355601207437),(932,17114800369),(948,1153060607593439420),(949,14351864145614343290884),(950,53332622934041),(951,14499438098204019703812),(952,14647012050793696116740),(953,140750106255527),(954,14352044302795457003554),(955,14942159955973048942596),(956,3318039),(957,15089733908562725355524),(958,7748447747163028619411),(961,3252489),(962,120960708944025),(963,3350793),(965,129757943210148),(966,3318029),(967,17114521753),(968,3186959),(969,9150553446643296927864),(970,105011884277854),(971,14462634676551925514246),(972,3252503),(974,1153060608666992819),(975,3350807),(979,3219749),(980,3252517),(982,3350821),(983,3186983),(985,3252519),(986,3285287),(988,3350823),(989,14499618255385133416482),(990,14352044320389790793794),(991,14610298719827390726178),(992,14499618272979467206722),(993,14905446625006743552034),(994,15089914065743839068194),(998,1148557009375445207),(1000,3350833),(1001,14794766178158820032578),(1005,3350847),(1006,129202415255684),(1008,17248010352),(1009,3252549),(1011,3187015),(1013,3252551),(1014,3318087),(1016,14942340130748496445506),(1017,1824007332880343058),(1018,14610298737421724516418),(1019,1801489334743490578),(1020,1837518131762454546),(1021,1819510331262394434),(1022,9445881522749001416887),(1024,118203875909655),(1026,1769970735361318978),(1027,8634116662475879710870),(1028,3187055),(1029,8634058129426028748932),(1032,8634103167071704154212),(1033,80273342496803),(1035,80273342496875),(1036,756685010740740136),(1037,1026900988382969956),(1038,138548264091780),(1039,1153060609606778989),(1040,1143994578694602878),(1041,572024229194244175),(1044,1080944183911415920),(1046,140750106321072),(1047,963850593599782998),(1050,819735405523927094),(1051,1035908187637710950),(1052,684627416702812184),(1053,1008886589873487968),(1055,9445881521098727342270),(1059,74357129229057803246780548),(1060,9445881522748195791008),(1065,2804215866271247515654),(1076,810728206269186100),(1090,123707206213785),(1091,54429382639636),(1094,125906632220841),(1095,1153060609606910177),(1096,13745237663752),(1098,99516071198856),(1104,486444288650321940),(1117,486444289657053225),(1128,1062977070777917636),(1129,454900949786730537),(1141,139103321620614),(1143,17613609731752801004877582749682155524),(1145,17613609731752801004877586598912491526),(1147,132506520920200),(1148,1153045213625311392),(1150,1117012568181407864),(1151,486444289120182308),(1153,8560329705973257527462),(1155,1116972980930379896),(1157,8560329705973257527465),(1159,9408893443614701092999),(1204,463924093772251215),(1205,140203437580460),(1206,69825297276990),(1207,1148541614803255456),(1208,1148536116574019782),(1209,1416241616446957777358985134688689933623803908),(1210,1071984270166614182),(1211,67624126308374),(1212,1013432525396541492),(1213,51682885394454),(1214,9445872508401713160340),(1215,34088551882774),(1216,1153061709319864540),(1217,100615380787239),(1218,1071984270166999255),(1219,84122774044758),(1220,123709488226454),(1221,14094073989),(1222,14094344325),(1223,9445881516151126007968),(1224,32988906012697),(1225,119859049816219),(1226,1062970468540071960),(1227,17249017952),(1228,16912752736),(1229,15705039020),(1230,10268885128),(1231,60480052568134),(1232,140204712886460),(1233,120960373399705),(1234,136350247354464),(1235,17249017982),(1236,12950091770787864870978),(1237,12064648055249806393410),(1238,140204712886453),(1239,17114603740),(1240,1148557009912512744),(1241,17248010360),(1242,17181909161),(1243,1153021568218480680),(1244,140200014946439),(1245,9335137996365948010692),(1246,1062975421309026473),(1247,9076843046387410722982),(1248,968378385771675798),(1249,127008023134358),(1250,572017632124526614),(1251,15101214925),(1252,1153061709319864508),(1253,122060220317831),(1254,1148557008301686972),(1255,14462490561363849658374),(1256,17181909233),(1257,135802303979668),(1258,128655344148649),(1259,1153054008375845024),(1260,1153054010859290784),(1261,30240126828564),(1262,936862535100989575),(1263,136905774579798),(1264,756688860037414952),(1265,1004356049392238624),(1266,16712007863),(1267,16711606441),(1268,9445872508951536042172),(1269,1143998427991883828),(1270,1080948033208582196),(1271,2150158270771006118241827568320546),(1272,1148557009375584445),(1273,17181909207),(1274,9076766458802244755591),(1275,17181909175),(1276,12617949331),(1277,109413554888838),(1278,16712122537),(1279,1153054008510218409),(1280,118210855846020),(1281,1153060609606779061),(1282,140754602557593),(1283,14765711508),(1284,9408893420521936748694),(1285,12282306695),(1286,633902378470221576485691793573),(1287,9445872513899875238061),(1288,77380587561800835915980974),(1289,140750240579633),(1290,1053947328648847525),(1291,135254360342663),(1292,572010484829126688),(1293,855784546259771542),(1294,810736453881167924),(1295,1153060607592603709),(1296,69825498669118),(1297,968374535467376775),(1298,9335052421375286984858),(1299,7010483406423381401742),(1300,84122707067016),(1301,2089209),(1302,1153061707440586905),(1303,572019281996005438),(1304,125908846813337),(1305,127005405552775),(1306,77380144857964063808397509),(1307,77380587593332631719485609),(1308,9371635123209427206198),(1309,132502493905032),(1310,98409981984790),(1311,32989040254996),(1312,9076816019291618558130),(1313,8560172009060684734484),(1314,87971199107217),(1315,135254830145686),(1316,77682819070750989487849650),(1317,454896551270432809),(1318,127558718603428),(1319,70126036150546092020506648),(1320,81917643235364),(1321,572010484829143110),(1322,950329346873811014),(1323,34088551882790),(1324,9445881522749001547998),(1325,116010624778388),(1326,103366375415956),(1327,2150098843603384418178676142686212),(1328,623994323983129723818510745796),(1329,1139539361270243502),(1330,454892702644117542),(1331,67103426624814250410000526),(1332,32989040255012),(1333,11990861078954968186946),(1334,9076766473646994022553),(1335,9335097462319832735940),(1336,454917442998018089),(1337,9076852027195365965972),(1338,9224412492627606724791),(1339,4686022496006487916625),(1340,549710061984640715829000913030),(1341,138001528119390),(1342,1053942930132549804),(1343,633898146676441616215547707565),(1344,391847256132993049),(1345,9408947495607060906156),(1346,140204578291884),(1347,4685909891719534927897),(1348,30240126844950),(1349,29139205824520),(1350,118210788319255),(1351,508960090515308561),(1352,114905475416096),(1353,184665178586136593),(1354,83015275585556),(1355,77380587633869427754893516),(1356,103366375415972),(1357,8634116660276118233255),(1358,54429986775078),(1359,67627213692996),(1360,29140413874201),(1361,141304358969456),(1362,75318694191124),(1363,103366375415941),(1364,99517749108884),(1365,14765670421),(1366,9335097462319832473764),(1367,69825297104947),(1368,391858252256043033),(1369,9445881521099734106295),(1370,109411541172311),(1371,7895855029175781105673),(1372,247720521641435143),(1373,104466222547089),(1374,81915763957782),(1375,1126035161941164083),(1376,9445881522749001547966),(1377,117658549403664),(1378,238708374114467845),(1379,119859250946197),(1380,391851654179504153),(1381,1044961022799282309),(1382,76170591758966841065111700),(1383,9408965512754617893047),(1384,98410317651988),(1385,572010485164728400),(1386,121502545084448),(1387,29139205824534),(1388,572010485164728352),(1389,1107989974219931699),(1390,120960373522453),(1391,9371909852130196578344),(1392,999887088206897294),(1393,14899929271),(1394,113260906021007),(1395,92919471218836),(1396,67103426624814251081146510),(1397,572024230469419055),(1398,8264789916147530276873),(1399,17181909223),(1400,14430011540),(1401,1121500773102272665),(1402,59380406312996),(1403,69823878608783297181966468),(1404,9445818464106941358256),(1405,74357129206533206764601396),(1406,60480052420678),(1407,495452589698629654),(1408,140753193312401),(1409,9445872513349582291125),(1410,9445881512299748130961),(1411,1153060604975915181),(1412,7674638264415596716168),(1413,572024230469492830),(1414,16712122593),(1415,1108003719121911955),(1416,118210789040275),(1417,1108003719122182279),(1418,9150553435095270719608),(1419,116010960248978),(1420,12685058222),(1421,9445881521099733999806),(1422,60480052568102),(1423,981902380337037398),(1424,16712122597),(1425,1026924081684324520),(1426,1144046262788087982),(1427,463918595072901142),(1428,74357719601440902503391407),(1429,8486452634044358377606),(1430,495452588557656105),(1431,4685981958109665878057),(1432,572019281996062758),(1433,436900846270357521),(1434,286745),(1435,67627347927110),(1436,99517749035161),(1437,1153045214430601376),(1438,1153060607928934560),(1439,1153060609605869629),(1440,1153054011463008416),(1441,1153045214095081632),(1442,70126147096801536703266948),(1443,609136019573621941037767655577),(1444,9076838540034976899143),(1445,77380661420841874503426226),(1446,1107986125593821207),(1447,1148557009375109293),(1448,87971199107205),(1449,135800424702085),(1450,103366241173657),(1451,9445840951864884322464),(1452,132506856145073),(1453,140753193369745),(1454,135254830145559),(1455,1139543212580855968),(1456,10200981539),(1457,139104999973052),(1458,9445786911418470367377),(1459,1153060608667295932),(1460,140200014921894),(1461,8117513229724589768740),(1462,9445872513900143747260),(1463,1153058959399936188),(1464,9076843046387410083975),(1465,5192923331761425220963724221186220),(1466,115461875736729),(1467,124807187701924),(1468,124806717800596),(1469,1013430327111630998),(1470,9445818463005818871968),(1471,1148550411030290613),(1472,99517749076101),(1473,9372026932528314458153),(1474,1153024870982221999),(1475,1031423832416747653),(1476,1108016912255041711),(1477,9445881522744773197999),(1478,77380587534761645630202024),(1479,76473819410093227761827990),(1480,572019281995890736),(1481,1040435979809603759),(1482,1040435979809628310),(1483,572019282331623472),(1484,9408965512753543889007),(1485,1153022121666150550),(1486,56631627399206),(1487,100617462030469),(1488,626464157735029014700822872144),(1489,8855121781692070961176),(1490,140200014946454),(1491,1071978770998018193),(1492,1148550411835990193),(1493,108313439436965),(1494,16846127300),(1495,1135039057156775977),(1496,8855464055267173736489),(1497,1153050162568233132),(1498,9076653868811560345735),(1499,139103322128532),(1500,139103925936302),(1501,756688860038086696),(1502,9445881518900173586611),(1503,12282282134),(1504,77380587633865579531305157),(1505,56631627382820),(1506,1153054007906115744),(1507,1130533264211607716),(1508,77380587570812985120686244),(1509,77380661402828025145704620),(1510,15503908959),(1511,140754200363223),(1512,16712007895),(1513,1085491218543353992),(1514,15369183379),(1515,8855473082259450224692),(1516,125908847050900),(1517,8117382628087329505412),(1518,633901773896658357116427010258),(1519,6752265019837868179496),(1520,74357719601440902302064809),(1521,508929300297359377),(1522,1153022121733382304),(1523,9445872505102976606353),(1524,120960373129285),(1525,9335169515515287289976),(1526,1153025970829394065),(1527,103366241173637),(1528,77380587561805233492656288),(1529,1080994217999302821),(1530,1080994217999442085),(1531,77380587620358628872519861),(1532,17614360195764927671581866039235985412),(1533,9445881522749001416894),(1534,77380587534779238151790760),(1535,1153054008510218385),(1536,128655344148625),(1537,15503966423),(1538,119988322814686348131360772),(1539,4685981958111746252841),(1540,9076870067985174945958),(1541,1085494518219407496),(1542,123314603042287727034376258),(1543,77380661434362020442513596),(1544,4685896383670841393178),(1545,90716957876292),(1546,1117025213370474616),(1547,508967237811044429),(1548,1130538760830238870),(1549,1153024870512328767),(1550,819752446477123600),(1551,17593863831557),(1552,118211393142934),(1553,495452590638030889),(1554,140754603065566),(1555,572024229395554336),(1556,463924642386993193),(1557,100616052613255),(1558,140202162667727),(1559,7584178224),(1560,9445881516150992003248),(1561,968371786755506323),(1562,837769598127751184),(1563,125355130912784),(1564,212945636025510543657585917956),(1565,14094467093),(1566,269902968788186869195566759980),(1567,508963389318750249),(1568,77380661434360918045065336),(1569,14429905077),(1570,34088551628819),(1571,34088551653395),(1572,88520819679252),(1573,69825498669088),(1574,16577495188),(1575,5192928284428498142170624588177614),(1576,108309143920676),(1577,16980263117),(1578,12818825270),(1579,1080994217999442092),(1580,633901773896658352168154661036),(1581,77078171589914098054824056),(1582,45633893752854),(1583,75319768064036),(1584,1153060607593251003),(1585,7674777876553801015436),(1586,8191210140627239051399),(1587,1053946779027325073),(1588,1135030266232430796),(1589,17114833111),(1590,1010197459621084664344592531488),(1591,9445872508951535780027),(1592,7181475876),(1593,9335097462319832539309),(1594,69827176046639),(1595,9076622340863711936647),(1596,108312969494662),(1597,120960373399685),(1598,1117015317564457080),(1599,1139547059596484728),(1600,122406174359335066235092996),(1601,129757943210210),(1602,572019281996062790),(1603,69822679752751),(1604,247725470047715335),(1605,1144034165945630846),(1606,633901773896662859063968047278),(1607,1148557009710989502),(1608,1153061704957296800),(1609,15090008677071282683950),(1610,17114521783),(1611,103366375375008),(1612,77380587620352029118341288),(1613,15369691284),(1614,103364830945329),(1615,140204713017532),(1616,9445818463005818880111),(1617,2029367050631890780169),(1618,121502545199136),(1619,81915763957768),(1620,184668476852469765),(1621,9445881522748665946302),(1622,1108003719927611575),(1623,33853944744784538091667500),(1624,70730204155725630730969234),(1625,968378385771700374),(1626,77380624248099210146070544),(1627,1144011620587798544),(1628,1135006621900095622),(1629,1148550408748531857),(1630,122408425186410819356295234),(1631,119688342092277903713206338),(1632,277330607474187983474303189008),(1633,486444287844851717),(1634,12433582936723997425730),(1635,277330608654923736974124138512),(1636,1153061706366836926),(1637,247725470584791078),(1638,1135025315879510148),(1639,906210194089666827543604756526),(1640,91816133935174),(1642,980486899010294950421171109954),(1643,56631425687559),(1644,743156063674769425),(1645,59380540940324),(1646,99517480599700),(1647,463924644199129120),(1648,224305472905220),(1649,1080983771162443888),(1650,139100503318676),(1651,486444291670548557),(1652,14429888645),(1653,178126320082948),(1654,135254360342735),(1655,8412530502476195242009),(1656,609136625549358428175966994566),(1657,127557309087877),(1658,77380661380308928101482672),(1659,59380540940356),(1660,1153061709319864501),(1661,139100503318692),(1662,115461875736723),(1663,463901001410486308),(1664,1153061709319905485),(1665,633902378359595187678180262094),(1666,7674638264415596716172),(1667,1153061704957354160),(1668,141299458900022),(1669,4685981960860659916841),(1670,9371914346387263750270),(1671,17614096554156082120528953502209196036),(1672,96114288681857373186736174),(1673,140204713124086),(1674,108308808376356),(1675,8154348193072454975652),(1676,1468220762757849127),(1677,76775645059172200757969032),(1678,463901001544548359),(1679,1182079702824601934319425318565267198053597188),(1680,56631426162767),(1681,7248584771),(1682,98414478770258),(1683,7674638256168252850309),(1684,9076653868811560542377),(1685,10773389459995748507652),(1686,2040049),(1687,8744788136213368578196),(1688,104465885880343),(1689,515044718053547161498277707908),(1690,515044718053547161498814652548),(1691,1153045214564835488),(1692,140752589545632),(1693,139104933036257),(1694,87971199107219),(1695,99516540985477),(1696,139103322013844),(1697,9445872513900143747292),(1698,9445881522745243041965),(1699,107764287692953),(1700,119859452272786),(1701,752185260477939847),(1702,139103322128580),(1703,130298906689604),(1704,855784546259615879),(1705,1148557008905363616),(1706,1148557009711120574),(1707,16980582646),(1708,508966138030718993),(1709,950343643813716100),(1710,508960090381090833),(1711,87971198992519),(1712,10268844167),(1713,140204713017569),(1714,8560320698774741164228),(1715,1049447026616762533),(1716,87971199090823),(1717,84326745359715936150102082),(1718,8412530547011919970436),(1719,1416251145350720547181386362184430319680454690),(1720,120960977502356),(1721,1062977070912282788),(1722,824251100920053800),(1723,990886487297138836),(1724,815243901531111464),(1725,1121500773102297223),(1726,1139548159443050557),(1727,77380661402826373730853039),(1728,1035923583082487959),(1729,97314363261036),(1730,609123930057148854216512536616),(1731,16980582615),(1732,572024230469419087),(1733,810740302977540228),(1734,16712122599),(1735,14765711556),(1736,9076838516396282683542),(1737,70427197824966591354544276),(1738,53198824209243672341971077),(1739,15369732306),(1740,8117382641832835743892),(1741,114906549305392),(1742,423386197419933721),(1743,4161200163),(1744,47833252552729),(1745,1153060608667254995),(1746,9224480049372071608498),(1747,14765670533),(1748,53332488618009),(1749,887312492832915590),(1750,53329870921750),(1751,1135039063399170189),(1752,140750240579737),(1753,1153045214430625945),(1754,7382818883),(1755,9445881516150320775343),(1756,77380661294717441678770326),(1757,81917643235378),(1758,1108003719927685270),(1759,108312164221061),(1760,15503909014),(1761,15369142419),(1762,9076870068535266394319),(1763,1148545463832297679),(1764,1121518367436062870),(1765,9445881521099398504670),(1766,69825498636355),(1767,896324638010949780),(1768,9445881514501254799550),(1769,1135039063399170237),(1770,1148555359906676919),(1771,10268885140),(1772,55529833930793),(1773,15369650324),(1774,74355948493288903081893908),(1775,10268868744),(1776,92919001432212),(1777,56629345574953),(1778,69826572509251),(1779,1153061709319807149),(1780,1153061708313141438),(1781,1153061708312993982),(1782,1153061708514320574),(1783,14094540948),(1784,139100503318681),(1785,9482765972356721746068),(1786,9224227824150620029075),(1787,391847256133091353),(1788,127008022642835),(1789,123708817047700),(1790,135254830145734),(1791,1108007568553951367),(1792,1107989974488637606),(1793,1080994217999245484),(1794,77380144848956864620781744),(1795,136904097587335),(1796,81917643251765),(1797,936857587298738309),(1798,9076766473646993891463),(1799,16980304077),(1800,6308945987),(1801,1153045214429700177),(1802,1153045214430625999),(1803,62128917299217),(1804,423386197419933718),(1805,508960090515251217),(1806,121506840191070),(1807,14430101639),(1808,1144046262788145329),(1809,103366643851428),(1810,131957302001805),(1811,1040435979809603750),(1812,8818588628804915822788),(1813,9408911461862038323398),(1814,21103644591356310488466181658901839906),(1815,887308094182588581),(1816,584377824689863841435209760933),(1817,88859848212345678522023942),(1818,981897982155882520),(1819,99516138307731),(1820,1053966022494265479),(1821,423386197889835030),(1822,423386197889835033),(1823,104465886920857),(1824,7600914342913118437519),(1825,135802840621203),(1826,1139547607070408852),(1827,8449626711987856973988),(1828,9683563503006389360224245173253147453350794641412),(1829,391858251249369095),(1830,1468229559052197894),(1831,10268893219),(1832,286740),(1833,138003474841748),(1834,9408979020804788142269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd241c7810f01d9 0x3b60e581c91b3e 0x7262a98769176d 0x158c44c81b71091) (w 0x224c0c3817f0b3e 0xc94194889710be 0x2c44081c70396 0x16ca076c0ed1106)) (q (w 0x70c20d8769892a 0x204c6a68477002a 0x41c08086c70dfe 0xdec0e48b670e36) (w 0x222c19285531126 0x225c0e381cb01da 0x3b642f800b1102 0x726076875f112d))) (q (q (w 0x61c0bf8ad91131 0x394419288970e8e 0x72c07681c91116 0x2cd40058881038e) (w 0x12143588a5281db 0x1b8c59441c9984e 0x1b7c1d18d549027 0x143c5a489c49093)) (q (w 0xd3c1a8810f0d9a 0x146a42fc5630dc6 0x7041eb488b9b9e 0x225e043816a9127) (w 0x13e244cc1291bf1 0x1b9407784e31116 0x72c19480ed1112 0x3b60058881038e)))) (q (q (q (w 0x71c4ed80ef1bc1 0x3b4441800b1102 0x3944077817081db 0x262a076c0ed10fe) (w 0x393c076417189c6 0x2e005888116c2 0x3b60c3817f0b3d 0x219a0e3c7e70fbd)) (q (w 0xf843fd41cb86de 0x11661f0845886df 0x20122dcc3e10b71 0x11fc6d747fb87c2) (w 0x219e6d081ca900b 0x379a43fc4e31b91 0x1d0c65548818e8e 0x22263698d129107))) (q (q (w 0x2c4a445c2ff1975 0x1b944fa4b138dca 0x2ca637e8c0e93eb 0x2bda506c7471419) (w 0x4245ed4af7801e 0x2d263108c3c966b 0x263a5b0c6dd189d 0x1d442b6498f8ea2)) (q (w 0x2f6e3718d7e8adb 0x31a25f3c75f17cd 0x1d1c34d4c0f888e 0x309e5548d988d37) (w 0x17ce2f986bf0bed 0x2bda2fbc7411651 0xecc5ed4af78102 0x2c3e06e8b0e8767))))) (q (q (q (q (w 0x33ea594c1d713b5 0x16dc5384bdb83ca 0x2c07b8c8094e3 0x2fc3638d2e987b) (w 0x32c2627c71b0e3e 0x335c52f4c69802e 0xc94156835d01a6 0x295c1a482430652)) (q (w 0x297e005820b060a 0x297c12182850649 0xca252fc20b060a 0x141828a5f003a) (w 0x82c640c245067a 0x188c655c1d70b6e 0x116435d4cb19846 0x334e0ef83289977))) (q (q (w 0x344e106806f0489 0x1c7a697c20b0691 0x364c59c4d7f88ee 0x1bb436086c316ea) (w 0x82c70c4d938212 0x367e26985b29b33 0xd123fec6df0ff9 0x17926d0c35d06be)) (q (w 0x2a7615782ad153a 0x235c4928c231149 0x372608c81569b5f 0x20fe37e8747107d) (w 0x1b42408c9371021 0x1c7a6e7c6fd0dbe 0x214a6f3c643071a 0x2c0ad815901a6)))) (q (q (q (w 0x393e089850a9bf3 0xd22728c9fb09ed 0x20a72bc11b061a 0x3fc0b24083820a) (w 0x6c42d24e598252 0x2e04367898c9cb7 0x11541f18acc9703 0x87c12b4acd8892)) (q (w 0x397e0db8ae69cbb 0x5aa12ac2551bbd 0x97a730c3c504a2 0x39860848e610126) (w 0x1f44ea8e5d04fd 0xc540c78acd08ae 0xe1c1c483810d9e 0x2e04084833b066e))) (q (q (w 0x4241268dde959b 0x6dc6b4424d959a 0x1b3c18a84f907c6 0x39765c08109066a) (w 0x93472e82551cc1 0x62126c109159a 0x215400a8011002e 0x1da63b485ac84ab)) (q (w 0x2b3629285290b35 0x397615582b50d29 0x2c6a730c6b11b11 0xa245a44b1b8752) (w 0x1fda731c6910d2a 0x12c09047f78a52 0x145a090c347068a 0x27ba732c05500b2)))))) (q (q (q (q (q (w 0x171c2e284670c6a 0xfd47054e678016 0x1bd42b3872a9c17 0x39ae4bb872c9cd3) (w 0x27ba736c7ef080d 0x39be00585670ad2 0x167a738c7450ff9 0x23ca22fc5a308be)) (q (w 0x2c5fc48f38016 0x1dae005876a97f3 0x1dba006c00b0019 0x2c3bd476f8016) (w 0x1dc600587708ef7 0x1f0a3bbc00b0eed 0x2c3e247c38016 0x1efe00587be8f8b))) (q (q (w 0x1eea3bac00b0ee9 0x2c13847bb8016 0x30e60058c3884e3 0x33024f7c00b13dd) (w 0x2c4294cc18016 0x343e0058d0e90a7 0xda2171c00b05c5 0x2c60243698016)) (q (w 0x347e0058d1e980b 0x38b26b7c00b1add 0x2c4774e2d8016 0x2e0058e4891df) (w 0x39263bb87b70431 0x1f0a05dc5fd0175 0x75c4514e738eee 0x80c12b4e759226)))) (q (q (q (w 0xa7c14986a69cef 0x1dc3b5877e9cf3 0x78c3bb87aa8eff 0x1efc3d982149cf7) (w 0x39fe03e81689cfb 0x5c00880151075 0x1dec2224e819252 0x3a164ff88609d07)) (q (w 0x1f7c4368ceb0b39 0x1cec3b5855b0b4e 0x308c2f386550802 0x72c36e886b1cae) (w 0x82c0d585b70a86 0x14c42508e348b3b 0x26b423d8a831aaa 0x21d42b68389193e))) (q (q (w 0x1a8421545a7969e 0x16741fe83d30d3a 0xce427985c30bce 0x82c66d81cf03b2) (w 0x169c36186df10ca 0x220c74288710b6e 0x26b43a388750ada 0x21bc1c48c9f0c62)) (q (w 0xe2437e874716da 0xd2435b85e48b3b 0x21dc3188d828b4f 0x327c3a38655079e) (w 0x38d22cec59d0712 0x167439d85310b1a 0x327c4d6847b0e8e 0x1a922cec3a90712))))) (q (q (q (q (w 0x4ec28c469d8c32 0x35fa742c4eb0dca 0x75c194447588ea 0x395672a8d549aff) (w 0x3a1e12f802f04b1 0x2c5a744c6c90e2d 0x9473d40eb81d6 0xf4a58bc325064e)) (q (w 0x273a73dc2a30532 0x15743fa49cf8ede 0x87453e4e8b8ac2 0x364253ec34f1412) (w 0x41c27e4d918dc6 0xb42164e8d87ea 0x37da747c3f509fa 0x8942fc4df7860a))) (q (q (w 0x18ac26886a29d23 0x18bc38c4e938c52 0x17f46414e958c52 0x3702641c62d0c52) (w 0x1b8c5f04e97821e 0xcd46d58d4697c3 0x92a6d5c1091ad2 0x92e316862b04a6)) (q (w 0x94e2f880650bdd 0x13e463c824b1ace 0xcd436186cf062a 0x18b431582770676) (w 0x18b431582528497 0x1fd43f5840684a7 0x3a663618bee98f3 0x3a6e182820b0689)))) (q (q (q (w 0x34f274ec1d71021 0x3740b54e9f824e 0x4ac3ee4ea182d2 0xca42ea8e9c9d47) (w 0x115c229844d0606 0x24da74ec62d0c52 0x18bc5b74ea58baa 0xee61dc83c10c52)) (q (w 0x174a5b7c20b048d 0x18b43148ea78c1a 0xd4446f4ea987e6 0x1f72755c2030416) (w 0x3ab675081690266 0x73c757c3f30bb1 0x22b431686290486 0x118466284b89d63))) (q (q (w 0x1a5473485630ad2 0x187c32b8b97138a 0x1d1c4ab4cc591f6 0x43c662895b1d67) (w 0x2d40a08919069e 0x22b410588df069e 0xb44758894f0406 0x9ec13b83010772)) (q (w 0x2c8205ac9371d52 0x18a47574eb18dae 0x33fc46f4eaf8c5a 0x18bc39b86df19ff) (w 0x1dc466a4eb58c56 0x83407a86b30962 0x90c19583250d2a 0x7e42a9801b1d02))))))) (q (q (q (q (q (q (w 0xe2438b837b118e 0x113431782771d2a 0x18a430f845708a6 0x195c0e788ad11f6) (w 0x73c75a895b12ae 0x253c1dc82d11d5e 0x2d445689371d52 0x33561058a88816b)) (q (w 0x18443784ea98232 0x75c59c88c69d6b 0x2ce61688243039e 0x21d275bc1010fb9) (w 0x237c1058d9d1672 0x1b7436f855b1232 0x22b439b873b0d86 0x2d4317862b0772))) (q (q (w 0x3aee1058d9c9d73 0x3af609e823506a1 0x8d275cceb31d71 0x2dbc46f834f1446) (w 0x22b42ee827b00d2 0x4bc1dc82d1133a 0x3b0607988529d7f 0xbfc755861d1d3a)) (q (w 0x1d446f88550dca 0x9241218a5f08ce 0x75c1438d130b8a 0x33bc46381fb14e2) (w 0x9dc1688ebf1c6a 0x17741dc88fb0c3e 0x2c7c45685b70b7e 0x1b9c226845308ae)))) (q (q (q (w 0xff464241fb816a 0x134c4a7861d0866 0x1a403a885505fe 0x2d42df88ad0bba) (w 0x3aaa52fceb912b6 0x237a74ec6e50622 0x75c4638e9d16de 0x297a755c249048e)) (q (w 0x2ca44634a5f8dce 0x4d4077810511be 0x70c0b4816b1d5a 0x22b40348a5f10ea) (w 0x7ec4948eab016a 0x2c7c45683b905a2 0x2d4226845308ae 0x7ee1058a64820b))) (q (q (w 0x297e1a88d8106a5 0x82c46f8141069d 0xb440eb82430406 0x2c7c45680b50772) (w 0x3606226845308ae 0x3a761058e9d11bd 0x27cc3b18b31129d 0x114c22b8b1f1d3a)) (q (w 0x36044634b31889a 0x2d445683b91662 0x4144a98eb912b6 0x254e6c986f0820b) (w 0x9ec4ab8b191d29 0x82c03a82469663 0xc4475e83569b03 0x3a76394834a9b27))))) (q (q (q (q (w 0x5a47508d3f1d45 0x21d45b78069036e 0x253c17f82551b02 0x114c22682d1180e) (w 0x3ae44ad80b508ae 0x3a626c0c8ad11be 0x255a74cc27b1632 0x3a640fe8ea399f6)) (q (w 0x9ec13b8d811b26 0x2d42df85dd0772 0xbfc662894e9b03 0x22b4168807510aa) (w 0x4160828eb912b6 0x43c082812d10e9 0x90c1248203069e 0x2d40eb83b905a2))) (q (q (w 0x33fc6c088c7115a 0xb446c088c703ae 0x62205ac8ad016a 0x1b7c38c88df06f6) (w 0x18a44ab87471aaa 0x2b9a082c62f0c56 0x154c4944cc581de 0x33166628a3e99ff)) (q (w 0x1c6446f837b078a 0x18a43a38d550dbe 0x18bc31583b9016a 0xee4082887512ae) (w 0x2c643a38e94820b 0x231c6c0c27b12ae 0x264c1a94105820a 0x3a5625b86949327)))) (q (q (q (w 0x33fa74cc75f1d02 0xb4438b8695096e 0xbe412a86290c5e 0x195c226845708a6) (w 0x2d417d894f12ae 0xb4474c810512b6 0x115c22982f904aa 0x4144ad8657089a)) (q (w 0x255c05a82fb129e 0x416442824c816b 0x6fc3948d9b0b61 0x143c35c855b068e) (w 0x1cda442c1191562 0x2cc53c4cff8db6 0x114c13d823105f2 0x1840d34d9b8772))) (q (q (w 0x156c0df8d9b00ba 0xff42f982031c32 0xb4446f8119110a 0x256c31689851232) (w 0xee405a894319fe 0x3a4c4a7862f0c56 0x113422984571c6a 0x16cc2a98956910b)) (q (w 0x3aae26981c51d33 0x1b8c2f882250602 0x9ec13b8e93110a 0x2d44a1862b0c5a) (w 0x231c5328810910b 0x143c08783571906 0x80c11283fd115a 0xb4437185f10bde)))))) (q (q (q (q (q (w 0x158c22b8453089a 0x18bc1dc8cff12b6 0x18ac31689851232 0x17ca749c0b51286) (w 0x143c1018eb987fa 0x3a4c46f81191c32 0x24644428e810ac6 0x115c71a862d130a)) (q (w 0x33fc4ad844d08a6 0x18ac1dc80b51286 0x180418048858c5e 0x33bc4634e938c12) (w 0x156c5328d9d1d7b 0x6ec2fe81a71022 0x18402e807510aa 0x93c4568231048e))) (q (q (w 0x113413d82d10406 0x250c1dc845708a6 0x39b275fc8df016a 0x3aac7494e6d8ef6) (w 0x2d44a1827b04ee 0x1b846044e93910a 0x250c316862b1813 0xa1c3b74eab816a)) (q (w 0x101c45688110fd2 0x13c24686090bfa 0x143c70c89c509be 0x246408c85630a16) (w 0x3a4c7408ebf1d56 0x256c47d82d111be 0xee405a894319fe 0x115c71a862f0c56)))) (q (q (q (w 0x3a4e442844d08a6 0x29940e78ea3118d 0x80c42f4ea38486 0x33fc4ad82d11d46) (w 0x18ac1dc80b51286 0x2ad41ac4ebf8c5e 0x22b475f8810956b 0x114c22686090bfa)) (q (w 0x3afe05a894308ae 0x33bc761ca65118d 0x93c45685fd1022 0x3afc58f8eab0406) (w 0x115c229844d05a2 0x2042755c0b51286 0x93c45685fd1d46 0x114c22682d10406))) (q (q (w 0x3a8e05a894308ae 0xc040e284231d31 0x3aac494827b04ee 0x1b8c3168ea30bf2) (w 0x180431580b51286 0x115c71a80b51286 0x3a4c442844d08a6 0x2d44a188850c12)) (q (w 0x2d43048942910b 0x75c61d83289d27 0x22b42fe841f1022 0x1b3c18888c71d26) (w 0x18ac2fc8e270606 0x114c22b83b90c5a 0x2d44a186e3089a 0x3a6654c88c69d27))))) (q (q (q (q (w 0x73c2fe881114ca 0x80c12788ad0486 0x250c1e382d11d26 0x114c22b8885016a) (w 0x1740cf4e93889a 0x5dc20985f900c2 0x1b0c070810b0fba 0x75c463833b0666)) (q (w 0x18b413e862b039e 0x114c22684571022 0xccc36185f89d47 0x42c3ee81fd0826) (w 0x18b431582770206 0x2ca2125c5fd0496 0x92c4638eab81f2 0x115c2fe8811115a))) (q (q (w 0x90c1018453089a 0xf1c16885fd1d46 0xee405a89430796 0x113422984571c6a) (w 0x22144568e9311be 0x92e05a89430c12 0x158c494875f12ad 0x237c4ad81190a1e)) (q (w 0x17cc37186db07fa 0x261448c88850be2 0x250c315862d0496 0x114c22b8e35016a) (w 0xccc7614e93889a 0x9dc168881103fa 0xf1c226845308ae 0x3c3618203110a)))) (q (q (q (w 0x2d44a186e30462 0x320c4568e9304f6 0x3a62751c0b51286 0x204412181cf03ae) (w 0x3a8c12982311906 0xb444568e930406 0x92c44283c704f6 0x114c22b80b51286)) (q (w 0x1ae45584253889a 0x2b2446f4e938692 0x17bc101822507fa 0x18b44c289190be2) (w 0x156c6cd4e998c56 0xf2c10182271c32 0x3a6437188df0232 0x114c22b8e3504a6))) (q (q (w 0x261448c8885089a 0x250c315862d0496 0x156c53c4d9b816a 0xff4209850f0166) (w 0xf2c13d8d9b0be6 0x1b8c46f811905f2 0x22141dc82531d32 0x18b412589851232)) (q (w 0x38d405a89430c56 0x92e226845308ae 0x3a92129cc83126d 0x9241e5c1cf03ae) (w 0x174a442c62d0c52 0x9dc4c2c5d51c5e 0x92a53cc62d0c52 0x8f44ed80ef02d6)))))))) (q (q (q (q (q (q (q (w 0x2ce403482fb115a 0x237c0db8a791022 0xc7c2f889750dc6 0x115c316824b110a) (w 0x22b4315844d08a6 0xb4405a894305f6 0x80c1e582429673 0x18a41688b390797)) (q (w 0x2ce631682fb115a 0x320e05a8c831285 0x97410080391cbd 0x366e049831f04ee) (w 0x6dc0cf8ac702c1 0x237c1828349021e 0x2cc6cd8203044a 0xbe4641809315ee))) (q (q (w 0x92c1dc827d04f6 0x114c22b80b51286 0x18a41e540b3863e 0x5aa1e5c62d115a) (w 0x204459480ef00d2 0x17c43718a7911be 0xc040e088850796 0xb4459c80b3115a)) (q (w 0x113413d862b04ee 0x250c316845708a6 0x2ce18f824b016a 0x250a1e5c5fd126d) (w 0xf2a442c0b50c02 0x2b1e4a18a7994ca 0x8f44ed80ef02d5 0xc040e08ac700d2)))) (q (q (q (w 0x2cc442827b04ee 0x22b416880b50496 0x2b1e39386ba910b 0x36c2ad816d0345) (w 0x2bde08d84df0a16 0x9240eb83cb1285 0x221405a82d10166 0x38fc46f43cb915a)) (q (w 0xf2e12583b90796 0x29e2442c3fb0bb1 0xb4445683cb0406 0xf2e05980b51286) (w 0x355253cc11b0a15 0x18241e54b398db6 0x2ce05a89430166 0xee4371812d06ad))) (q (q (w 0x231c12580b51286 0x4940b243b98166 0x6dc69f83e501fe 0x2cc46343cb8496) (w 0x225446343cb8796 0x18c02c824b0166 0x7040b443cb8796 0x8c40308d4a912b)) (q (w 0x18ac2fc85ef049e 0x2d44a1862d04f6 0x231c08483b90796 0xcd205ac24b0166) (w 0x42405a86c31632 0x92c13d80b3118e 0x136c55583268167 0x18bc2ad8ace816b))))) (q (q (q (q (w 0x37c1f2424b8c56 0x18ac5f0403b8076 0x2abc1a2424f8c5a 0x46462e8ab08773) (w 0x2b3e2718d4c8797 0x2f862a984e31b4d 0x18b431586e31d21 0x320e0838eb698bb)) (q (w 0x17126a5c5070695 0x27ba6cdc28b051e 0x1dbc3cb4e2f8572 0x100408e8b268f2f) (w 0x397e0978516964f 0xd2a748c6c30665 0x1945894ea38416 0x3832589c2350466))) (q (q (w 0x1f144194e0d80ca 0x3a9628086ba9067 0x336a75bc65b13dd 0x1ddc3db4ebf83ae) (w 0x3b160d7815a9d87 0x20c3ee80791d59 0x1e12041c1c11cb2 0x8ec2f247858a86)) (q (w 0x18d431989ee9cb3 0x18bc1d48cfe9d5b 0x2642763c62b0ea2 0x1b7c5594ec986f6) (w 0x1a72559c62b0c5e 0x1d4405986290c56 0x75c08c8ebc8d3b 0x1d40d9824502b2)))) (q (q (q (w 0x183426a893710aa 0x18ac05986a50d52 0x1a74456820b0c52 0x250c3a88ab311be) (w 0x1344494469d9d8e 0x18ac3a886a90d3a 0x246234ec0b30c52 0x43c2ad85630a2e)) (q (w 0x1d40d981590b46 0x108c26a88ad10aa 0x1aa425486a50c32 0x24a405986290c56) (w 0x1a764a7869d12b6 0x7e275ecc050f7d 0xdec1934ec78072 0x1aa4268869c9d97))) (q (q (w 0x253c05986290c56 0x34ac2e1469d90ea 0x43c2854d2b8b8e 0x1594330872a9d9b) (w 0x3b463ae89569d9f 0x2e7234ec94f0d3a 0x1422769c20d0802 0x223a76ac4851cc2)) (q (w 0x223e314862f0ebe 0x8ee58e823b19b5 0x255a05dc6e10175 0x12e2447c929111e) (w 0x8243b8492980ea 0x3b244634ed78f7e 0x1c743958b190d66 0x167c2d185430d12)))))) (q (q (q (q (q (w 0x1a74314827b0c5e 0x3b6643a8957035e 0xfb46018a711285 0x33bc65f88c70fc6) (w 0x187c2df82870c66 0x156c34e887511f6 0xa9a76dc5631232 0x64a76ec5a50a86)) (q (w 0x376c148828f01de 0x3b7425885931692 0x6bc47d8edb126e 0x246427185650abe) (w 0x1a7443a8ed90ac6 0x231c1b18ec88327 0x1c744f78b190976 0x1a3c2d2854308d6))) (q (q (w 0x64c16a82db0d16 0x6bc76c855f0aca 0x18a430f827b0c5e 0x22b443a888f11f6) (w 0x250a0c9c9570d3a 0x18ac34886570176 0x7443e242918d3a 0xc1c606832b15d6)) (q (w 0x3b2462580f90d66 0x1c741bd8b19118e 0x18bc2cf85a30a86 0x23ec314861f04f6) (w 0x21d44ab81af0d3a 0x2e5c601894295d7 0x1b8455f8ec89db3 0x33bc4a1871d118e)))) (q (q (q (w 0x169414886570a86 0x18b4314862f0d22 0xa4648c869d10ea 0x12ec1c88ae311bd) (w 0xa44258868d13de 0x138c76c82d505b6 0x157c2b285631232 0x64c0d78aeb0ab6)) (q (w 0x223c47d861f12ae 0x64e34e88ad10ea 0xa461c787530e75 0x3b2455fc3a9079d) (w 0x231c55988df060a 0x2cc4ab8d810e8e 0x64e43a819312b6 0x2bae08981170ef5))) (q (q (w 0x31764a183fd18b9 0x1b940a08579148d 0x93e304824e9db3 0x1b8c74cc6091d31) (w 0x2efa76dc8750326 0x27142f2810f0406 0x3b7658586570d5e 0x3b7e34e8edb1286)) (q (w 0x3b8643a8e990325 0x303434a82890d21 0x13c73e82150f72 0x1bdc2f285e30562) (w 0x2c2c32b86af0dea 0x24643728ee11286 0x8e447d861f1dbe 0x1a74447833d0326))))) (q (q (q (q (w 0x256c36f8d548f73 0x255c1c7862b0f72 0x12ac00e8d0e8f73 0x117c0aa815909ba) (w 0x143c285804f0b46 0x23ec30f8e19035e 0x21d408c888f0d3a 0x1b743a387369dbf)) (q (w 0x272770c62b0c5e 0x2440dd80cf1b4e 0x2a3c2a184a910aa 0x6bc271859f0b46) (w 0x1ee446f8edf1232 0x64c059844d04ee 0x1ee643a888f0d3a 0x28bc4ad87471565))) (q (q (w 0x3b7c46f8edb1286 0x1a743dc89571232 0x250c3708e989567 0x1a7443a8193145e) (w 0x256c1d48ee09d33 0x1ee44ab8ab31d32 0x256c36f824a8f73 0x30141a3424b8ac6)) (q (w 0x23ec30f8cbf1c5a 0x2ace3dc856510ea 0x46402380451d25 0x158c6c0895a9d27) (w 0x34ca6c0c88f0f72 0x2154048898d0376 0x150c2d284a9096e 0x24642718b190e3a)))) (q (q (q (w 0x9ec31782771b02 0x64c0598629089a 0x223c4ab81af0d3a 0x46456b419390ea) (w 0x246412588df089b 0x231c43a81af0f72 0x2b8e2ad8ae28497 0x7c5594d338f72)) (q (w 0x56c4ed84b106fe 0x3e42af85a5147e 0x327c38e895b0a86 0x34cc46f83051d92) (w 0x6bc0c988c70496 0x21d4314862f111e 0x64e4ab87b90d3a 0x92e10c87bb0f61))) (q (q (w 0x64a34ecae5034d 0x80c2f447b9825e 0x2ace101834a90eb 0x2b964ab8df10325) (w 0x82452989ab1c99 0x28bc51084b10956 0xe3c2cd83b912da 0xe2438e83cd0a86)) (q (w 0x23ec314861f0c5e 0x223c0db85630166 0x2b9446f89570326 0x1d74598462f92b6) (w 0x22b4317894f12ae 0x223c2c88193049a 0x255e35785e48c5f 0x250c572c6571616))))))) (q (q (q (q (q (q (w 0x158c71f824f0406 0x294a127c193111e 0xe3c4b68a2f18ba 0x93e4478563049e) (w 0x17411a86e31325 0x4b40d381a3069e 0x6dc22b827b0742 0x75c1294b318326)) (q (w 0x2a129c305064a 0x276c5948af703aa 0xc1447d861f02fe 0x2bde1c98391071e) (w 0x1f1457b8c6d0b45 0x158c47d861f06fe 0xe4431788c7111e 0x395a57bc95b0726))) (q (q (w 0x7444a1800b0416 0xc94129802503ae 0xc1447d861f147e 0x137c00d8e7284a7) (w 0x142c3ee837f0412 0x43c092812b0692 0x158c47d861f15ee 0xc140c981b7111e)) (q (w 0xe4c1c8862f118e 0xe441294af792b6 0x3b444a742538726 0x2cc1bd83d315ee) (w 0x94c1c78193036e 0x94e4ad862f118e 0x253c49b81d71ccd 0x23ec30f86010bfa)))) (q (q (q (w 0x250c1fe848d0be6 0x81452986af0dee 0x28843978e9b0406 0x94c52b896d0e62) (w 0x163c3158b3111be 0x13fc22b84530b22 0x231c447895b0ac6 0xf52129c8ad0c5e)) (q (w 0x93c4a780b31da2 0x93e0c981b70742 0x2cc1e6837b1989 0x182412f48fb8326) (w 0x295c51782031286 0x256c05988fb071e 0x1a7247dc1930126 0xd2426a838f021e))) (q (q (w 0x186410186a714ae 0x24c47d894f1476 0x2cc31484530c56 0x237c1828193036e) (w 0x114c2c8858f049e 0x256c2b184ff08ae 0x94c31788c7111e 0x94e04780cc849f)) (q (w 0x2812229ceaf126d 0x93c75981930166 0x93e1098b268167 0x18a615882b90bc9) (w 0x486090800d0f35 0x167a317c1b1111d 0x223c0c9862f0f0a 0x18bc04188548c5f))))) (q (q (q (q (w 0x20e0c980b31232 0x80c1058c091285 0x10b2315c62d0c56 0x7e4229462d8952) (w 0x9dc07781071652 0x9de45688c70326 0x24dc0eb85b71901 0x237c31582771bb6)) (q (w 0x270c4a18b13177e 0x2464271861f04f6 0x20c46388ad0166 0x9de64181928107) (w 0x2cc48c87b90105 0x64c049899c8107 0x9dc4c540838106 0x4cc09487dd09c6))) (q (q (w 0x2cc48c81930106 0x9ee0db83cc8107 0x6dc27c842102c5 0x156c27181930a2e) (w 0x114e04180b31232 0x5dc30fc05f0341 0x6dc229810104ee 0x64c22b827d0a2e)) (q (w 0x20c2ad80b31232 0x64c0598919025e 0x1bc08b81568107 0x11c02782468167) (w 0x121c34a4193880e 0x15fc73842778922 0x114e08e877a84fb 0x2bac3bd84010a19)))) (q (q (q (w 0x149e29386ba88af 0x86a315ce4d0a11 0x18be12282490556 0xe5a34ec04f0489) (w 0x1d7c5fe47858faa 0xea441f479b8712 0x1c74379872a8f73 0x20fe1c48c968fbb)) (q (w 0x253242acbbf11c9 0x177c35d488f8d22 0x22fc13e88ce915b 0xe52463c8b7119a) (w 0x134421548df8572 0x1fc40e48fb8c02 0xe243af83d69233 0xffc10389ee926f))) (q (q (w 0x21ec2ce887c9287 0x1bcc585494f90c6 0x2b944c18a2e92b7 0x262e0418b8e9307) (w 0xf4257bc22f0be9 0xd4a53dc71b14f6 0x1e5635e86f30f2a 0xd4c1cc839f04fd)) (q (w 0x18c46094b138106 0x32a205fc71f017e 0x189435d4b27803a 0x12343484b318c4e) (w 0xa3c31b4b8f890a 0x18de0eb88a10656 0x24e2604c3a107a1 0x304e04188d916be)))))) (q (q (q (q (q (w 0x25ca62ec65f0e61 0xf4a636c30503a2 0x19242ec4c8185fe 0x31b60eb8c6c9907) (w 0x32a64318ce510c9 0x331637b835d0e5d 0x17ec33585bb1c55 0x248c13e893e9a67)) (q (w 0xdbc35d4d8191b2 0x39c636f835886df 0x3a6636f83a31581 0x3abe16d82d50f7d) (w 0x3ace31d860d0bb5 0x24ba764c7150bb1 0x3b4649888bf135a 0xd1476dc3670d75))) (q (q (w 0x233c67288e69dbf 0x1bfc6454ee192ce 0x1a76023869c9dc7 0x143402580430489) (w 0xd46c5469d8d3a 0x323a772c5d91b17 0x24c2773c6df0746 0x91a774c7470ebe)) (q (w 0xdfc1954eeb80d2 0x46c06d4eed83a2 0x82c3938cba81b7 0x1ce265dc349068e) (w 0x22fa777c6df0746 0x3bc649788d719f6 0x3bce45f875b1191 0xdbe391865706dd)))) (q (q (q (w 0x22da391c1311039 0x174a77ac8cf0ffa 0x1d1c77a4ef78d8a 0x17ec2e94ef5919e) (w 0x311608d8c449df3 0x1dec01480210489 0x19240fc4efb9cae 0x3be62dd8ef89dfb)) (q (w 0x9fa4b5c08312d5 0x20c052427f8106 0x266e041899a814b 0x201a506c0831419) (w 0x20c53948078106 0x29860418a6094e7 0x2d02329c0830ca5 0x20c50a4b418106))) (q (q (w 0xeb604183ac942b 0x2eca5adc08316b5 0x20c5dc4bb38106 0x298e0418a629773) (w 0x28225e5c0831795 0x20c0084a098106 0x2fc60418bf08023 0x2c125b2c08316c9)) (q (w 0x20c5084b058106 0x30060418c009423 0x5a00ac0830029 0x20c48740178106) (w 0x28604180a0921f 0x2a0a646c0831919 0x20c34d4a838106 0x2c060418b008d37))))) (q (q (q (q (w 0x263a5acc08316b1 0x20c2b6498f8106 0x2ea60418ba88adb 0x354a5afc08316bd) (w 0x20c4054d538106 0x319e0418c669017 0xdaa5f3c08317cd 0x20c4ea436b8106)) (q (w 0x38e60418e3893ab 0x2a6a634c08318d1 0x20c72a4a9b8106 0x20e0418a7c9cab) (w 0x230a53ec30b1dbd 0x1aea3dcc8cf0f72 0x34c4e74edf867e 0xb5434b4eff8396))) (q (q (w 0x2c62780c6910cd2 0xea439d83d10cf2 0x49440e4f038ea6 0x6dc0df886c9e0b) (w 0x3c2675786949e0f 0xd3a785c01110d1 0x3bd44664f0d827a 0x4400b88349deb)) (q (w 0x2072788ce391e1f 0x38e40088f13802e 0x20da78ac4c9097a 0x3c5e0088017002a) (w 0x2c6278cc0910859 0x1d444954f1b8ce6 0xc147254f1d8ea6 0xbec5e28bb29c97)))) (q (q (q (w 0x3c6c1e74f1f8ece 0xf5c1c3896a9e37 0x25ac1e84f2187aa 0x3c8417282f11632) (w 0x5c00a8f0a9e43 0xf5c178896a9e17 0xc4c4ea4f2387a2 0xe2419d8335141a)) (q (w 0x3c8c1c189d4941b 0x3c8e3a381b7140a 0x2062792c56d13fd 0xf52793c011002e) (w 0x1d1c7924f2993aa 0x1c045b94f258712 0x2c1c4ea8a11111a 0xe2449b89d705ca))) (q (q (w 0xf441cc89d4926f 0x27545f2439987ae 0xe661cc83831772 0x298c4ebc3b71b6d) (w 0x2bc1b981a696e7 0x6541bc40af8256 0x20e041827f062e 0x3c4a0caccd71c65)) (q (w 0x69a1b9c011002a 0x1b6c1d7873b059a 0x36e25e5cbcb04fe 0x195439d4be5876e) (w 0x2f2a719c6911b73 0x2dcc2e44bcb97ca 0xeb469445c98e86 0xba4179827e96e7))))))))) (q (q (q (q (q (q (q (q (w 0x2272179c61904b6 0x227213ec8b304fa 0x2a62694c8b31dce 0xeac13f4f1383da) (w 0xbc404143ab8762 0x20e1d183cf05ca 0x56c2d180690c59 0x87c05680668763)) (q (w 0x3cae0e785c48c5b 0x1aaa796c473085d 0x2392797c4d10c32 0x5479347238e46) (w 0x3c3e00a8f0e9e4f 0x862798c65b0d29 0x3cce72b8c450562 0x389a79acca910f5))) (q (q (w 0x6fc46b4f37844a 0x24de3af89369e73 0x3cee46b8ce5125d 0xbec30c8e291e5d) (w 0x1d7c0df83989e5f 0x184c4ea82609e7b 0x266a79fc1ed111a 0x36c66d883d705e2)) (q (w 0x3d0609b813d1075 0x1a4a7a1c65f0e59 0x18ec77b4f458cbe 0x324a77bcd430c1e) (w 0x80412c4c938562 0x1ecc3fa4f479d0e 0x3d2e309842e9e93 0xf4a7a6c3910f7d)))) (q (q (q (w 0xc145984f4f96b2 0x4f409b89069ea3 0x3d5659285f09ea7 0x2ab27abc2cd0349) (w 0x4ac4834aad83d2 0x19bc2f84f59824a 0x3d7608c81549eb7 0x1d4417d8f1b0e75)) (q (w 0x3d7e2be88fc9e37 0x2cda7b0c6750d51 0x182411b4b378cae 0x3d8e0928834846f) (w 0x36ca7b2c12b1339 0x36ce54b871708e6 0x1a4a303c6d50c0d 0x79413f4f678506))) (q (q (w 0x3da619a833b0626 0x196c7b5c2110bc9 0x187e031861e9edb 0x122634b84890d25) (w 0x39b27b7c4b710b1 0x2ac4396804f0bc2 0x3dce224864e9ee3 0x3dd631e83f10bb5)) (q (w 0x527bbc1ed1d21 0x15547854f79881a 0xff42844f7b8a9a 0x3c160958f049efb) (w 0x10c421a84930839 0x3e0632a85f29eff 0x3e0e25482d10d2d 0x184c0f783f70bb5))))) (q (q (q (q (w 0x3e1e35f85d69f0b 0x20827b1c12b1ec5 0x20727c4c12b024a 0x1a5209ec137027a) (w 0xac41b44f8b85a2 0x6cc6ae4f8d8692 0x27541e08e009abb 0x18ae315859a8783)) (q (w 0x16ca7abc6db1ead 0x132c35644cf899e 0xddc7ab8b1a9f1f 0x11c466488fd0e06) (w 0x1cec0df85ad0b62 0x206a1bbc3a90afe 0x2c6e0b48ea10262 0x3d5e1c781ab07a1))) (q (q (w 0x3a0e20083ff1d05 0x3327c0c3fd1f01 0x266c7944f918152 0x6dc6d8838b0706) (w 0x3ca60388aea9b63 0x1b3418b8f5b04fd 0x3d6e37183ab06b2 0x190c7c9c3ab079d)) (q (w 0x1bf40414f9585f6 0x4ac41040838732 0x16142c68f0e9f2f 0x31b60ea8c6c9f33) (w 0x92215fc2bf1421 0x18c445d4f9b85a2 0x43c4c14f9d8e3e 0x22044b54f9f8a16)))) (q (q (q (w 0x3e8e59e864e9f43 0x1bf439b84a117f5 0x3e9e2a18a109f4b 0x2842549c1b31525) (w 0xbac17a870118b2 0xb4a62cc3d31802 0x1ecc75742d38366 0x3c42317c62f0492)) (q (w 0x16b42d88d390a9a 0x3002788cf39167a 0x6ec5b283d50706 0x3ce469c4fa98742) (w 0x3c442b98f0e9f57 0x297a788cb3d1f56 0x23ca7d5c3510ee6 0x287c4504fad9dda))) (q (q (w 0x18443744faf8656 0x3ece260842e9f63 0x17ca7dac1bf0b59 0x190c4b54fb78cda) (w 0x3d6e1158f5a9f73 0x266a7ddc09105cd 0x3ef638c83cf0c86 0x1aaa7dfc29b03f1)) (q (w 0x6dc6044fc18cda 0x174c77e85d69813 0x220c7dc86a49dfb 0x175a441cba90cd6) (w 0x17d27dcc3f703ee 0x12fc3564fc380c2 0x1bfc5ac83f118d2 0x97a634c5d50ba6)))))) (q (q (q (q (q (w 0x1b146344fc593aa 0x31a631d8b6d18de 0x96259cc6791671 0x7b455689d51536) (w 0x1a02556c5bb111a 0x4b45cd4fc78586 0x3d542fa4fc9836e 0x220e30088829eab)) (q (w 0x8945ed83ab1c4d 0x25ac59c4fcb8622 0x224259ccbb90716 0x18346344fcd80ea) (w 0xe8c5c58d9298d3 0xeaa7e7c3110dbe 0x1abc5854fd197b6 0x24ac63489229fa7))) (q (q (w 0x3f5e4cd8f4e9fab 0x24fa79cc1191e71 0x6ac60d4fd998d2 0x3d1e10e8f469837) (w 0x2d627edc2a91f59 0x102c7db4fdd98de 0x29be1f88a6e9f6f 0x322a7e0c4bf1f81)) (q (w 0x9fa7efc66b0cda 0x16d438f8fe18c86 0x3f8e38d86c50e02 0x2c221d7c3af04fd) (w 0x19b46e242ef85de 0x37161018f809613 0x1b1438085b504fd 0x35ce2fd8d729f03)))) (q (q (q (w 0x2b027f2c4c1018d 0x156c3fe46818d02 0x385625e8e149fcf 0x5a27f4c3ab100d) (w 0x2f7c0b44feb825a 0x16142c68ce29fdb 0x12ac5a447fd8ffa 0x3fc663683249fdf)) (q (w 0x5627f9c4611691 0x2cf44bc4ff580de 0x18c47a24ff78b5a 0x34e47bd8ff69ff3) (w 0x86e761821a9fef 0x2a5a761c30713dd 0x19ec4094ffb88e6 0x191c3248c8b04fe))) (q (q (w 0x1c6c38f86ff0e02 0x1a067d286809ffb 0x17627fdcffb0e2d 0x19e44094fff8536) (w 0x3ade32c8eb68cf3 0xfdc0b180390bad 0xdc23c43f78112 0x11e60968f62806f)) (q (w 0x3eda7b1c60d1ee9 0x1b8c2da4f758c02 0x2c263008b088b6b 0x273a171c28905c5) (w 0xf7473649cf8396 0x36e18680da9cdb 0x2ba186c3dd18f1 0x188475640af8026))))) (q (q (q (q (w 0x3a0e1ee8e8298f3 0xdda756c75d1f29 0x17fc55643778ea6 0x3ade3118eb6955b) (w 0x1e5254ec2111539 0x6fc78147958d92 0x1e0038f329e07 0x250a041c7470105)) (q (w 0x121c76a494387ba 0x399e6388e669dab 0x1c6c15189d10c9d 0x13d423b86f10b96) (w 0x1af42a987170d82 0x36a2e5c7570dda 0x114405740db89be 0x1d5e0df8f1e815f))) (q (q (w 0x38d22bfc57f1e05 0x3f82781c58d0b0a 0x3c7e38d871f0e02 0x36ca799c38f1d35) (w 0x34ea7cac6ff0a9a 0x1b241ac4d3b8db2 0x15cc7af4fb78d7a 0x17cc24c86829ebf)) (q (w 0x89c033862d0866 0x18344dd462d8826 0x197432b8e6c9377 0xa3e14786929fc3) (w 0xde21dbc3b714cd 0x20cc334417582ea 0x20ce0ea832886f3 0x3dd47e082bd0461)))) (q (q (q (w 0x1a42174a678c02 0xe14591500182b2 0x1dc4745859e870b 0x3f960548fe4a007) (w 0x3eea802c58d1e15 0x1b4c4d84fbb89aa 0x401e5318f689363 0x294c1dc8dc50e61)) (q (w 0x15cc2d650098ac6 0x1b341a9500b8a9a 0x38c46b9500d8d7e 0x104c1f24e318b76) (w 0xd641c78730a01f 0x17d42f986cd0caa 0x294c28583fd021e 0x9fa808c5630dc6))) (q (q (w 0xfa2809ca6318c2 0x405600a80170022 0xd6280bc6c50e35 0x1fb420350198756) (w 0x40760498876a037 0x331a80fcd7f1275 0x117c2d18c4b090a 0x3ebe0eb8faea043)) (q (w 0x552811c3090651 0x45c0aa50258226 0x40a673489eea04f 0x1fc472685250a11) (w 0x18c44504e4d8fda 0x25e62378978a057 0x3502816c6ff152d 0xfcc5268efd0072))))))) (q (q (q (q (q (q (w 0x16aa817c5bb0bfa 0x155c79344c5898a 0xe8c7d250318a9e 0x156c2b187b8a067) (w 0x6b47d4884ca06b 0x156c7738adea06f 0x158c773887ca073 0x6c441e503b8ab6)) (q (w 0x26827d4cfa9207b 0x19bc355503f9672 0x28417f8bb92083 0x411601c84fca087) (w 0x4102823c3fb1596 0x18047f18bb9078a 0x154c37184d113b2 0x3d7c2d643c58ebe))) (q (q (w 0x24b43af89a5167a 0xf4c1758a10a093 0x4122826c37b2097 0x2582827c92d0aa6) (w 0x18047f150519fce 0x158c3ca4fe38dc6 0x1bf450789808f2b 0x410e3009042941f)) (q (w 0x12a4773905110ba 0x167c2d2855b0ac6 0x2434801505185a6 0x158c2588ee712b2) (w 0x169403981130ab6 0x2cc0ad81550b3e 0x13548215051a0a2 0x40fc821c85d12c2)))) (q (q (q (w 0x1e541c5871aa0a7 0x2ee23cac3a1100e 0x1e548295055814e 0x1e561698155021e) (w 0x1dec1208c2f1819 0x1ae41ef84dd0652 0x168c2558e6d0a12 0x3ff482a81a68483)) (q (w 0x217449f81bb0bfa 0x3ebc120855b1dce 0x233a7fec3a10bba 0x3ff67fe9053a07e) (w 0xf7c26e877b1819 0x168c2558e6d14a6 0x3ff41efc563061e 0x554039810f0226))) (q (q (w 0x1e5416980b302b6 0x1e5682885430bba 0x3f8c1c58f5b1771 0x41341954f5b8c02) (w 0xf7c420801f0376 0x22d47ad88af096e 0x10c0878543207e 0x56c0aa859f0b46)) (q (w 0x226c81c83a1204a 0x1e562ee84ff0f2a 0x3f6e1bd8fdb1771 0xb4c059884516b6) (w 0x1444e88b711ba 0x17f421547958f2a 0x1e527fecc5907e6 0x228449c4795835e))))) (q (q (q (q (w 0x12c4801504d9192 0x158c4ac890d0fc2 0x902801c59f0b4a 0x233c48687711d16) (w 0x7242d1424187be 0x1dec2b1844520a3 0x25343f085450a8e 0x151c12050559202)) (q (w 0x400c82a83df12b2 0x56c0aa80730226 0x1d1c3ae85dd0166 0x237e46f872a8483) (w 0xca466286b3155e 0x393400f87d90656 0x168c02184ab07be 0x56c0aa859f08be))) (q (q (w 0x40e445788b5204a 0x90444f88ab1136 0x177427f875d0e8e 0xf7c47342418f2a) (w 0x1cc0898d090e8e 0x2274059815b02aa 0x9063ca85dd0482 0x18be31783070651)) (q (w 0x166c31584dd1819 0x1e5618183588c57 0x2712801c48d1cd9 0x40e62b1850f1fc2) (w 0x40d4467850b09be 0x9060d78240a0af 0xc9c1d5822b0f29 0x1b8c1bd838b1772)))) (q (q (q (w 0x4166115827e8f2b 0xe3c43783590c92 0x1c04318872f1142 0x1c6c38f86c90de6) (w 0x1f7282dc6e310c2 0xf7a3eec6310d12 0x6c35c83090d3a 0x17f45278efd0652)) (q (w 0x228443785bb07e6 0x416c3ae88770fba 0x168c2a1903f10fa 0x21843ca903b0b3e) (w 0x320282ec8630bba 0x6ac0d8883d0742 0x20f41d08ffc9903 0x38d425484b70816))) (q (q (w 0x150c2a785570b36 0x21dc0d5903b20b6 0x38d2640c7951902 0x40cc7fec54f0aae) (w 0x320443e89a120b7 0x67a640c7950dc6 0x20f405483a11326 0x155c2cd8e35096e)) (q (w 0x40ec37185430a9e 0x264e3ae88770356 0xcac3ee81830b35 0x273a82fc1d71142) (w 0x1ae418489cf8d3a 0x293c77e83290036 0x218443183f30bfa 0x264c82f886f0b76)))))) (q (q (q (q (q (w 0x1d743a3887710fa 0x43c3ca905d1902 0x219481d886110c6 0x331471749938482) (w 0x40fc43e89c512da 0x117c2d18543090a 0x137443981cb0b3e 0x17f42f74a4f8a16)) (q (w 0x1d1c43e89c50caa 0x21bc2dd8a4f1f52 0xca419381d103ae 0x264c287897b07fa) (w 0x218443286e32076 0x39b2120c24110c6 0xc244bd850d0916 0x2a40d349938d72))) (q (q (w 0xfb42e34a4f8afa 0x228419486330d6e 0x19247f44c8183ae 0x16ec1f985fd0ba6) (w 0x1d744958c811246 0x213457587e516ca 0x22940ad807500e6 0x22fc087879511da)) (q (w 0x16ec2fe8a4c9903 0x191c1fc85d89c5f 0x75c71789229f53 0x24ac3178fe9839e) (w 0x17744268b650eba 0x22fc3ca8927114a 0x28441158fb68c5f 0x18ba508c3d30e36)))) (q (q (q (w 0x43c640814d035a 0x53612088a50166 0x1cc4c98fe90651 0x18be05985dd02ae) (w 0x6ac0dd8aed02b5 0x229445f862f029a 0x1e54508414d8482 0x43c508c3a10c5f)) (q (w 0x32063af855316cb 0x75c6cf902f109d 0x1d403989930652 0x154c2ee8c8102ae) (w 0x3fda4c9c0b30ebe 0x264e4c98c818ebe 0x154c38d86c71b4d 0xa0c34b4fb78ebe))) (q (q (w 0x23bc45784a9051a 0x210402384d70b5e 0x25ec0d6850d0ab6 0xc9c19582a90d72) (w 0x6c7db837b1772 0x227c1d0862f1aea 0x154c3af8b651156 0x226c5b2815502ae)) (q (w 0x6fc3af85531326 0x147ed414d829a 0xafc1eb44d791ba 0x3ce40aa42bf87a2) (w 0x1d7c26b82bf0356 0x22dc46b80b30aa6 0x536120814d113a 0x126c2498f070b5d))))) (q (q (q (q (w 0x38d4115867b0bf2 0x21bc324864704fe 0x18c438086ff1142 0x218c5b390170e36) (w 0x154c3af86e310c2 0x40bc43745af90da 0x16bc1bd832b03ae 0x218c430886510da)) (q (w 0x2faa0a6c241029a 0x388412d42418a9e 0x153c2ab8f0e8b5f 0x1bfc62988fc8c5f) (w 0xa7c12c49938d8e 0x1b241df83ab0e32 0xe641128d91069e 0xbec75686ac877f))) (q (q (w 0x16ec0f78aca96cb 0x17cc4ba8ab497d7 0x25b4395838f0caa 0x1b8c2b190110d62) (w 0x73c24e85ae956b 0x1b344ba83291216 0x39ba2d7c2250606 0x3d0c2e385c508ce)) (q (w 0x1acc35b8321155e 0x2dc404583e492eb 0x1b3418c85af1216 0xc1c4ba45af8dc6) (w 0x3042485c32b0652 0x1f0a4bac56709ba 0x23ba608c37d06fe 0x2efa477c32b03ba)))) (q (q (q (w 0xe8442f4d75821e 0x43c3ca83be9b23 0xefe1cc81ab02aa 0x1a42d78b4d02ad) (w 0x1d743a383c104be 0xefe11286e3077e 0x233a041cb390105 0x8941df88bf156a)) (q (w 0x53430480831e7a 0xf060d78154877f 0x40fc64785571f31 0x16be4738c550db6) (w 0x3c423cac0210b8d 0x6ac5a6c75f0b22 0x3ce45a64ead82aa 0x235a5a6c5911d5a))) (q (q (w 0x237a756cb4d035e 0x33143598aaf0fb2 0x12ac19583291c9a 0x168c2cf845f003e) (w 0x318246fc56307be 0x28dc337827f1772 0x238468482fb0d56 0x167c254854311be)) (q (w 0x158c756815b0b46 0xf0408981170b5e 0x23743048b4d11ae 0x17741df8005116e) (w 0x1b3471343bf829a 0xff432a838f0bf2 0x142c28789c512da 0x21b481d88df8dc6)))))))) (q (q (q (q (q (q (q (w 0x20c43e82251e7a 0xefc43282251aea 0x3ae41e54083829a 0x2acc08c8e6b0caa) (w 0x137c724414d8232 0x137c59887ba877f 0xd7410c8e490f62 0xac400f8e930516)) (q (w 0x37dc1a48dc9147e 0xcf4002830513b6 0x37144e24ab38232 0x31865438e19169b) (w 0x6ac64088bf206a 0x35d608c85dd02aa 0x365c27e84e70219 0x35d26e2c3f30aa6))) (q (q (w 0x20c11c8ab30c12 0xea47d24e4d8bba 0x153c2ab8f0b1d5b 0x233c3a386db207e) (w 0x177411c8ab31c9a 0x328c5594e4d8106 0x328e08c830513b6 0x23246409057117d)) (q (w 0x3a4c3908d750c02 0x328c08c81550356 0x2c126bac5dd1b92 0x35d446787471672) (w 0x226c03a80731086 0x37240aa81ab1946 0x20c08c85dd1c9a 0x142c1c983be960b)))) (q (q (q (w 0xcf40028e3d1c32 0x46463043bf8232 0xdec15f4c618ac6 0x328e4318a3f1e0e) (w 0x34e48058b3d1c69 0x1d7c6bac5911e0e 0x1d7c2a98ca29c9b 0x328e58280830b22)) (q (w 0x102c54d864d1c69 0x1cac32a85ef0be2 0x1af437987010dfe 0x182438d871f202e) (w 0xbe40488f908c9b 0x6ac0d884a9107a 0x155c2cf859b1c6a 0x158c32685430a9e))) (q (q (w 0x38bc437464d90da 0x19344308b291d73 0x28fc1bd89db039e 0x20c58288631946) (w 0x40fc7d28ffc9e23 0x21f436d8f398752 0x4022788cb051e22 0x143a7dbc56312da)) (q (w 0x4741a48fdb809e 0x1ddc3d980069fd3 0x3edc1c987c30f7e 0x3fa459488610c12) (w 0x3314717886f19a6 0x3c443a3887d0ac6 0x276c0e78a3f0516 0x142ee8ca310da))))) (q (q (q (q (w 0x218c1828873067a 0x23fa003c083160a 0x43c46f408383ae 0x5c1f148df8456) (w 0xfee1fd83f9002a 0x23fe30182251569 0x39b2582c4610d25 0x40bc4be4ca3808e)) (q (w 0x36461128d909cdb 0x400a788c0f9000d 0x56428789c500de 0x3fd608b8ff49ffb) (w 0x271424684dd198d 0x158c2878a930a16 0x3cf46c888be891b 0x39b63af8e6ca013))) (q (q (w 0x6bc7fe811707bd 0x226c73688bf206a 0x177407880f72012 0x232445b800701de) (w 0x23fc45f50099e22 0x43c7ad5011878a 0x6bc2cf8ffd0a86 0x226c3ae80f101ee)) (q (w 0x22fc2ee90352022 0x3c4445b9009078a 0x74400543c5800e 0x3f6c1df400b83ae) (w 0x32021dfc1191c32 0x18246304c81837e 0x3ff27adcc81117e 0x142c26f80f7035e)))) (q (q (q (w 0x2eca7edc119206a 0xafc1c5838316b2 0x1d7c2a981bf1cda 0x3d6c44d8fdb117e) (w 0x3bc2ee83c51e22 0xc1400543c5800e 0x328a005c33d000a 0x328e285850d0ac2)) (q (w 0x1444e8e930efd 0x3c441e290529cdb 0x3c2c2c687b89eb7 0x17747ad854f0aae) (w 0x1ee678883c5119e 0x3d6e2a785571e15 0x3f6e3dc8e4d10d9 0x3ae27feceff2071))) (q (q (w 0xc9275cc1cf03ae 0x3ae434e86b901da 0x158c6c888611ffa 0x3d407e833d10ee) (w 0x1c431887d1fb6 0x137c53c40ed8f72 0x1fa40c0862a94f3 0x3f43b7877b07be)) (q (w 0x21941828fe914f2 0x21cc0e585dd01da 0x21f47ed88770ac6 0x1e3dc800710c6) (w 0x153c2ab8fc11c69 0x2ee41218fe305a2 0x218475c86010eba 0x2ad4101822b10c6)))))) (q (q (q (q (q (w 0x3b63dc88ff0c02 0x1aac2f9842505e5 0xc9454d866f039e 0xdec1c583831772) (w 0x1d7430082fb0c9a 0xbb47d3859e85e7 0xdec1e883cf0356 0xbcc4308eb9064a)) (q (w 0x18047db838f0eba 0x1c0768865060a 0x21f47ed85910ac6 0x292a003c7b910c6) (w 0x81452b40ed82fe 0x416c81f42f38726 0x27ba1efc6db0e8e 0x1d1c79c464d8a8e))) (q (q (w 0x1c3dc88ff8db6 0x2e6c5dc82be9537 0x2ee453d4eb98ebe 0x106c3af855b1736) (w 0x28425cdc8210386 0x3bc0e185530ebe 0x284654d812d1536 0x2e6a63bc6e318ed)) (q (w 0x1b3c2a98c771b7e 0x4b46a08bb709ce 0x20ea508ca9b1422 0x21325cdc101020e) (w 0x704034824705ba 0x22945cd816502ce 0x2efc1018225045e 0x2a6c508812d1256)))) (q (q (q (w 0x2a6c50e8eb8848f 0x4b412388bf0aa6 0x28c06342479536 0x18b6304862c9423) (w 0x106c1bd855b14f5 0x208451f81c30ebe 0x1d7c15f4a7b906a 0x31de51f837b057f)) (q (w 0x31dc44e84d7057d 0x6e4020816900fa 0x3bc2a9824714f6 0xafe54d81070202) (w 0x1d7c4be876907f5 0x2edc2728d410aa6 0xafe54d82bf0372 0x1d7c20d89790b65))) (q (q (w 0x2a6c2a984d7943a 0x3b2c1e842bf857e 0x1d7c20d8305033a 0x41c0ae812b106a) (w 0x5762a980ef0202 0x43c285855b0835 0x5745db84db0aa6 0x135c15f8a9b048e)) (q (w 0x1f120aeca9b0aa6 0x311453c8cbb0562 0x31b426f811b1cae 0x28fc14583051652) (w 0x39fc452411b93b6 0x104095837d0236 0x72c0778b9b147e 0x6760db8927028e))))) (q (q (q (q (w 0x46c08ec11d1911 0x1ddc1b7411b860a 0xd1c62282090a06 0xe446d084bb198a) (w 0x276c59481d50236 0x6746eb42bf860a 0x392c80d850c86df 0x3a0426d8c110906)) (q (w 0xfd42a7855709f2 0xd1c1c989271d1a 0x32ec53c44d7860a 0x74400587c509be) (w 0xc9444b88a51496 0xe4c1c8801b09ae 0x43c09283471076 0xc1449385dd06de))) (q (q (w 0x6746b4819d036e 0x22fc49888d7036e 0x5761238a9b02ba 0x35320cec37b11a5) (w 0x5c1f3824787c6 0x154c4ec436f8022 0x140e0dc84d78eb6 0x292a44bca9b02ba)) (q (w 0x18c4041497995ea 0x28766a187171246 0x234c53dc0ef17d1 0x237c4034af59f5e) (w 0x237e1dd838b1772 0x2a6c5dbc1b716bd 0x1c043218fd698ef 0x1dda644c71b0e3e)))) (q (q (q (w 0x46c65dc0f501fa 0x474493837d1822 0x35ca08dc2f3060a 0x292c0e789230c76) (w 0x36c4452811b064a 0x31dc46b83050eba 0x46e54d81470396 0x31de0ae88971262)) (q (w 0x31dc45f85031535 0x317c0b44c7782ba 0x32ee65d8c1098bf 0x1a6a6b9c3051495) (w 0x13da34dc6df0746 0xeec6a84dbf8202 0x1b7c8194d519772 0x263413981fc9c97))) (q (q (w 0xe1436486cf191a 0xe24634833b066a 0x23446ed4e7f849a 0x234631d83f30c1a) (w 0x2a5a75cc0fd19a5 0xc244294ecb8a9e 0xdec1928f398656 0x3b4c3188467193e)) (q (w 0x3e9e53881d719b6 0x3ede2a784e509e9 0x338c2ab86471301 0xd240878bcb0b1a) (w 0x354c47083050416 0x22041f98fb7036e 0x20a27ebcfa71272 0xdfc1b44fdb8202))))))) (q (q (q (q (q (w 0x1a040cd8a1a9fc7 0xea436f83991dce 0x18c4323904c9ffb 0x1ff445785571302) (w 0xc7c22688e11ffa 0x402643b81af01f2 0x36b2011c02303c5 0x153c4d050118232)) (q (w 0x19cc3388bb91c6a 0x406c781873aa037 0x3c0e68083a92022 0x16144d089f10e75) (w 0x3404793903113e3 0x204280dc3a91bda 0x1bf44d08b6d0a9e 0x234440850339a02))) (q (q (w 0x28fc5f280ef0b0a 0x3e9c819837b1772 0x43c1d48ded1a02 0x2f96182820b0692) (w 0x2f9478b854f13e1 0x6dc6808db12036 0x27c678183a91bda 0x3e625f2c3eb19ed)) (q (w 0x2ee472a89d70dbe 0x1a6c7874f038752 0x340478189a10a9e 0x1a6e4f883a91bda) (w 0x24c51d49f19106 0x67c29d81769e07 0x4041f180ad034e 0x14ee27a8da709ee)))) (q (q (q (w 0x68c0cf84a30b1d 0x40e680888e29f33 0x38c631d85fb1c61 0x43c29d80eb033d) (w 0x3ae16782030692 0x14ee36086cf06a1 0x2d64bd80b50a15 0x286a826c6b50a11)) (q (w 0x11344738a95952a 0x2ee44cd80f9035e 0x31541e750538716 0x21f482981af089a) (w 0x3eb282bcdb105f6 0x3e40aa80f9022e 0x31545ff885ca0b7 0x417607c844d05a6))) (q (q (w 0x417282fc2d114c9 0x3f7449f5061835e 0xe3c28383d3173a 0xc141058e9b0692) (w 0x21f40db8bb711ce 0x417645a894b20ba 0x416a831c1af1eb9 0xdec5dc82a9035e)) (q (w 0x22ea832c90d12b2 0x1ad45b54a7b94f6 0xe3c71d4b6b89b6 0x9fc2c289d6a0cf) (w 0xe241c583831e16 0x278a834c3a91bda 0x19543f2873b19d6 0x170c1278c231df6))))) (q (q (q (w 0x141058cdb03b2 0x20d24f1c5b7067a 0x3c9480d89e31f9e 0x3c2c00b80110362) (w 0x18c412a80151e2e 0x222c81985430a9e 0x37b483489a1193e 0x278e1d48d011106)) (q (w 0x3bee1c485bf17ed 0x4645e581b70b39 0x22bc10585a7021e 0x24e4440827f111a) (w 0x195433e89451df6 0x3e94470873b0db6 0x155c67187fd0b1a 0x278c46489ad0a9e))) (w 0x27ac73f459d8752 0x7fd919e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,9372085527155850805335),(4,127008023134415),(5,17614035657403322253988199937570127876),(6,1805979735667294212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(17,10773348923201055662093),(21,62871669684270893737582734),(25,66800826099900788803485832),(27,13221855373),(29,896324638145159302),(36,1153061705090981983),(65,486444289120182313),(75,1108007568822427798),(80,1139543212446679185),(82,539804728798110070748749037703),(87,999912927468396679),(89,391835709247488007),(90,8116990778629958311958),(93,130857387729111),(95,633901772789619494721535385668),(106,698225990771489792647470661644),(109,391843405895991315),(117,323985370932735893991262167110985844187186),(118,3726481021160122490901),(130,12148088985),(141,5132046386646539205358771029860405),(142,391843407506776071),(144,1744450652739608897723787269685252),(158,138550747259012),(166,70126220505415531538866201),(174,76776124679021165869269079),(184,14429618309),(186,9224358429639392583858),(190,12148080787),(194,118211594346631),(196,32989040255001),(198,14899929223),(199,1135030266031128724),(201,12027736546106338050089),(202,88859848212345678522023959),(203,15101255815),(206,851235859474063401),(212,84122706968709),(227,2679109),(228,4685909891720273322016),(229,548888),(230,17114800343),(240,1004416529646256264),(241,10773348923201055662084),(253,3800484172986658979881),(266,10846928735012546469894),(267,10847144912193109426215),(268,10847144907794660253702),(269,252559717282696764445979361284),(283,8597002489149686866054),(285,4058770141607484596265),(288,1139547059999326328),(291,9335065926671711387780),(293,262474118076930293647676858374),(294,123157450399897),(295,56630687752199),(297,7674638256168789745806),(298,981897982155816976),(306,56631627014151),(308,17114800360),(312,1806001728584532012),(315,62128782958640),(317,104466222547097),(318,1148541611312332840),(319,12483674284),(323,454889953395154949),(327,508967235126427693),(328,1148548761964494911),(339,15369732311),(345,30239925592079),(347,14765629588),(351,21103786607840337021428047131567267860),(358,131957436235919),(361,436871705521192977),(364,114362968227976),(369,4132561606655657517102),(371,7674633757517434462344),(375,8892267488468502978696),(377,571987392802971689),(382,77380144857964063808102545),(390,32040297760945562395926534),(391,8523702366),(422,130298906689572),(423,104465886920854),(427,1107989974220185750),(432,441397847553171511),(434,91811972677640),(436,4649056922774018572332),(437,9445872513898734149806),(439,9335065931073785004166),(441,138553096519884),(442,1108009767241474203),(443,1148554260529291384),(444,311994441502579288907440308268),(450,1139536062601142440),(460,1153060605110067360),(469,12819292332),(470,140200551833772),(471,140200551760044),(472,59849059631501881341321236),(473,1153061707843035311),(475,631416523462150734003139920014),(476,572008833883758630),(479,314467601055266492132563820548),(480,53327991848980),(482,76473081297118853446950937),(485,391851654649405465),(492,80273342496835),(493,132506520838351),(495,9408979015303471235096),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(502,178125984538628),(507,70126147164335738092437637),(509,125908712800453),(513,1468229559387799623),(514,1468220762757849094),(515,1468229558850871302),(523,9445818463007429755049),(525,1139534415682830489),(526,1035945575865442438),(540,1139548159779504309),(546,15053020595190753755202),(548,112709740839044),(550,391843407708028953),(551,113809252466820),(553,123615875086332472095555588),(554,120406322233476),(555,1012666085185398941849200246788),(556,224307217989731),(559,53332622811168),(561,3394565743465719873556),(567,140754468610253),(570,1153060606586691772),(572,84122774044726),(574,1035950524204638342),(580,62129655373872),(582,172882053737953332913438674053905055424534),(598,69825297104955),(605,69826370846779),(610,8302034753246746378385),(615,9445818456959310471328),(619,139104395993248),(624,1751949738842415122),(641,139104395993241),(648,1004350551162929174),(651,122060220711062),(654,7933032305682778628231),(659,441403896880578610),(669,116011228913830),(670,92919471218838),(671,1044962120297414791),(694,1148557009375191221),(699,15369732244),(703,140203236532405),(718,77380661434286143938682932),(720,436900847076114449),(723,495452587550883862),(727,1139537711532589110),(730,8892375605650314944687),(732,213861857525859),(734,15436906723),(736,4501496501875354517541),(740,9408979020803647176885),(741,16980582625),(744,1153060604975775897),(757,1107986125593895081),(761,1071984270166769830),(763,1148557009912176828),(771,16711999657),(783,999908529421893767),(788,56631426015279),(789,555394991147974567026202939902962109530118),(790,76775645023108765901193351),(791,1139532215585521718),(795,110016382110509113201205268),(796,1639370194458083372),(806,2150175606465544500002193808932908),(807,1080994217999302828),(808,1135039063399170220),(809,633901471333153050184327495884),(818,9408979023553701462238),(819,8892375587506359509128),(820,13503584176538181550126),(828,9408884439714383716527),(831,1144046262788341966),(832,633902378470275652120437309614),(833,1144046262788145326),(834,1144045712428351662),(845,633902378470253128615815995445),(846,391858250309730311),(893,1769983931044282426),(900,1144052860663341242),(902,1148555360443678942),(913,9297848146915528572982),(925,1153061708313116862),(926,125355601207437),(932,17114800369),(939,132506252124329),(948,1153045214430617760),(949,1751936540138848260),(950,53332622934041),(951,1769950938648330244),(952,1787965337157812228),(953,140750106255527),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(958,7748447747163028619411),(959,19948751844240868136501252),(961,3252489),(962,1765480327390117934),(963,3350793),(965,129757943210148),(966,3318029),(967,17114521753),(968,3186959),(969,9150553446643296927864),(970,454917440850173957),(971,25994340200031293565616132),(972,3252503),(973,9335079445721897148584),(974,1153060608666992819),(975,3350807),(979,3219749),(980,3252517),(982,3350821),(983,3186983),(985,3252519),(986,3285287),(988,9335092931777203462169),(989,1769972931565568044),(990,14352044320389790793794),(991,1783483730447679532),(992,14499618272979467206722),(993,1819512527466643500),(994,1842030525603495980),(998,1148557009375445207),(1000,3350833),(1001,14794766178158820032578),(1005,3350847),(1006,626464157735029014700755763281),(1008,17248010352),(1009,3252549),(1011,3187015),(1013,3252551),(1014,3318087),(1016,14942340130748496445506),(1017,1824007332880343058),(1018,14610298737421724516418),(1019,1801492083522560018),(1020,1837518131762454546),(1021,216060880781411),(1022,633902076238798221663745851444),(1024,118203875909655),(1026,138554573168781),(1027,1040435979809554582),(1028,3187055),(1029,981902929958592644),(1032,1026940575633997924),(1033,8781695141208258961583),(1035,80273342496875),(1036,756685010740740136),(1037,1026900988382969956),(1038,138548264091780),(1039,1153060609606778989),(1040,1143994578694602878),(1041,572024229194244175),(1044,1080944183911415920),(1046,140750106321072),(1047,963850593599782998),(1049,238718270792957957),(1050,819735405523927094),(1051,1035908187637710950),(1052,684627416702812184),(1053,1008886589873487968),(1055,1139511323186823328),(1059,74357129229057803246780548),(1060,140204713033911),(1065,342311506240749574),(1066,138549606400054),(1071,69822476669742844266422359),(1075,5839020087),(1076,810728206269186100),(1082,91816603738182),(1087,136904097587350),(1088,140204712960173),(1089,1153061709319905511),(1090,1062975421308764293),(1091,54429382639636),(1092,17114833145),(1093,140203907317905),(1095,1080924390957080656),(1096,13745237663752),(1097,1153024870512271505),(1098,84122707042440),(1099,76776124638485470688051287),(1100,127008022667411),(1104,486444288650321940),(1110,4501469469831491633191),(1117,486444289657053225),(1123,810717208602132532),(1128,139104396026004),(1129,454900949786730537),(1135,626467482318178671047025082455),(1141,139103321620614),(1143,2150185501824502583400235148558340),(1145,2150098844208105591415721020260358),(1147,132506520920200),(1148,1153045213625311392),(1149,1085494518890414276),(1150,1117012568181407864),(1151,1148557008703782936),(1153,8560329705973257527462),(1155,1116972980930379896),(1157,172882219891462709547683604692234089562132),(1159,1148541615004549255),(1164,1134991228535906436),(1172,831924723608170158328480210953),(1179,1139534412930949280),(1185,17614360255194815450199064448174727207),(1191,83571339853848),(1193,1153058405952585881),(1195,67627347927078),(1197,1130473333042503774),(1204,463924093772251215),(1205,17114325164),(1206,69825297276990),(1207,1148541614803255456),(1208,1148536116574019782),(1209,1416241616446957777358985134688689933623803908),(1210,572007736318550042),(1211,67624126308374),(1212,3984951616472533508132),(1213,51682885394454),(1214,9445872508401713160340),(1215,34088551882774),(1216,1153061709319864540),(1217,6752183940748373975134),(1218,71335183677961894102401192),(1219,84122774044758),(1220,123709488226454),(1221,9335183005420965167254),(1222,14094344325),(1223,140203907260576),(1224,32988906012697),(1225,1139548711078707320),(1226,1062970468540071960),(1227,17249017952),(1228,16912752736),(1229,1564844),(1230,10268885128),(1231,60480052568134),(1232,140204712886460),(1233,120960373399705),(1234,136350247354464),(1235,17249017982),(1236,12950091770787864870978),(1237,12064648055249806393410),(1238,140204712886453),(1239,17114603740),(1240,140204713124072),(1241,17248010360),(1242,17181909161),(1243,1153021568218480680),(1244,140200014946439),(1245,1139543212245663940),(1246,1062975421309026473),(1247,9076843046387410722982),(1248,968378385771675798),(1249,127008023134358),(1250,572017632124526614),(1251,15101214925),(1252,1153061709319864508),(1253,122060220317831),(1254,1148557008301686972),(1255,1764772674006149489202814628544516),(1256,17181909233),(1257,135802303979668),(1258,12483698857),(1259,1153061708514443439),(1260,1153054010859290784),(1261,30240126828564),(1262,936862535100989575),(1263,136905774579798),(1264,756688860037414952),(1265,77380661434357062438674484),(1266,16712007863),(1267,16711606441),(1268,9445872508951536042172),(1269,1143998427991883828),(1270,1080948033208582196),(1271,262470492037476332793191841836),(1272,77380661434357062438674485),(1273,17181909207),(1274,968374537145360519),(1275,17181909175),(1276,12617949331),(1277,109413554888838),(1278,16712122537),(1279,1153054008510218409),(1280,118210855846020),(1281,1153060609606779061),(1282,140754602557593),(1283,14765711508),(1284,1148518522240204950),(1285,12282306695),(1286,1148557005348479124),(1287,1153061709319733421),(1288,7674566190327542120583),(1289,140750240579633),(1290,105015844151461),(1291,135254360342663),(1292,572010484829126688),(1293,855784546259771542),(1294,42540427933789897493993193161370279977),(1295,1153060607592603709),(1296,69825498669118),(1297,968374535467376775),(1298,9335052421375286984858),(1299,7010483406423381401742),(1300,84122707067016),(1301,2089209),(1302,1153061707440586905),(1303,572019281996005438),(1304,125908846813337),(1305,127005405552775),(1306,77380144857964063808397509),(1307,77380587593332631719485609),(1308,9371635123209427206198),(1309,132502493905032),(1310,98409981984790),(1311,32989040254996),(1312,9076816019291618558130),(1313,8560172009060684734484),(1314,87971199107217),(1315,135254830145686),(1316,77682819070750989487849650),(1317,454896551270432809),(1318,127558718603428),(1319,8301967182756507205777),(1320,81917643235364),(1321,572010484829143110),(1322,950329346873811014),(1323,34088551882790),(1324,9445881522749001547998),(1325,116010624778388),(1326,103366375415956),(1327,74357424264358147099312296),(1328,76171182117838041390874820),(1329,139100905971886),(1330,454892702644117542),(1331,77380144826425120776323206),(1332,32989040255012),(1333,11990861078954968186946),(1334,9076766473646994022553),(1335,1139538264443338957),(1336,463926291520200745),(1337,1107986125795016852),(1338,9224412492627606724791),(1339,4686022496006487916625),(1340,51682885427219),(1341,66498668197759851270840341),(1342,441397847418920998),(1343,633898146676441616215547707565),(1344,391847256132993049),(1345,1148553161084747948),(1346,140204578291884),(1347,4685909891719534927897),(1348,30240126844950),(1349,29139205824520),(1350,118210788319255),(1351,508960090515308561),(1352,114905475416096),(1353,436871705521209361),(1354,57430728728248709164507156),(1355,77380587633869427754893516),(1356,103366375415972),(1357,1139537711398584407),(1358,56628540219439),(1359,67627213692996),(1360,29140413874201),(1361,141304358969456),(1362,75318694191124),(1363,103366375415941),(1364,99517749108884),(1365,14765670421),(1366,1139537714687156393),(1367,69825297104947),(1368,391858252256043033),(1369,30830818381368988665061396),(1370,70126220757660545743331415),(1371,7895855029175781105673),(1372,247720521641435143),(1373,104466222547089),(1374,81915763957782),(1375,140754602655920),(1376,9445881522749001547966),(1377,117658549403664),(1378,238708374114467845),(1379,4685914399718014181426),(1380,391851654179504153),(1381,1044961022799282309),(1382,53332421533776),(1383,139103322169540),(1384,98410317651988),(1385,572010485164728400),(1386,121502545084448),(1387,29139205824534),(1388,572010485164728352),(1389,1107989974219931699),(1390,120960373522453),(1391,9371909852130196578344),(1392,999887088206897294),(1393,14429904991),(1394,572019281996005414),(1395,92919471218836),(1396,67103426624814251081146510),(1397,15089828501747556081668),(1398,8264789916147530276873),(1399,17181909223),(1400,14430011540),(1401,1121500773102272665),(1402,633901772789718529926966452265),(1403,74357498236005667501957255),(1404,9445818464106941358256),(1405,74357129206533206764601396),(1406,60480052420678),(1407,495452589698629654),(1408,17181352081),(1409,9445872513349582291125),(1410,508967236468842544),(1411,1153060604975915181),(1412,1108018014988288207),(1413,572024230469492830),(1414,16712122593),(1415,1108003719121903763),(1416,118210789040275),(1417,1107986125593870486),(1418,9150553435095270719608),(1419,2028404386586195586886435954900998),(1420,12685058222),(1421,68915523947024902800834660),(1422,60480052568102),(1423,981902380337037398),(1424,16712122597),(1425,1026924081684324520),(1426,1144046262788087982),(1427,22542538678277),(1428,454893802491289620),(1429,8486452634044358377606),(1430,495452588557656105),(1431,4685981958109665878057),(1432,7181320242),(1433,436900846270357521),(1434,990891434092576900),(1435,572024780225306694),(1436,140204712976573),(1437,1153045214430601376),(1438,1153060607928934560),(1439,1153060609605869629),(1440,140753663131808),(1441,1153045214095081632),(1442,70126147096801536703266948),(1443,609136019573621941037767655577),(1444,32946918338680239438708780),(1445,77380661420841874503426226),(1446,574473998380395573308752715798),(1447,1148557009375109293),(1448,87971199107205),(1449,135800424702085),(1450,103366241173657),(1451,9445840951864884322464),(1452,16174760113),(1453,17181409425),(1454,135254830145559),(1455,139104395649184),(1456,633902378470248625024578281678),(1457,139104999973052),(1458,633901773564580919047032856745),(1459,1153060608667295932),(1460,140200014921894),(1461,990873288660639780),(1462,9445872513900143747260),(1463,463901001410486280),(1464,9076843046387410083975),(1465,77078097622773475076047017),(1466,115461875736729),(1467,124807187701924),(1468,124806717800596),(1469,1013430327111630998),(1470,9445818463005818871968),(1471,1148550411030290613),(1472,12148088965),(1473,9372026932528314458153),(1474,1153024870982221999),(1475,1031423832416747653),(1476,1108016912255041711),(1477,9445881522744773197999),(1478,77380587534761645630202024),(1479,62129655373895),(1480,572019281995890736),(1481,1040435979809603759),(1482,1040435979809628310),(1483,572019282331623472),(1484,9408965512753543889007),(1485,1008890439170834528),(1486,56631627399206),(1487,100617462030469),(1488,626464157735029014700822872144),(1489,8855121781692070961176),(1490,140200014946454),(1491,1071978770998018193),(1492,140203907670193),(1493,108313439436965),(1494,16846127300),(1495,1135039057156775977),(1496,8855464055267173736489),(1497,140752589291692),(1498,9076653868811560345735),(1499,139104395649177),(1500,16980091054),(1501,756688860038086696),(1502,9445881518900173586611),(1503,12282282134),(1504,77380587633865579531305157),(1505,56631627382820),(1506,1153054007906115744),(1507,1130533264211607716),(1508,77380587570812985120686244),(1509,77380661375799826956157078),(1510,15503908959),(1511,140754200363223),(1512,16712007895),(1513,1085491218543353992),(1514,15369183379),(1515,8855473082259450224692),(1516,125908847050900),(1517,1139511323186798761),(1518,633901773896658357116427010258),(1519,6752265019837868179496),(1520,139103322169477),(1521,508929300297359377),(1522,108309143937125),(1523,139103321907345),(1524,120960373129285),(1525,1044962122512277637),(1526,1153025970829394065),(1527,103366241173637),(1528,9445872501801488810144),(1529,1080994217999302821),(1530,1080994217999442085),(1531,77380587620358628872519861),(1532,2150190453584585897409895756611588),(1533,9445881522749001416894),(1534,77380587534779238151790760),(1535,1153054008510218385),(1536,12483698833),(1537,15503966423),(1538,14647012062339038109700),(1539,4685981958111746252841),(1540,140750106321049),(1541,1085494518219407496),(1542,123314603042287727034376258),(1543,138553499295951),(1544,1819512527668027438),(1545,9335079409980520824886),(1546,1117025213370474616),(1547,508967237811044429),(1548,1130538760830238870),(1549,1153024870511534113),(1550,819752446477123600),(1551,17593863831557),(1552,118211393142934),(1553,495452590638030889),(1554,140754603065566),(1555,990891435770577044),(1556,463924642386993193),(1557,100616052613255),(1558,140202162667727),(1559,7584178224),(1560,9445881516150992003248),(1561,968371786755506323),(1562,837769598127751184),(1563,125355130912784),(1564,25994340335139282386731012),(1565,14094467093),(1566,1823994134646661126),(1567,508963389318750249),(1568,77380661434360918045065336),(1569,14429905077),(1570,47832917008403),(1571,34088551653395),(1572,88520819679252),(1573,69825498669088),(1574,16577495188),(1575,77380587539282837779161236),(1576,108309143920676),(1577,16980263117),(1578,12818825270),(1579,1080994217999442092),(1580,633901773527669406605499433105),(1581,77078171589914098054824056),(1582,572019281391763503),(1583,5903647236796637847588),(1584,70126220505421030774726681),(1585,7674777876553801015436),(1586,8191210140627239051399),(1587,104466222629009),(1588,1153060609002873020),(1589,17114833111),(1590,21103644531929143198848045331077283846),(1591,9445872508951535780027),(1592,7181475876),(1593,9335097462319832539309),(1594,69827176046639),(1595,9372085527155850346583),(1596,279807395833728110513388732462),(1597,120960373399685),(1598,1117015317564457080),(1599,1139547059596484728),(1600,139103321882676),(1601,9335083949869669654692),(1602,572019281996062790),(1603,69822679752751),(1604,9445872508950931800224),(1605,1144034165945630846),(1606,77380587633869974691815598),(1607,1148557009710989502),(1608,1153061704957296800),(1609,15090008677071282683943),(1610,17114521783),(1611,103366375375008),(1612,77380587620352029118341288),(1613,15369691284),(1614,103364830945329),(1615,140204713017532),(1616,9445818463005818880111),(1617,252569087675446006927650267140),(1618,121502545199136),(1619,81915763957768),(1620,9334737129807878193176),(1621,3911173669917072728105),(1622,1108003719927611575),(1623,33853944744784538091667500),(1624,463926290647785513),(1625,968378385771700374),(1626,77380624248099210146070544),(1627,1144011620587798544),(1628,1135006621900095622),(1629,32038969464754120205443078),(1630,122408425186410819356295234),(1631,119688342092277903713206338),(1632,33853833920188962826453008),(1633,486444287844851717),(1634,69825297096763),(1635,277330608654923736974124138512),(1636,1153061706366836926),(1637,247725470584791078),(1638,1135025315879510148),(1639,906210194089666827543604756526),(1640,91816133935174),(1641,454892702778163205),(1642,463901001746030614),(1643,56631425687559),(1644,743156063674769425),(1645,59380540940324),(1646,99517480599700),(1647,463924644199129120),(1648,224305472905220),(1649,1080983771162443888),(1650,139100503318676),(1651,486444291670548557),(1652,14429888645),(1653,178126320082948),(1654,135254360342735),(1655,8412530502476195242009),(1656,609136625549358428175966994566),(1657,127557309087877),(1658,77380661380308928101482672),(1659,59380540940356),(1660,1153061709319864501),(1661,139100503318692),(1662,115461875736723),(1663,9445881521099197178046),(1664,1153061709319905485),(1665,633902378359595187678180262094),(1666,7674638264415596716172),(1667,1153061704957354160),(1668,141299458900022),(1669,4685981960860659916841),(1670,9371914346387263750270),(1671,2150158270771006118223683948429316),(1672,96114288681857373186736174),(1673,463893304023654407),(1674,108308808376356),(1675,8154348193072454975652),(1676,1468220762757849127),(1677,76775645059172200757969032),(1678,463901001544548359),(1679,144296838723706290810476723457673614475268),(1680,56631426162767),(1681,7248584771),(1682,98414478770258),(1683,7674638256168252850309),(1684,1148539962044891176),(1685,88255311515560969450618884),(1686,2040049),(1687,463901001544704022),(1688,104465885880343),(1689,1148550411634647238),(1690,515044718053547161498814652548),(1691,1153045214564835488),(1692,140752589545632),(1693,139104932864183),(1694,87971199107219),(1695,99516540985477),(1696,139103322013844),(1697,9445872513900143747292),(1698,9445881522745243041965),(1699,107764287692953),(1700,119859452272786),(1701,3505273226209220026406),(1702,139103322128580),(1703,130298906689604),(1704,9334903782242725838983),(1705,140204712583328),(1706,1148557009711120574),(1707,16980582646),(1708,508966138030718993),(1709,950343643813716100),(1710,508960090381033489),(1711,87971198992519),(1712,10268844167),(1713,140204713017569),(1714,8560320698774741164228),(1715,1049447026616762533),(1716,87971199090823),(1717,84326745359715936150102082),(1718,8412530547011919970436),(1719,172882219891445379294602827415091591757868),(1720,120960977502356),(1721,454896551404675113),(1722,1153060607928500248),(1723,990886487297138836),(1724,815243901531111464),(1725,1121500773102297223),(1726,1139548159443050557),(1727,454892702778335252),(1728,9335079391288017813558),(1729,97314363261036),(1730,609123930057148854216512536616),(1731,16980582615),(1732,572024230469419087),(1733,98967322140813),(1734,16712122599),(1735,14765711556),(1736,8523220013702877814871),(1737,74357424264358147300638888),(1738,53198824209243672341971077),(1739,15369732306),(1740,3800452665381587591190),(1741,55531914371117),(1742,423386197419933721),(1743,1153045214430232721),(1744,33539064520742),(1745,1153060608667254995),(1746,9224480049372071608498),(1747,14765670533),(1748,53332488618009),(1749,103366241026201),(1750,53329870921750),(1751,69521499588933697965695072),(1752,140754468282521),(1753,633901773896658352168423358617),(1754,7382818883),(1755,9445881516150320775343),(1756,1153061707239112815),(1757,81917643235378),(1758,1108003719927685270),(1759,120960373170323),(1760,15503909014),(1761,15369142419),(1762,9335083949318839926916),(1763,1148545463832297679),(1764,391843405828882440),(1765,9445881521099398504670),(1766,69825498636355),(1767,9408979012556504359090),(1768,9445881514501254799550),(1769,1135039063399170237),(1770,1148555359906676919),(1771,10268885140),(1772,55529833930793),(1773,15369650324),(1774,74355948493288903081893908),(1775,10268868744),(1776,92919001432212),(1777,56629345574953),(1778,69826572509251),(1779,9445872508950931742893),(1780,1153061708313141438),(1781,1153061708312993982),(1782,1153061708514320574),(1783,14094540948),(1784,139100503318681),(1785,9482765972356721746068),(1786,9224227824150620029075),(1787,391847256133115929),(1788,2804215865172004241414),(1789,123708817047700),(1790,135254830145734),(1791,1108007568553951367),(1792,1107989974488637606),(1793,1080994217999245484),(1794,77380144848956864620781744),(1795,136904097587335),(1796,81917643251765),(1797,114362498031749),(1798,1108003719927357575),(1799,16980304077),(1800,6308945987),(1801,1153045214429700177),(1802,140752589652175),(1803,62128917299217),(1804,423386197419933718),(1805,508960090515251217),(1806,121506840191070),(1807,14430101639),(1808,1144046262788145329),(1809,103366643851428),(1810,131957302001805),(1811,1040435979809603750),(1812,8818588628804915822788),(1813,9408911461862038323398),(1814,2576128490155799620174094440783916),(1815,15504023716),(1816,76473450461726243993059496),(1817,77380661294717437517594704),(1818,981897982155882520),(1819,99516138307731),(1820,123709689569415),(1821,423386197889835030),(1822,423386197889835033),(1823,104465886920857),(1824,7600914342913118437519),(1825,135802840621203),(1826,1139547607070408852),(1827,8449626711987856973988),(1828,252559716987521837668862312452),(1829,1153061709319626935),(1830,139103321653272),(1831,423386199231766547),(1832,990907380098572422),(1833,138003474841748),(1834,9408979023553701068989),(1835,47832447107091),(1836,4058747620857078947877),(1837,53332488618001),(1838,62127776063527),(1839,122060220711065),(1840,572019281391935567),(1841,279807698028289527123580387394),(1842,122060220211335),(1843,2292162378722577750530310229311524),(1844,69826371084375),(1845,572017629976780822),(1846,3691814522013416333674734516510724),(1847,2576128491667288936085707345477676),(1848,9408695262138332397718),(1849,262463237744553761983627837444),(1850,8412679160296561352741),(1851,792726454156722215),(1852,8892402627796626940069),(1853,1153051809486839968),(1854,262460819745340580137078677510),(1856,1008926177124515936),(1857,262474421489161483201370275844),(1858,122060220588179),(1859,1044931881915957381),(1860,1153060608667254963),(1861,119687567288493311217205314),(1862,14765203589),(1863,120960239321221),(1864,135802303979684),(1865,391843405828792327),(1866,508967237542346769),(1867,15503908887),(1868,1153061709319880887),(1869,463904850171043881),(1870,4685972946511357853718),(1871,100616052613267),(1872,87971199082632),(1873,463904850170945558),(1874,4501446958981254275122),(1875,1085497267938148548),(1876,3800421122591875735577),(1877,454893802491289625),(1878,1153061709319946447),(1879,14610330271413866733609),(1880,16711983319),(1881,1139543212245418148),(1882,17181909221),(1883,279808000370424893023302664236),(1884,55528894382085),(1885,3800452665381587591193),(1886,2150098843603716468584700197396484),(1887,486445391383273513),(1888,2804215876716876439558),(1889,2150158270771006118239079124811820),(1890,53327991832584),(1891,810742502202318997),(1892,76473007717346079250292900),(1893,77380587633869427754885324),(1894,83019436843090),(1895,572024229798355023),(1896,1008927271266549812),(1897,463926292795170823),(1898,572019280922157135),(1899,17613609726801645310645872814238875652),(1900,15101255863),(1901,441397847687389234),(1902,6752080350259691896919),(1903,4501446951832817950759),(1904,1143995677668720692),(1905,9372085538152712339582),(1906,71335072983970160288530573),(1907,140204712902839),(1908,141304223744096),(1909,75319768064038),(1910,29140078370836),(1911,1153061709118423223),(1912,1008896482927362100),(1913,9482765963555997745204),(1914,999898081778909236),(1915,77380587593330983257538729),(1916,1085497268072390852),(1918,626467786025566774630070681732),(1919,1992356458997481521156),(1920,906210194089666827543739220009),(1921,132502493905049),(1922,138548733993092),(1923,10805313560),(1924,119687825601463185150787625),(1925,981897982156111924),(1926,104465886920839),(1927,981897982156128310),(1928,76473081297118850762317849),(1929,1031427681043259561),(1930,138553566380241),(1931,1035947774888738918),(1932,936857587298934929),(1933,9408924967160610463913),(1934,141304357847136),(1935,9445872508950931800238),(1936,1153061704487477408),(1937,140204712468633),(1938,1148557009375109289),(1939,981897982156013608),(1940,123615875086315979421130761),(1941,90716957876322),(1942,8744801638765108428936),(1943,633898146381262183640384176297),(1944,508963388110798895),(1945,860244157368016937),(1946,684628510845075480),(1947,1040435979809603753),(1948,22972136493605244360753158),(1949,1008905832266203190),(1950,139103321907369),(1951,125906229469320),(1952,1008906931979452512),(1953,572024230469156911),(1954,572019282331172911),(1955,574473093752453557095543177385),(1956,10884056434532395089986),(1957,8449545643346273575048),(1958,119688342092259209330933804),(1959,9445818437715709345952),(1960,58829375463477),(1961,1116993323036344440),(1962,628947897750361596845895303334),(1963,140750105337889),(1964,1116976830361927800),(1965,1139532215585505332),(1966,391843406298685460),(1967,1117016417612955768),(1968,77380144848943670346776751),(1969,132506520756388),(1970,10268770439),(1971,508967238280519717),(1972,846776247426293908),(1973,495452590436704303),(1974,508963389318815791),(1975,9150233644884560715857),(1976,1416263392358769792344743484112211940961566724),(1977,72544293960483971649290372),(1978,132506654990502),(1979,1112515014659842217),(1980,119860459266183),(1981,9335065932723052249140),(1982,109407715909714),(1983,8560325195776425787526),(1984,626473529050466816413817823404),(1985,114910844297324),(1986,129757741392005),(1987,1112516666678870180),(1988,1143998428126150782),(1989,97314363261008),(1990,311992928758700120052307689494),(1991,9445818463007429730480),(1992,7674777876553801015432),(1993,1153024870982221996),(1994,77380587588826834210087065),(1995,9371635123210366779518),(1996,628941247846615889804503761046),(1997,97309530816520),(1998,633901772789619450735701172265),(1999,55313042229327396019560530),(2000,140204712960191),(2001,633901773527709959895349821600),(2002,9445881522749001294014),(2003,77078355516860199715905577),(2004,1139536614974398628),(2005,633899657538379061644565561512),(2006,262463237818372264576912883718),(2007,77380587498685011130130452),(2008,140754200477925),(2009,8560221604188903317640),(2010,140752589668572),(2011,16980336836),(2012,1044961022799421573),(2013,1085463728806428817),(2014,9445872513900143411376),(2015,851279296895164548),(2016,9445818460808339382448),(2017,74357498236005667501695111),(2018,1044937379474096264),(2019,1080995317645164721),(2020,140749770711193),(2021,1139537711600148649),(2022,22541666254865),(2024,1139515721367593129),(2025,572019281996046430),(2026,77380587516747242355327072),(2027,42540468506036440181667375671564214313),(2028,77380624540868921126797412),(2029,8855126288046182400112),(2030,9445872508951535780017),(2031,8892407130847169839230),(2032,38387564236863727164506116),(2033,4649056922774018629678),(2034,932333093527847048),(2035,1153061709319430239),(2036,423386197420032007),(2037,100616052613256),(2038,55314555074038113298841640),(2039,2292182186367927534890498210152492),(2040,172881056005568493751888534610895322628102),(2041,32946918338681888840368172),(2042,391835709717291015),(2043,9445872500152154193972),(2044,1067422938258866223),(2045,77380587633869427754893521),(2046,77380661434356521609126057),(2047,8707894651363545030829),(2048,70125372275003635812999190),(2049,4095636590559383044100),(2050,9408843900169234055220),(2051,1139510223205376148),(2052,42540468506036443022646111956403675189),(2053,1153060607929049248),(2054,124807321936022),(2055,127006948868228),(2056,436896996302168089),(2057,9445872497403442348204),(2058,124809201172684),(2059,1153060608063275196),(2060,9076622340864987152534),(2061,9445881522748665430056),(2062,1080956828496298008),(2063,74961813071865716085694484),(2064,2576143350272675380538253164937232),(2065,29139474219027),(2066,391830761445163027),(2067,391830761445163015),(2068,21103725760611526509206193100902744108),(2069,1067408640581115924),(2070,77380587588826833874542796),(2071,9335092958720138051752),(2072,1139532215585407016),(2074,76471199377912325420539956),(2075,77380587516744492501966873),(2076,74960115971435126545883161),(2077,76471310283556749046374424),(2078,684626314707345432),(2079,140204712976604),(2080,77380144830941916288123055),(2081,77380624540863419407794192),(2082,120959433744517),(2083,1044961022799741061),(2084,1139547059931512928),(2085,77380587498733948458238097),(2086,54432134520902),(2087,139104864895072),(2088,4685909895568966672416),(2089,5152358494115383233896728318353433),(2090,42706317420223187500473613957657051140),(2091,5192925808548234784156581156806709),(2092,1040433780786299047),(2093,2150150839503402592752539382579225),(2094,23386858736340463063180403049476425278673062895648),(2095,797192662938886182),(2096,42540448193900558555301092174361600025),(2097,436896996301938708),(2098,5152358494113796683296500263231513),(2099,860239211713191958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f4446c1191525 0x2ffc45a885d0ffa 0x233c1c4859113fe 0x3bee0f283329cff) (w 0x164475d87fd129d 0x22d41058b9d1a96 0xe9464686c91df6 0x39fc1c7899b0736)) (q (w 0x17623fec8cf0712 0x1ff47ec4c8d9a2e 0x3bea3fec8cf0712 0x27fc7de899b0d92) (w 0x2fc268bc38905f6 0x2a4c8214d4b836e 0x16fc6a5887d0232 0x155c7ef4e7f916a))) (q (q (w 0x27a47ee86a50a9e 0x39fc49f863b0bf6 0x345c1c487fd1296 0x7f23fec59d119e) (w 0x1742583cb071fba 0x2fbc5834e7f836e 0x345c67d8311105a 0x25ac72a4b078712)) (q (w 0x40444304e558716 0x3f3e25b884e9f7b 0x541f3810d09f5 0x191c1fd80170022) (w 0x185630a86e89fb3 0xc1475f8b3f1495 0x3bdc37f83fa967f 0x1bfc6714ef79a86)))) (q (q (q (w 0x2a5c23b84fca067 0x1c62821c6fd1302 0x2fce19d86c917e6 0x22944918ebf1249) (w 0x2cc7d65069917e 0x1b1c50e506b81f2 0xfac45d4a1d95ea 0x1c7c363863109f6)) (q (w 0x3bc50e837b0e36 0x47465d4a1d9f5e 0x41b618282f313b6 0x2ee4835c2a920d5) (w 0x41be478893506f6 0xf540d5905b1e0d 0x229449388ed1336 0x2d641c5837b117e))) (q (q (w 0x41c65dc82a90706 0x3c1c1d08df711ad 0x3f741e783d7071e 0x13ea838c8bf20e2) (w 0x3d82839c5d91d8e 0x3d861c18bb916b2 0x153c7408c991f49 0x34041c489ad0ada)) (q (w 0x33ec5f781fc8adb 0x2ffa64cc3890622 0x41d60d6884d1336 0x16fc34383891fa9) (w 0x275e2c689d69fab 0x2fa83bc1ab1579 0x280c363838917d2 0x2fa65dc8f1e817f))))) (q (q (q (q (w 0x874193830511ad 0x19d44cd80b1059e 0xdec32080f91d02 0x1b1c272871b0e2e) (w 0x2fa413982fb09ee 0x19d66d8886d117e 0x28fc1bd907502a9 0x3c7e5f482730232)) (q (w 0x235c1d590371529 0x22fc5f482731e3e 0x36c4436867501de 0x306c0aa46759a2e) (w 0x3a0254ac1191bee 0x3bdc60dc54f0aae 0x37461d38dd09e3f 0x3ff4436818911ad))) (q (q (w 0xc2c73950799b62 0xd2472b824f1eda 0x82c2db8cdb03b2 0x33760848cdca0f7) (w 0x3eda83ec55b1c75 0x191c740907f87e6 0x42064988c1b1302 0x43c783858d1795)) (q (w 0x82c1828ea90692 0x421632a8deaa107 0x2d5443681190b4e 0x1b0c84188bf0712) (w 0x3e9436d89250416 0x420472588d7114a 0x420649888811f42 0x40fc4d0837b20f1)))) (q (q (q (w 0x42044988c1b1da2 0x3dde1c48f769da3 0x21ba4b7c1c312dd 0x41ba83cc8611d7e) (w 0x41e40c4827d1d7e 0x23fc438508386f6 0x9f40eb8d8091ff 0x23fc07c8a3f0656)) (q (w 0x358c31887212106 0x9f62a989cd06f6 0x231c47fc11920f5 0x40fc4618cdb03a6) (w 0x226c46088c9129e 0x1c8413e88c51172 0x25bc4d68d630c62 0x9f62a986fd1ff6))) (q (q (w 0x231e45780831271 0x4400b83e71a99 0x106c2b8890f07f6 0x106e6b186470aa6) (w 0x365a487c20b1591 0x106c7ec896f89ca 0x106e2a989ad1ac6 0x5483dc3e309e9)) (q (w 0x1b1c083810108de 0x36cc4be85b31f2a 0x2a5a6d9c5530386 0x3e47d74f95a066) (w 0x2eb2841c9392067 0x421e1c48a0308ea 0x21dc7ca90831192 0x2a5a841c553115e)))))) (q (q (q (q (q (w 0x25bc6714ee39dc6 0x154c0e185b308de 0x2ee483588c8a113 0x1bfc38d843906f6) (w 0x253448088af0aa6 0x1b143639072a117 0x2d9c38b838b0712 0x422c67183fb0c8e)) (q (w 0x233a845c55310ee 0x10e41bd8bb920d6 0x24344ac85530e36 0x42360e18768a0d7) (w 0x3742847c5531c29 0x154c4e68bb90cfa 0x69407281769ba3 0x15f44cd80b1034e))) (q (q (w 0xe2c1c18bb9037e 0x10642fc40b188a2 0x365a116c67b045a 0x2c420cc71b0d8e) (w 0x3d442940b18aa6 0x2192848ca3f049e 0x42442e150939e7a 0x21c484990918b6e)) (q (w 0x1c84437894f207e 0x116c4e6837b0c62 0x358c37e8553152e 0x2cf483b9042a127) (w 0x1bf42a98a970232 0x170c22b8ce0a087 0x1ae418481df1a46 0xc9c1958d810d6e)))) (q (q (q (w 0x40fc79e88db01f2 0xdec6b186310e42 0x154c54b845b139a 0x22dc84990430dfa) (w 0x154c4d690431e7a 0x1b241994457a126 0x27361c48a0303da 0x154c37e8ffb1459)) (q (w 0x2bfc1c78db8945b 0x16a2691c1190796 0x1b0427d4d63897a 0x410e06e810c9b03) (w 0x424e2a9908d1b65 0xe2477d864f16cd 0x42562a98a970d92 0x3baa84bc4c90b51))) (q (q (w 0x2f047db4eeb85a2 0x368c6a64bc18dfe 0x368e2a983fb1fb2 0x341a261c4c311f1) (w 0x23e636f82fb1caa 0x143a6f3cde72025 0x348e08c8d230ab6 0x42661bd8f391495)) (q (w 0xeba2b6c56d117d 0x1221d7cded13ae 0x42644e44049871e 0x29c466d84670c62) (w 0x41b24ebc1d71da6 0x31dc4924ded90ce 0x21f48329060a133 0x1ff2830c8e7176e))))) (q (q (q (q (w 0x2c1c47347fd8d0e 0x2fc284dc8cf0ffa 0x42405f8e1d9c3a 0x38641a080eaa13b) (w 0x3ae16782030772 0x22721a0c1af10e1 0x169284fc89b160e 0x3dc57550a18a8e)) (q (w 0x406e80d88b4a147 0x13dc0b184e71ab5 0x2d4077810f214b 0x3a34644837b147e) (w 0x23c7c840b5836e 0x6c442090a785fe 0x150c818859f097e 0x158c7de81b7016a))) (q (q (w 0x2cac6df8818a153 0xf3c5ef88df1aa2 0xe7c1768b5f1d1a 0x1dea46fc89d17d2) (w 0x2cae2228cc700e2 0x3e40ad9025204e 0x158c2d1845f1896 0x22a42db8cdf17bf)) (q (w 0x150c46f800710c2 0x22ac44f86870b3e 0x226c85485630e42 0x6ac5af48dfa036) (w 0x42a444e88df1aa3 0x392246fd01b1136 0x13c1c980f70bc2 0x38f40aa8e19138a)))) (q (q (q (w 0x218408c8a87035e 0xc7c84f8a791a96 0x227c80d856311be 0x214c2a18f9c91bf) (w 0x5fc6dfc45f0b3e 0x38f61bd8b2914f2 0x155c64580af14cd 0x1c0db8c890a9e)) (q (w 0x38f42ad89f11296 0x32ac525811d06f6 0x75c638833d060a 0xdec3188978815f) (w 0x1bf40eb871b1302 0x36fc429819c92f3 0x2dac285869d01a6 0x167c2a18faf01de))) (q (q (w 0x3544069c1d708be 0x236a0cec9f111ce 0x1bf44eb8dcb1dce 0x2bc0ce855b20c2) (w 0x2bc2ce909a815f 0x278a057c8df0d0e 0xc7c84d819d863e 0x37b452540af815e)) (q (w 0x75c2b1830f060a 0x299e74690a493af 0x2a4053862f17d1 0x211426a808f019a) (w 0x1a1c5db81b1183a 0x3bc729462f8356 0x39a25b5cfaf0e2e 0x20f466382ff1942))))))) (q (q (q (q (q (q (w 0x12a434381b1035e 0x2dac2a1859b1a42 0x336c1f5863108ce 0x1c1a085b714e2) (w 0xc3c6e687210c5e 0x158c06981d7063e 0x18be054803281a7 0x1232069c9d701a5)) (q (w 0x275e2b1830f0232 0x4ac5b5c12507c5 0x30767468a6709fa 0xbb4644c3a507a9) (w 0x210a650c1b717d2 0x3c2c25481b1214e 0x150c2a785570b36 0x32ae0d5909d1942))) (q (q (w 0x11146a8d0a305a5 0x16dc6258cdf198e 0x218c003848d1186 0xc3c6e687210d0e) (w 0x36fe2b185a308be 0x32846df838917f9 0x32862b1859f0a86 0x32ac5f881af10c5)) (q (w 0x34c2b18ca10356 0x278a057c0af11be 0x21ba069c93f13e2 0x23c434389d7016a) (w 0x167c2a185a308be 0x2edc46c48df8ac6 0x328607c82d293af 0x21bc83783d3186e)))) (q (q (q (w 0x237c46c839f13ae 0x167c2a18be905da 0x2a440848df8ac6 0x23c2a78557019a) (w 0x213c05a82ff09aa 0x158c0d781b110de 0x237c0d58c130356 0x2d606988a70d0e)) (q (w 0x158c5499021150d 0x24d46a5886f0232 0x236246fc8a711e2 0x237e34388df160e) (w 0x237c4ebc1ab17e1 0x2bc06980b51182 0x2d67d38924815f 0x248c45288830ada))) (q (q (w 0x1b241d08faa81a7 0x235c7b087190d7a 0x41a425f8cb10c62 0x287408d8c1b124a) (w 0x24c449188a5063e 0x3e4208dc0af01a6 0x306c17f84d50376 0x1a403a80bf109a)) (q (w 0x15b60aa815901de 0x1aa41c786551cd5 0xbdc32184d517fe 0x15b40d69075109a) (w 0x21b458388d70232 0x46c45f83891a96 0x34c4988923114a 0x18047e040af815e))))) (q (q (q (q (w 0x46e1f9907281a7 0x1b14363838b0712 0x15b631d8d4313d2 0xbfc05484c704a5) (w 0x6bc0d888611082 0x150c818859f0356 0x2bc80d85630ada 0x1ab42fd905c9107)) (q (w 0x27c46458f611fba 0x15b42ab854f0c76 0x237c2ce88ce91bf 0x1a1c2cf85a50952) (w 0x1a6a46fc56d0a86 0x27a631d89c91c62 0x3f7c1e98f331295 0x131c35490611ec2))) (q (q (w 0x322c0d8885d196e 0x153c31d868713d2 0x237c0d5856d0aae 0x131c4f188ce898f) (w 0x2e140f9827e898f 0x239c6378fdd19f6 0xc7c0ce87fd0712 0xe447f8419d898e)) (q (w 0x131e182811d14f2 0xc9408e84ad18d9 0xc3c1828a79098e 0x6ac5be8bb8895b) (w 0x19547ee86a8898f 0x131c5b686f30e56 0xaa263c5630c76 0x131a150c0cb0542)))) (q (q (q (w 0x150c2cf859b0952 0x220c0ce85630ada 0x3f54838419d815e 0x29aa057c19d015e) (w 0x167c2d18ceb0a8a 0x170c0ef8d290ab6 0x16dc66d909119be 0x22d444d903f1152)) (q (w 0xdec44f88a71156 0xa8c327845b0c62 0x35540778d80833b 0x3a6446c896b147e) (w 0x23c06444c792f2 0xb0c43786931762 0x2ee481f8655059a 0x20c49f84c720de))) (q (q (w 0x11cc318837b118e 0xa8c327847708fe 0x15b636084f4898f 0x1ff6467896b1aaa) (w 0x1ff432a823b0d25 0x2304467903f1186 0x18c40ce84c71192 0x676151864f08ee)) (q (w 0x210411dcc011a09 0x6ac1c18bb90362 0x6c411d88428ffb 0x131c11dc3831772) (w 0x11cc0ce81ab0ffa 0x676151864f08fe 0x29c263c1bb0195 0x2ee442088839802)))))) (q (q (q (q (q (w 0x158c4578a8f0706 0x23c0e08b1a91bf 0x213c837886f1d1a 0x20c2568a8f11b2) (w 0x37342b1837b118e 0x2ee44418842918f 0x231c4648a8f0706 0x11fc239863111be)) (q (w 0x6742b182a30c9e 0x2ee47e4886e9107 0x20c25688d920de 0x8ec6e6856306f6) (w 0x67444181ab0ffa 0xa8c327847308fe 0x2bd4467419d8c62 0x3c9a11dc93f116a))) (q (q (w 0x1a2449c47fd98a6 0x168c1bd88c715ea 0x314c78548838ac6 0x1cac3fe8883118f) (w 0x1bfc1bd823b0ac6 0x260438b86c70de6 0x2d5c5dc48df833a 0xdec2568af511b2)) (q (w 0x237c0d588c712f3 0x8ec2b18dcd0ffa 0x3a2435e86c70dfe 0xdec0ce89810e2e) (w 0x55407b8d0e833b 0x6723fec1191572 0xaa0cec0af0712 0x231e60080ab0382)))) (q (q (q (w 0x2a3c2d188410952 0x130401548df888e 0x21044f1cc010156 0x1c46f81ab0362) (w 0x2c2c1c58bb91152 0x237e2b18447115e 0x2ee400388c71085 0x2f5c25484b70716)) (q (w 0x237c44185a31192 0x1b1c11d85630e56 0x1bcc38086fd06f6 0x210a441c447152e) (w 0xe2c5dc81b113c6 0x237c44181ab12f2 0xdec11d85631b9a 0x1bcc36486c70d7a))) (q (q (w 0x111c54b86fd0e02 0x676057819d0712 0x8ee1d3867d1bd5 0x220e60080ab0055) (w 0x6ac0d884a91082 0x8ec56f859f0b36 0x40c41c1838b1772 0x8ee2ab854309fe)) (q (w 0x322c7d38b391e2d 0x1cea463c8111e16 0xe2c5dc896b0cfa 0xc1c1548e6691bf) (w 0x75c5258bb90d6e 0x24fc48688cf12c2 0x15741bd88c711be 0x25e62ad85630ac2))))) (q (q (q (q (w 0x273a4f1c58d11bd 0xc14184897b01fa 0x75c525832b0d72 0x278c49f88cf20ca) (w 0x29da463c37b118e 0x3c2c52580830d66 0x273a4f4c81119c6 0xc244bd8149004e)) (q (w 0x75c525832b0d72 0x2ee24e7c4ad11a6 0x220e1c583831106 0x12a446484b71086) (w 0x24e44418fce943b 0x37344f48a1d139e 0x166c0d584a9118e 0xe241bd89790b3e))) (q (q (w 0x150c2a785570476 0x32420cec0af033a 0x6ec63148c78356 0x169425484b71082) (w 0x193c14c82a5118e 0x268423d85432062 0x412a4bcc8af1392 0x385c42049e98382)) (q (w 0x1a50ec8af13d2 0xe3c4548a1d17fa 0x1c6c379872f1616 0x25e456f88b5115e) (w 0x2d6c4204a1d89fe 0x28742a1859f0362 0x25e627f897915be 0x233a50eca7b1f5d)))) (q (q (q (w 0x18c43638a1d17fa 0x268438f871b127e 0x29de1d48e7a94d7 0x29ee0d589c90c9e) (w 0x12dc57acb5b10b9 0x1f8c6754b5792c2 0x31c4661845d1d16 0x22ee0eb88a11176)) (q (w 0x2df61d481b707a5 0x27243278299157d 0xa645be4b5796ae 0xc140768b2897e3) (w 0x6c442e8c5918aa 0x6ac53d893f119e 0x155c2a18b570b4a 0x167a076c97914d6))) (q (q (w 0x13cc71449d793ae 0x1b0c36d83390c3a 0x1b9c27f873b191e 0x155c4e4864f053e) (w 0x150c2d284a90752 0x6ac53b4a7b8ab6 0x155c4e4864f14f6 0x25e453580ed1c3a)) (q (w 0x418c07b877094ef 0x31547458c451572 0x6ec62c84b1071e 0x35740d7885d0b4a) (w 0x24344b08d4b129e 0xc7c2a18a7712b2 0x25e453580ed1c3a 0x167c45d85a481db)))))))) (q (q (q (q (q (q (q (w 0x22ee04188a102fe 0x24cc42789e9000d 0x1c8449c8b0b151e 0x29ae38d86f30ac6) (w 0x2a3c00389e91085 0x29ac50e88c917ae 0x1b1c38f86310e42 0x158c397838f0e56)) (q (w 0x13d24f4c71b0de6 0x6ac73d864f08ea 0x158c397838f13d2 0x1c6c37986c70e3e) (w 0x21dc547883c93d3 0x25e45fe89e894d7 0x27a6057819d01da 0x232253bce7b0c9d))) (q (q (w 0x170c0eb845d1ade 0x35ba53dc96d0b8a 0xa0453d89390962 0x1abc38c86310c9e) (w 0x1cbc510896d0de6 0x29ee2b1830f1b9a 0x195c55cc1af10ed 0x29ea5abca9b0682)) (q (w 0x158c2cf859b1eae 0x304e0d7903c94f7 0x150c2ab89d714f5 0x3b42b1897913d2) (w 0x33aa076c0af033a 0x1ad42e285c303b2 0x1f8c3f5819314a6 0x117c625868d0fea)))) (q (q (q (w 0x67668585630b46 0x136c4bccf7d0859 0x21c24ebcc53011e 0x2b7451f49e9a0f2) (w 0x3a64560889d0d82 0xa0c52884fa94f7 0x1a4c79382df09ca 0x1f4453d86550cfa)) (q (w 0x151425b8c0d07e6 0x22ac44f859f0b46 0x191c31882a91f42 0x3d9c58b4a519302) (w 0x93c32a832501ea 0x34a439d8305147e 0x26043188a510ab6 0x2ce444d88a90476))) (q (q (w 0x22d45dc83891f42 0xdec2df889f115e 0x40247eb894494a3 0x25841c48b391192) (w 0x3f43bd4a7b815e 0x29e41828a3f023a 0x15b62b68ac095bb 0x1a4c32a896b07e6)) (q (w 0x2b064c08631141e 0x30347a884db17b1 0x219c51f8add01de 0x7047468d3495bb) (w 0xb445024c59908a 0x237482d8864940b 0x392c2c28fd898df 0xdec5028c6f1dde))))) (q (q (q (q (w 0x2b7416a89810dfa 0x38442d1837b1582 0xa82502c59f0a8a 0x15b41668ac18376) (w 0xfcc7d08b391802 0x12a450288430706 0x260432385a3096e 0x30ac410456d8712)) (q (w 0x239c5ea8e8d0382 0x15148328add10fa 0x15b442e8389119e 0xdec2cf85a3096e) (w 0x1a4432a8c248adb 0x26c13780d4940b 0x1dec3c487a3181a 0x3d40e8876b001a))) (q (q (w 0x28fc192811d01fa 0x3625b84b1060a 0xb3406acc011581 0x16bc42283830e76) (w 0x164c25b800d18aa 0x15741bd8a050952 0x156c37e8eef000a 0x2cb428385a684df)) (q (w 0x3e84105873b0caa 0x156c13790351dea 0x260431886470712 0x28fc0778c1c84df) (w 0x164c7e488e68b27 0x233c832887d036e 0xdec13783891772 0x27ac770426f8ada)))) (q (q (q (w 0x29441378a7a8adb 0x32137c0af01da 0x15742d2837b10ce 0x237c787400d8b3e) (w 0x237c78547899dce 0x1e2400687a38712 0x352006c59f0ab6 0x322c42e83830152)) (q (w 0x169425484b7001a 0x9bc2a1854f0aae 0x3b40578a5114f6 0x227411d8592801b) (w 0x226c0d788611aa6 0x6ac1bd88b50712 0x18a43e140d5801a 0x18ac35786f91d36))) (q (q (w 0x2b7422184dd0a5e 0x28fc0bc81810b36 0x1fa43bd877703a2 0x7544338a790ede) (w 0x5e6182811d064a 0xabc3348f330e75 0x20c434886970caa 0x1ddc2ad85610b2e)) (q (w 0x28fc43380f502f2 0xc1419281d5023a 0x5e64c0863106f6 0x25ec479804d0a11) (w 0x3bb431182af0d72 0x6043488697064e 0x2192137ce110b32 0x354c221cc3518b2)))))) (q (q (q (q (q (w 0x6c4137859b0952 0x18c450781ab035e 0x16661c1837b1302 0x156c2cb8c551c65) (w 0x5e44c086310b32 0x3c2a0bcc9810c8e 0x29c0158cc912de 0x210c7d08bb91802)) (q (w 0x191c50783830712 0x6ac0bc81b11302 0x30044cd83d482f3 0xe0c1c581b110ba) (w 0x3b220bcc1ab02f2 0x441fd801707d2 0x278c2ab854f002a 0xc1419281cf0b33))) (q (q (w 0x440fc46f986f6 0x153c3c485990b1a 0x3b437c838b0aae 0x40143d14599863e) (w 0x155c2a785990712 0xe9424a8ae88b33 0x21f442e80a71106 0xe0c5dc81af0362)) (q (w 0x153c2ab85991916 0x340d580ed02f2 0xf4a006c0d514f6 0x1cec0dd86551b06) (w 0x167c25b855b1082 0x421434940d58b4a 0x40c406a88c705a2 0x27244d086310a86)))) (q (q (q (w 0x35645788b51f42 0x69c105810f0b4d 0x19542528945036e 0x113439d86db10ee) (w 0x338c4708fa11f4a 0x1954509869282f3 0x156c2ccc3a90e76 0x3bbc0bc86f98b3e)) (q (w 0x5e637e859f0ab6 0xc144a2810f1a5d 0x238436d858d1796 0x338c7d08e4b1f4a) (w 0xf9421647898356 0x5c12a8e35011e 0x163400a801107f6 0x150c2ad859b0952))) (q (q (w 0x18c42cc81b1035e 0x1c6c2a789c90c8e 0x5e43c482558dfa 0x192431880af01aa) (w 0x150c07689c90c8e 0x3437e871b0a9e 0x18c437c41798b3a 0x1bf438d85431392)) (q (w 0x5e22ccc00d02f2 0x1664076800d04aa 0x2e0c6ac885c82f3 0x6ec825425592c2) (w 0x18c4324899b04aa 0x8343b842558e3e 0x6c35a84df0bce 0x10341f2850d1296))))) (q (q (q (q (w 0x195425383fd0816 0x1c0438c86310d26 0xb44600810f01ca 0x266c65a81a7034a) (w 0x217405481bb121a 0x1b1414e85d881cb 0x192417a87190196 0xfcc0dd80a901ca)) (q (w 0x12dc2ad8e8b10ba 0x167c64584a90962 0x150c2a785570b4a 0x2584486895904aa) (w 0x6c457a40cb81aa 0x2bc00681790196 0x7e45e4400d81da 0x6ec1508d270c8e))) (q (q (w 0xfcc065c2eb014e 0x168c54784a91082 0x8ec1c58bb90ac6 0xbac64440d58712) (w 0x3540d581b11082 0x21da06ac8af1772 0x2ee41548fc920b6 0xdec256830f11c2)) (q (w 0x275a072c5631b9a 0x110c422817987f2 0xd9c1ca423b9f92 0x21c412aca2f1616) (w 0x11143ed823b000e 0xc3c3908c4b20b6 0x150c22f8dcd095a 0x168c0e484a90b3e)))) (q (q (q (w 0xe0c1548563151e 0x8ee1bd83890716 0x28bc5728c931615 0x2ee2221c445053b) (w 0x210a072c0e50476 0x2a3c2a184a90196 0x2ee41f9859f0b46 0x3542b180e51192)) (q (w 0x217a065c3890716 0x3f2443b40e58456 0x8ee4708bb9035e 0xc9c5a486b31b11) (w 0x60413785451dda 0x9be6e685630a8e 0x9bc2cd84a904a5 0x6c44228c35014e))) (q (q (w 0xdec7e481ab0ac6 0x3bfa129cbb90706 0xc9c192814903aa 0x271435986af19ae) (w 0x2d5c00383410e56 0xdec2b1872104a6 0x3734256823b0712 0x3aa11dc37b0ac6)) (q (w 0x1bcc40f40eb814e 0x1954395869104a7 0x158c2cd854301d6 0x12a40bc82a081d7) (w 0xe947e488b701d6 0x218c42182eb014e 0x23240d781b11772 0x3542b185bf0476))))))) (q (q (q (q (q (q (w 0x32c0d583890706 0x32e05780ed001a 0x1c6a06ac4db1d99 0x167c2a180eb975a) (w 0x2d520bcc56307e6 0x74736423b9a8e 0x5648318a79151e 0x22bc08c833d0ac6)) (q (w 0x168c0e48bde8b33 0x3406581788b3b 0xc8c6f6417981da 0xc3c6e684ad057e) (w 0x37c447042bf8ac6 0x389a37cc8c910ee 0x31b46f64789845e 0xc147f48a79198a))) (q (q (w 0x25344808563095a 0x39fc46444ad915e 0x2ae460488e1095a 0x1e8e52a8dda895b) (w 0x2a4216803307fa 0x12dc42087db811e 0x150c818859b0952 0x6ac2b183f301d6)) (q (w 0x12dc3ed8844903f 0x155c2cd8f0f0952 0xfcc7db80eb0a86 0xafc60481ab0ac6) (w 0xfcc3ed481f903e 0x17443edcf0b1086 0x12a42ab854f0356 0x158c2a1859b096e)))) (q (q (q (w 0x2b9220cc81f0832 0x1a47cd45d18416 0x73c0f9842f0056 0x2a471785fd0816) (w 0x3182015ce3507e6 0x17441a0802b0bfa 0x304a015c1ab0ac6 0x2bc256841916b6)) (q (w 0x5e4065800d01da 0x32e10585a6801b 0x2064216840d1e4d 0x3a3404789d71f6e) (w 0x150c25483f317aa 0x1f5a076c59f0b46 0x2d445f417984e2 0x248c45283891672))) (q (q (w 0x344989081001a 0x2e4c49240b5815e 0x235c73783ab1616 0x1acc18283070c6a) (w 0x292c04184670606 0xaa449388ed11a6 0x2c2c1298b9684e3 0x1b14363811a84a7)) (q (w 0x46e5cb86310e2e 0x21344cd81bb07a9 0x249408d82d105ba 0x9c4491872118ee) (w 0xe2c5dc8389117e 0x2bc495837b016a 0x1dea20cc00d114a 0x90c07a80fd041a))))) (q (q (q (q (w 0x11145a481d11dda 0x2e5c734869508c2 0x130415044ad8cae 0xb7442680ab0376) (w 0x31dc49284ad05a2 0x10642ab8c1b0906 0xe245dc88bf04e2 0x229449388ed0716)) (q (w 0xdec057800d1256 0x21b2055c0b50e42 0x228414c80f916fa 0x420431889230c9e) (w 0x272423d80af114a 0x2ac49886fd0e36 0xe3c83e40b5801a 0x1b6c33b8cff14b2))) (q (q (w 0x21b408c88ff124a 0x249c4768ef119ba 0xa0414f88bf0dfa 0x2294491864f04e6) (w 0x11ec31880af1256 0x1bf438d8c1b1392 0x2d4840800d0156 0x2d60068931015e)) (q (w 0x1b1c50e8bfd117d 0x229438f871b0c62 0x9c600689230156 0xc240138bf92131) (w 0x234c1958635060e 0x249c47680831496 0xa860eb8a65063e 0x16dc1038e691ccd)))) (q (q (q (w 0xa841be90990cae 0x120c39088ed14ca 0x40a2150c1d7063e 0x292c319868b060e) (w 0x106616d82d50106 0x21b407c83951215 0xdf43dd87d51126 0xb74426841920da)) (q (w 0xa8416882d505b6 0x120c49388ed03ae 0x4245f98b548543 0x6ec57681588833) (w 0x1ae47b8468b8356 0x31141a3834b12ee 0x4643458a77071e 0x23b4327829f1de2))) (q (q (w 0x102c2fc481f914a 0x3672418c6c50d7a 0x20c4101885f9d3a 0x38b2418c1190caa) (w 0x1a4c39686330c6a 0x301c49288311cd2 0x24ac452892711da 0x20c637984831246)) (q (w 0x1c62433cb8d11ad 0x22941438831103e 0x2e9a40fc4831246 0x39ac2ad83fd0caa) (w 0x21341c78e3b0796 0x207c16882dd07a6 0x21b443381190d16 0x306c15088bf0832)))))) (q (q (q (q (q (w 0x229449182710aae 0x2d405580af1256 0x2fb44264271801a 0x1cb416882dd071e) (w 0x31dc49286570236 0x1c7c38d86490de6 0x2bc006892b114a 0x46e05a87210156)) (q (w 0x2d4390800d18ed 0x235c1d08bec8543 0x2134449886d1d52 0x249425682d105ba) (w 0x46c60d84830542 0x229449388ed063e 0x2ac057800d1256 0x249208dc5bf016a))) (q (q (w 0x3a0441d822d172e 0x1bfc081810b2026 0x18c432486470d7a 0x1c7c38d9017189e) (w 0xa8632b80ca845b 0x80c1fe85fd0be5 0x106608c8e190a1e 0x106439485fd0299)) (q (w 0x249431886930caa 0x213220cc1190542 0x9fc03a83d305d6 0x73c0f982491336) (w 0x1c643648701191a 0xa8449285bb0832 0x39fc43681190d16 0x34c40aa422d845a)))) (q (q (q (w 0x3bc81b82430756 0x3bc479d81cf03e6 0x39fc436822d11ae 0x323438f422d917e) (w 0xd1c32481f30606 0x16ec1e9838f1336 0x46415089250d16 0x3e4a175ce7f10da)) (q (w 0xbac46b8ef103e6 0x46c45f822d05a2 0x2bc49588a504e2 0x3600680b50156) (w 0x1ddc608839318b9 0x164c60e80ef19a6 0x3fa453c8fbd036e 0x22ac453889f060a))) (q (q (w 0x2ae27f8adf116a 0x32147cf85051389 0x3945dc40af8cae 0x3a347f640b5877a) (w 0x12dc42081c1011e 0xe840968ada81cb 0x168c0c18181064e 0x22a437180e50b36)) (q (w 0x334a072c89d015e 0x2c2c022877f0d66 0x56c8128657163a 0x6bc07c88a9151e) (w 0x226c44f8861078a 0x229c05580e48237 0x2ae27f8adf116a 0x23c072c03302d5))))) (q (q (q (q (w 0x12dc0d588410152 0x40c42cd859f0952 0xc7c08d80ab0a86 0x1d1c56f88b5114e) (w 0x343ae88af09fe 0x18c462840ab8b22 0x1b3c0e7871d09f6 0x27845aa833b0d92)) (q (w 0x325a08dc89b0712 0x6ec116cc9905ea 0x2a3c2cc8841113a 0x9c61c488af035e) (w 0x150c2cf81ab1b55 0xe2413888610236 0x22d445380ab1136 0x1d7427f874715be))) (q (q (w 0x1f5a055c591001a 0x46412a82150f6a 0x28bc4e284010562 0x46e32b8c85163a) (w 0x33aa138c4b12141 0x18dc46982eb81fa 0x11844118cae85eb 0xdfc6bf88a10d66)) (q (w 0x12346a88cc6878b 0x117c2d181c9088a 0x12362b181af1896 0x164427dc75d0019) (w 0x27b40db8c1c903f 0x18dc0c382f49047 0x1fd441287e31046 0x24e43f081c90fe2)))) (q (q (q (w 0x150c0a381cb129a 0xbac19542f58a8a 0x2cd2175c1d711a6 0x18de46789eb1ad2) (w 0x61c5948a3902d1 0x7043f1863705d6 0x21743fa8e8d011e 0x150c0a381cb12b2)) (q (w 0x13dc06a8a668c6f 0x20966b0886881ab 0x3a3442180d50202 0x219e1c48daa9063) (w 0x1b3c4d148839062 0xf24421889396aa 0x2282463c8830382 0xbac1bd81870fba))) (q (q (w 0xc3c3fa87e3118e 0x150c0a381cb0c6e 0x30ac40d41878e8e 0x35415f810111b2) (w 0x213c74681c11106 0x12ac25b8187127e 0x1644006874705ea 0x15142a1845f0156)) (q (w 0x35640f85a30b3e 0x5ec2cd89750789 0x61e4e7818302fe 0x300439e84a918c5) (w 0xe1419d859b19c6 0xe242a1854f0aae 0x61c46489ed1046 0x3449c87e110ae))))))))) (q (q (q (q (q (q (q (q (w 0x72c40f80ab0b22 0x3540d881ab028e 0x60c0c0832a830f 0x292c79c88d285d7) (w 0x14bc6b542f583ae 0x1ae4184897b023e 0x5ec6bf8b290d66 0x92402282f502fe)) (q (w 0x22ec258868f14ca 0x75c63882eb0b36 0x231c006411f8396 0x61c08f81b10b22) (w 0x150c055814701aa 0x219c467417f8b36 0x210c047816a85d7 0xf14047862e878b))) (q (q (w 0x1c4c6d588431e16 0x12a4463854f0aae 0x1644006811f02fe 0x6c40d581470156) (w 0x319a0bfc18701aa 0x201c05a827584ea 0xd3c1018ae51266 0x1d1c49f83a1025a)) (q (w 0xafc43388c0816b 0x1d1c49f80b511b2 0x6c40c3817f109e 0x164400680d50356) (w 0x18d476140b58156 0x2ee40418a4b0552 0x20e0eb8c7106f6 0xd3c1e6820320bd)))) (q (q (q (w 0x6dc4738c55025a 0x3f408e877081ab 0x5fe594830501ea 0x72c3a3808301a9) (w 0x31c43fa817f028e 0x15840a381cb03ae 0x20e2b187e10aba 0x158c3a381b705d5)) (q (w 0x1f84138808301ab 0x18cc45d417f8ac6 0x1f840a381cb0106 0x340bf85950ac6) (w 0x1e40b040838b22 0xd1c0f8810f1042 0xc54633838f1336 0x2d541c2833b0606))) (q (q (w 0x233c2b6885d0712 0x20c2b1874713d6 0x2ac0bf81ab0362 0x1e62c8800d016a) (w 0x158c03c8747127d 0x1e62c8800d016a 0x21da041c1b71b55 0x303205ac7e1091a)) (q (w 0x56c010854515d6 0x29c42cf85a302aa 0x21f44a581af01f2 0x5fe0eb8c711c22) (w 0x18d417a835d1285 0x32147698ae5145e 0x21c422f8c4b1a16 0x47e0eb8c71023e))))) (q (q (q (q (w 0x30340c3c07315d5 0x168c625815502b6 0x5fc08f81af01f2 0x75c0038c71016a) (w 0x2d208fce11063e 0x9d464c40b5929a 0x1ff442e88e718aa 0x168c2a284ab096e)) (q (w 0x6bc1c4845f0b3e 0x38444a78959119e 0xb5416d89ee82ff 0x67439586930dee) (w 0x312c2a181c90fba 0x384422f859f0b46 0x29e4229419d861e 0x25ec7f441f19c22))) (q (q (w 0x29e4708877b03e2 0x25b41c88e6683e3 0x7641868a530d6a 0x111460381f10002) (w 0x8b213ac30f1c22 0x197413a422d8712 0x150c5d042bf8cbe 0xe4c13a84ab0b36)) (q (w 0x166a13ac2bf0e62 0x90a15fc4b10a8e 0x1347f0868d03b2 0x294c28583430b36) (w 0x13745108e690a8a 0x8b44328a7904ea 0xe240ce81ab207a 0x230a13ac2bf10c6)))) (q (q (q (w 0x1ff400388b7015e 0x312c0ce81c90712 0xc3c13a81af0b46 0xafc3a3811f02fe) (w 0x343a08fce11016a 0x2bac0aa815900de 0x6760398c1e82ff 0x5fc13ac0731589)) (q (w 0x1ff446c822d1182 0x724606884f186e 0x24fc2d18c4b151e 0x24d44378747035e) (w 0x384405a82bf023e 0x3c4037877a823f 0x674575815502b2 0x6bc138817f888a))) (q (q (w 0x1d1c486887d12b2 0x15842ae81c98fc2 0x47e08f822d8ac6 0xbae32c83ff133d) (w 0x2ac40f8079023d 0x256203cc591001a 0x158c82840ab861e 0x28bc1588254823f)) (q (w 0x7dc6c2425595ca 0x38bc3718ce50622 0xe8412a88a91536 0x1f5c4308599113a) (w 0x312c42087d301da 0x227c03c9051151e 0x1d1c56f88b51156 0x343ae88af09fe)))))) (q (q (q (q (q (w 0x3a3477e40ed8b22 0x3b21e2c3f31462 0x13fc3a38adf08be 0x2712076c591001a) (w 0x1fc4bc44538686 0x2f5427a882909b6 0x167c2a183f31d1a 0x10b2246c5a30952)) (q (w 0x275c7db88211ef2 0xfcc7468bd5011e 0x174412a452f90ba 0x168c25587d30fae) (w 0xc322b6c59f0a8a 0x1656284850b009a 0x15b42ca84db1b2d 0x12ac3a380ab0a5e))) (q (q (w 0x1514254848d096e 0x72c2cf85a30a86 0x98c5a4448d828e 0x239a297cf010cd2) (w 0x2f542c988211856 0x35460881b71d1a 0x150c32d85630e8e 0x158c3f085a51cc6)) (q (w 0x72c2ae87f10b7e 0x3562468561028e 0x3584410810702d5 0x21740db8bd5011e) (w 0x166625b85938e8e 0x12342b187e101aa 0x16642978e6281ab 0x1f843e0882b01aa)))) (q (q (q (w 0x12342b185610aba 0x3562df81470396 0x354297c74712b1 0x72206ac48d0ac6) (w 0x21920e4c59f0a8a 0x73c5ca82430686 0x5fc4388e2f1536 0x1a340c9850f021e)) (q (w 0x1ac44b6872b071e 0x15b43e085950fd2 0x151425581c9061e 0x38442cf85a3016a) (w 0x207c06a822d01aa 0x3b403c8591001a 0x158c13887e0816b 0x164400680b508be))) (q (q (w 0x3560c1826e816b 0x3a346cb8d6107cd 0x2a407240ed97aa 0x155c2cd8ce30952) (w 0x215c04780ed0a86 0x1f842b181ab0362 0x341f98fb70eba 0x39605a80790b22)) (q (w 0x3b626684c11e4d 0x35841fe8bbb0f45 0x210404780ed085a 0x22d47db83f30362) (w 0x1644006874707e6 0x13342608c8a82ff 0x41c08781668327 0x35841fe83e50a1e))))) (q (q (q (q (w 0x23c7db8193085a 0x1d1c42e83f317aa 0xe3c0b68f988327 0x16542908a2112ea) (w 0x164427f859b0956 0x5b6285810f0156 0x12a43ed8c11064d 0xae42a180ef0b36)) (q (w 0x314c27c8b750fe2 0x39844b6872b1b2e 0x1ae435884db09ba 0x3edc15f81470396) (w 0x39a422141c987e6 0x8b632b85d112d2 0x17f446180d502d9 0x3a346cb8a31168a))) (q (q (w 0xfcc15f81ab0b7e 0x3542a1816c81ab 0xafc0c981c9045a 0x51c0e581ab0156) (w 0x1d1c03c817f01ca 0x2d40d88591001a 0x3542b1859281ab 0x3405a80790362)) (q (w 0x1b2c2ec40d58b22 0x2c2c358822c81cb 0x3e0c508416d8ac6 0x40c41c83cd00f6) (w 0xac2608e3482ff 0x1c3c6b8402ba07a 0x18c40bf8f350056 0xc7c1c4809d1336)))) (q (q (q (w 0x7dc0f985d314de 0x16ec71785fd1536 0x158c15f816d10e2 0x2184439887d07e6) (w 0x6bc81e81cb10ee 0x343ae87470356 0x35405a80790b22 0xff428390008057)) (q (w 0x1b441978bd880f3 0x230c6f888da816b 0x28844b68d6e81ab 0x1af45da898a82db) (w 0x19bc5f4417f8622 0x167c25485430d56 0x1a6a0c9c75d0b46 0x1d746d841c98eba))) (q (q (w 0xaa137c02b045b 0x60451f432f9b62 0x151460641818306 0x3e5a0c1c5a30b3e) (w 0x2b9c0b48ea1020e 0x7c40c181ab0887 0x233c18280931d72 0x1d1c3f0852f127e)) (q (w 0x9340a381cb065e 0x4152246c02b0b22 0x3d12297c9391d72 0x76c6088b49190e) (w 0x3f475c89db147e 0x312c0c187f103e2 0x117c8288305061e 0x72c2cf852f03b7))))))) (q (q (q (q (q (q (w 0xc147f48a79028e 0x358408388288a5f 0x6c457388571d42 0x15b60d58147203a) (w 0x18ac2c9c6571cd1 0x166c18787ef181a 0x95c05182368b33 0x24417380cd04c2)) (q (w 0x276c42781cf05f2 0x16640f880fd1d72 0x6c40c0859b0952 0x3fa419e81470396) (w 0x14bc2b681ab060a 0xcbc246802b04de 0x2a3c2a18830846f 0x41c434448d8b3e))) (q (q (w 0x2345738ea11ac2 0x6dc24681b11086 0x93413782371192 0x225211bc02b0b22) (w 0x24c746885d1472 0x36c43a387e1096e 0xac2d1859f0a86 0x8745dc83cc891b)) (q (w 0x315442e8e3f05f2 0x36c43a388e70362 0x1236015848d0356 0x213c6c880af10a1) (w 0x3f6a297ca8f108a 0x4b44ce456d820e 0x51c684901d0b33 0x5a402d88348c57)))) (q (q (q (w 0x2c6a02dce8d1d42 0x1a242e1462f9d1a 0x1ad475c872b07da 0x1f7c2ca86b90d62) (w 0x168c1878c4b0f7a 0x16c31780af08be 0xbe404681c1019a 0x12a42a1862b0a5e)) (q (w 0x72c82885a30b3e 0x41c23c405b828e 0x6ac0498ae702d2 0xac197805b011b) (w 0x16e11b826f091a 0x22dc0578d9101a9 0x123402d86f91182 0x1644126823704de))) (q (q (w 0x105a02dc1470056 0x184c21a40d58eba 0x12a411bc3f30126 0xac02d85a304df) (w 0x2f547468824861f 0x6062a181811086 0x166a0b6c28102d9 0x6c4126818104de)) (q (w 0x16c0158591061e 0x16c046830e80b7 0xa046b7405b8056 0x2361c7899b12da) (w 0x12a424b8ad51ded 0x1d7417d80d50d4a 0x223a0c0c63b0c1e 0x3092137c6210c46))))) (q (q (q (q (w 0x1d0c4f8430f8e8e 0x105e791802a865f 0x110a23cc6cb14dd 0xac20b8093036e) (w 0x402202dc05b0ac6 0x2a6c39087e113e2 0xb9c5dc4417863e 0x26840dd80910887)) (q (w 0x12dc2a1883d091b 0x18ae2d1859f0952 0x1a442a186311329 0x244066462f8b4a) (w 0x12dc41e81bb05f2 0x1954166862f0952 0x1134315855b061e 0xc7c54d87210056))) (q (q (w 0x18ae02d84170d0e 0x38d401b854f1ae1 0x3bc26684c1018a 0x2ee451f82e7014e) (w 0x2441e9837b0716 0x40f43a383a905f2 0xac31581ab035e 0x283446240a780b6)) (q (w 0x12142a28d0e85cf 0x168c2cf845f0a1e 0x12ce25990a08c57 0x1e0403b862b1d16) (w 0x7407887710ede 0x3bc74982e70c5f 0x1411c815502b2 0x253c0d78119067a)))) (q (q (q (w 0x1c8402d802b014e 0x60475c886e814f 0x76c222887703e2 0xcf4002802b1896) (w 0x158c22f905110e6 0xc1402d80a710fa 0x7c63ae8d1683b7 0x6ec17c808d0799)) (q (w 0x312c0f8887714d6 0x117c0ed88630712 0x21cc19e80050056 0x16c053887d0ac6) (w 0x76e055862a811b 0x76c2b189590c5d 0x5540ac8e93003a 0xac11c808d0232))) (q (q (w 0x236053833d000a 0x40f47dd8bb90141 0x28ba050c1ab0c32 0x21dc572865708a6) (w 0xc7c00388710142 0x29c43e85630056 0x5b44cd40a180b6 0xafc17c83cd071e)) (q (w 0xe240f88877207a 0x1401580a110c6 0x21cc04681ab067a 0x16c053887d0ac6) (w 0xac3f090568143 0x2340d780a0814f 0x2860e48ffc811b 0x1c841ef8747129e)))))) (q (q (q (q (q (w 0x28dc7a3416d8056 0x1d7417d861917d2 0x3b7443b41818302 0x12a42a181810393) (w 0x1c43885a30b3e 0x5b443e903b063e 0x16c04688650056 0x2bc51d86f883b7)) (q (w 0x21bc111834f00aa 0x40c4388f131072 0x3f2c1c48fd1173e 0x21f481d88631952) (w 0x234432802b02da 0x2d7c0e440af80b6 0x76c00381ab10e2 0x5b443e80af063e))) (q (q (w 0x23402d88652076 0x177c6928e70800f 0xfcc21740af8406 0x2dcc531416d8c26) (w 0x72636f8311071a 0x76e35a85010bc5 0x1dfa15fc48d1089 0x5540ac84df01f6)) (q (w 0x143c2008e110a16 0x2bc75b85e485cf 0x1acc35b830706fe 0x1dfc00f83290656) (w 0x141407c854502b6 0x44c08b810f0472 0x188c7a440af876a 0x1ad426e85e3032a)))) (q (q (q (w 0xafc17380af0a12 0x150c20b84ab096e 0x168c2cf845f0952 0x23401582391c22) (w 0x3ff2057c05b000e 0x2bc45b874711f2 0x16c54d808d0056 0x2ac2ce80a6815f)) (q (w 0xafe00380af1c22 0x2ac15f859d12c1 0xafe0038e11015e 0x195c3ea8e690f81) (w 0x414c1e642e784aa 0x315442e82f90376 0xafc25584b705ce 0x384405585a308be))) (q (q (w 0x2bc003808d0056 0x12a42a18180857f 0x22dc01585a30b3e 0x3b74464438d811a) (w 0xafc45b88cf071a 0x282057c08d015e 0x23446d802b0e8e 0x236c0c0802a8143)) (q (w 0x150c2d184a9011a 0x2bc02d8a9b0b3e 0x6ec22183cc8303 0x214417c80910742) (w 0x12a40c08945151e 0xac05788db0b46 0x2be02d8a9b011a 0x60656281df0f29))))) (q (q (q (q (w 0xafe3a38fe711c1 0x2bac00f88870329 0x3e40aa815b0a0e 0x158474584450f66) (w 0x23720cac2710aba 0x36d40ca438d9dce 0xafc1878655071a 0x2340158239065e)) (q (w 0x258215fc0070ab6 0x25640ca40a7814e 0xafc0538563121a 0x23401582391dea) (w 0x2bc2b1855b000e 0x178c37e8b98814f 0xf8448686df076a 0x252a0cac3dd000a))) (q (q (w 0x158c05388c30142 0x16e02d8a9b015e 0x373a050cf2511c1 0x3c4c38d84ef0b7a) (w 0x28418881c9066a 0x26b2050c6fd0e8e 0x2382053c05b194a 0x16c046802b03e2)) (q (w 0x3f443ae89fe815f 0x726015805b0712 0x16dc0bf834d0e39 0x40c0e789391052) (w 0x2f6c7e88cfb1e26 0x150c0e4838919ca 0x2bc0158b9f0b3e 0xa740c140af80b6)))) (q (q (q (w 0x29c057808d11ce 0x11c3ca877e82ff 0x3b740a9850f127e 0x12dc28586b509be) (w 0x1c741118f7282a7 0x54c087898b069e 0x3c4c0778103039e 0x33945ed8fd119f6)) (q (w 0x29c00382390712 0xac02d8b9f0d0e 0x2bc2cf85430b46 0x2be05380ab02fe) (w 0x31545fd8f7717ed 0x28434387470712 0x282c08188208143 0x2844738b9f19ca))) (q (q (w 0x184c52640a18ab6 0x2bc2b180a082a7 0x177402d808d0056 0x37342ad81948143) (w 0x64a050c0a11c22 0x982057c2fb0c06 0x24417c86b51e56 0x1f7429785950c12)) (q (w 0x312c2a180af11c2 0x41442d1859f08be 0xac1c48aad11b2 0x23446d88dd00b6) (w 0x23405388e70142 0x2842d788da814f 0x23604680a70ac6 0x33940818a0b106d)))))))) (q (q (q (q (q (w 0xac02d80a1173e 0x23402d802b1f96 0x10c2003c007035e 0x24c5ea83f3201e) (w 0x11e4629402b97d6 0x10c4249841d002a 0xfcc04982371f6e 0x379c174904080b7)) (q (w 0x28600883e6811b 0x38bc01581ed1535 0x2be0df89d8814f 0x2ba0bfcfff20e5) (w 0x13ec0c9c5530eb6 0x7266e8841a832b 0x5e214ec0b12115 0x95410386f705b6))) (q (q (w 0x5e65728b0b04a6 0x16cc237900b1e2d 0x9562a981c3211a 0x7e215fc1071689) (w 0x41fc6d94035806a 0x70c8468b3d1e4e 0x22940ca85530ebe 0x156c7da42e9800e)) (q (w 0x9f445388b50236 0x22943af8553115e 0x38546d1430f800e 0xfcc7db80eb0712) (w 0x22942a9875f061e 0x6541748861000e 0x12ec1ae82f485d3 0x18cc6f88943117e)))) (q (q (q (w 0x36bc58e8e690c6a 0x3ba432b8d0b190a 0x34769892b124e 0x248c1748195000e) (w 0x3482187c00710da 0x12b434a85691fa6 0x12a4052432f8cae 0x18c432386490d22)) (q (w 0x21347d6837b0e3a 0xcbc16882dd05aa 0x16fc49388ed0cae 0x1b1c03f8ee90082) (w 0x365c41d88bf01de 0x1c7468a310aee 0x2961f98fb717aa 0x1304216849f0199))) (q (q (w 0xb74426808f0382 0x8ec45f832f05a2 0x1c49388ed1dd2 0xfcc0528c1b0e26) (w 0xba4436830f0b7e 0x1c0ca892b001a 0x12ec1b18ea4811f 0x18cc4a182e70dee)) (q (w 0x301c58e8e690c6a 0x3ba432b8d0b190a 0x23b449182eb0b6e 0x1c495800d124e) (w 0x922052c19505d2 0x1f0414687ff1252 0x1a542308ed51692 0x8ee32b8e69172e))))) (q (w 0x1acc3578e590651 0x1eec3ea83950e5a 0x3e40598fad06fa 0x1c49388ed1d52) (w 0x167 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(3,139096341880919),(4,127008023134415),(5,17614035657403322253988199937570127876),(6,9445872499601592754263),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(17,10773348923201055662093),(21,1044962122512277657),(25,66800826099900788803485832),(26,810742502202318989),(27,13221855373),(29,896324638145159302),(36,1153061699789250623),(45,76473118415829319271391385),(60,574467049602587974962543591449),(65,12617949337),(70,5192923329041046992433678455840937),(71,626467181377928276563146235928),(75,1108007568822427798),(80,8043730788922128744582),(82,76472970814821590484443223),(83,9335097463419545395287),(85,17046528094),(87,140753663434972),(88,1153060608197533903),(89,23112492496640687024480703055613419684421179875353),(90,619044377030223157378940313765),(93,130857387729111),(95,9445872497403442135141),(101,495452587550908438),(105,1153054011261837488),(106,9335137998565172445353),(109,391843405895991315),(114,1062975420302393508),(117,1153060607593316540),(118,981899629007347752),(130,12148088985),(141,314470925933374897527980359705),(142,391843407506776071),(143,572010484829118496),(144,1744450652739608897723787269685252),(158,138550747259012),(166,70126220505415531538866201),(169,125909249368228),(174,76776124679021165869269079),(182,1031438677166071944),(184,14429618309),(186,9224358429639392583858),(188,42540427859479036655320768865475412009),(190,12148080787),(191,4787215711312213245700122248380584),(192,3726683684792017559557),(193,123314603042287727302688800),(194,118211594346631),(195,123615875086324775648419849),(196,32989040255001),(198,14899929223),(199,1135030266031128724),(201,16980517089),(202,1139543208151162967),(203,15101255815),(206,22542136057861),(212,84122706968709),(227,2679109),(228,1153061709319807201),(229,548888),(230,17114800343),(237,495452590235639891),(240,1004416529646256264),(241,10773348923201055662084),(248,139104395632809),(253,3800484172986658979881),(266,10846928735012546469894),(267,10847144912193109426215),(268,10847144907794660253702),(269,252559717282696764445979361284),(278,139104395534489),(283,125908041408665),(285,172882219891467665237956577202438855270425),(288,1139547059999326328),(291,9335065926671711387780),(293,262474118076930293647676858374),(294,123157450399897),(295,56630687752199),(297,633901772789344737757850484784),(298,9445872502903953104998),(306,56631627014151),(308,17114800360),(311,16107003984),(312,62128917159968),(314,238713322386694149),(315,62128782958640),(317,104466222547097),(318,5192928284428276727195792141189207),(319,12483674284),(323,454889953395154949),(327,508967235126427693),(328,1148548761964494911),(334,5192923328738704830015390079647831),(336,4685981958108659130390),(339,15369732311),(345,30239925592079),(347,14765629588),(351,574473397016998188673163010197),(358,131957436235919),(361,436871705521192977),(364,114362968227976),(369,4132561606655657517102),(372,9334809172561797767208),(375,8892267488468502978696),(377,571987392802971689),(378,3726584609449915523078),(382,77380144857964063808102545),(390,32040297760945562395926534),(416,1035911484024823841),(423,104465886920854),(427,1107989974220185750),(432,441397847553171511),(434,91811972677640),(436,4649056922774018572332),(437,9445872513898734149806),(439,9335065931073785004166),(441,138553096519884),(442,1108009767241474203),(443,1148554260529291384),(444,311994441502579288907440308268),(450,1139536062601142440),(454,1148557008099434550),(460,1153060605110067360),(469,12819292332),(470,140200551833772),(471,1153061708514320556),(472,59849059631501881341321236),(473,1153061707843035311),(475,631416523462150734003139920014),(476,572008833883758630),(479,314467601055266492132563820548),(480,53327991848980),(482,76473118411324070779224217),(485,391851654649405465),(492,80273342496835),(493,132506520838351),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(502,178125984538628),(507,70126147164335738092437637),(509,125908712800453),(513,1468229559387799623),(514,1468220762757849094),(515,1468229558850871302),(524,322625737536003228723790231695259246862361),(526,1035945575865442438),(540,1139548159779504309),(546,15053020595190753755202),(548,112709740839044),(550,391843407708028953),(551,113809252466820),(554,120406322233476),(555,42540468506036442949187929774135967831),(556,224307217989731),(559,53332622811168),(561,3394565743465719873556),(570,1153060606586691772),(574,1035950524204638342),(580,62129655373872),(601,53331481591825),(605,69826370846779),(609,1153054010859184288),(610,8302034753246746378385),(611,936845489248256140),(615,9445818456959310471328),(619,139104395993248),(624,1751949738842415122),(641,139104395993241),(648,1004350551162929174),(651,122060220711062),(654,7933032305682778628231),(659,441403896880578610),(669,116011228913830),(670,92919471218838),(671,1044962120297414791),(694,1080948033208762480),(699,15369732244),(703,140203236532405),(713,572019281995980887),(716,12282175624),(720,436900847076114449),(723,495452587550883862),(730,8892375605650314944687),(732,213861857525859),(734,15436906723),(736,4501496501875354517541),(740,9408979020803647176885),(741,16980582625),(744,4685981958111276490793),(757,1107986125593895081),(761,1071984270166769830),(763,1148557009912176828),(771,16711999657),(778,140754200477937),(783,999908529421893767),(788,56631426015279),(790,76775645023108765901193351),(796,1639370194458083372),(806,2150175606465544500002193808932908),(807,1080994217999302828),(808,1135039063399170220),(809,633901471333153050184327495884),(818,9408979023553701462238),(819,8892375587506359509128),(826,633901773564544896845807878231),(828,9408884439714383716527),(831,1144046262788341966),(832,633902378470275652120437309614),(833,1144046262788145326),(834,1144045712428351662),(837,8264866477341195575318),(846,391858250309730311),(893,1769983931044282426),(900,1144052860663341242),(902,1148555360443678942),(913,9297848146915528572982),(925,1153061708313116862),(932,17114800369),(939,132506252124329),(948,1153045214430617760),(949,1751936540138848260),(950,53332622934041),(951,1769950938648330244),(952,1787965337157812228),(953,140750106255527),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(958,7748447747163028619411),(959,19948751844240868136501252),(961,3252489),(962,1765480327390117934),(963,3350793),(964,1040435979809603719),(965,129757943210148),(966,3318029),(967,17114521753),(968,3186959),(969,9150553446643296927864),(971,25994340200031293565616132),(972,3252503),(973,9335079445721897148584),(974,1153060608666992819),(975,3350807),(979,3219749),(980,3252517),(982,3350821),(983,3186983),(986,3285287),(988,9335092931777203462169),(989,1769972931565568044),(991,1783483730447679532),(992,14499618272979467206722),(993,1819512527466643500),(994,1842030525603495980),(998,1148557009375445207),(1000,3350833),(1008,17248010352),(1011,3187015),(1013,3252551),(1014,3318087),(1017,1824007332880343058),(1018,14610298737421724516418),(1019,1801492083522560018),(1020,1837518131762454546),(1021,216060880781411),(1024,118203875909655),(1026,138554573168781),(1028,3187055),(1029,981902929958592644),(1032,1026940575633997924),(1033,8781695141208258961583),(1035,80273342496875),(1036,756685010740740136),(1037,1026900988382969956),(1038,138548264091780),(1040,1143994578694602878),(1044,1080944183911415920),(1046,140750106321072),(1047,963850593599782998),(1049,238718270792957957),(1050,819735405523927094),(1051,1035908187637710950),(1052,684627416702812184),(1053,1008886589873487968),(1055,1139511323186823328),(1059,74357129229057803246780548),(1060,140204713033911),(1065,342311506240749574),(1066,138549606400054),(1071,38387490341792246518718486),(1076,810728206269186100),(1082,91816603738182),(1087,136904097587350),(1088,140204712960173),(1090,1062975421308764293),(1092,17114833145),(1093,140203907317905),(1094,3579060193706555678737),(1096,13745237663752),(1097,120958897004697),(1099,76776124638485470688051287),(1100,127008022667411),(1104,486444288650321940),(1110,4501469469831491633191),(1128,139104396026004),(1129,454900949786730537),(1141,139103321620614),(1143,2150185501824502583400235148558340),(1145,2150098844208105591415721020260358),(1147,132506520920200),(1149,1085494518890414276),(1150,1117012568181407864),(1153,8560329705973257527462),(1155,1116972980930379896),(1159,3800421130838347161625),(1164,1134991228535906436),(1179,1139534412930949280),(1193,1153058405952585881),(1195,67627347927078),(1197,1130473333042503774),(1204,463924093772251215),(1205,17114325164),(1208,1148536116574019782),(1209,1416241616446957777358985134688689933623803908),(1214,9445872508401713160340),(1215,34088551882774),(1216,1153061709319864540),(1217,6752183940748373975134),(1218,71335183677961894102401192),(1219,84122774044758),(1220,123709488226454),(1222,14094344325),(1223,140203907260576),(1224,32988906012697),(1225,1139548711078707320),(1227,17249017952),(1228,16912752736),(1229,1564844),(1230,10268885128),(1231,60480052568134),(1232,140204712886460),(1234,136350247354464),(1235,17249017982),(1236,12950091770787864870978),(1237,12064648055249806393410),(1238,140204712886453),(1239,17114603740),(1240,140204713124072),(1241,17248010360),(1242,17181909161),(1243,1153021568218480680),(1244,140200014946439),(1245,1139543212245663940),(1246,1062975421309026473),(1247,9076843046387410722982),(1248,968378385771675798),(1249,127008023134358),(1250,572017632124526614),(1251,15101214925),(1253,122060220317831),(1254,9445872502353861976233),(1256,17181909233),(1257,135802303979668),(1258,12483698857),(1260,1153054010859290784),(1261,30240126828564),(1262,936862535100989575),(1263,136905774579798),(1266,16712007863),(1267,16711606441),(1268,69521647099827096631287832),(1269,1143998427991883828),(1271,262470492037476332793191841836),(1273,17181909207),(1274,968374537145360519),(1275,17181909175),(1276,12617949331),(1277,109413554888838),(1278,16712122537),(1279,1153054008510218409),(1280,118210855846020),(1281,1153060609606779061),(1283,14765711508),(1284,1148518522240204950),(1286,1148557005348479124),(1287,1153061709319733421),(1288,7674566190327542120583),(1290,105015844151461),(1291,135254360342663),(1292,572010484829126688),(1293,855784546259771542),(1295,1153060607592603709),(1296,69825498669118),(1297,968374535467376775),(1298,9335052421375286984858),(1299,7010483406423381401742),(1300,84122707067016),(1301,2089209),(1302,77380661434356521475252377),(1303,572019281996005438),(1304,125908846813337),(1305,127005405552775),(1306,77380144857964063808397509),(1310,98409981984790),(1311,32989040254996),(1312,9076816019291618558130),(1313,8560172009060684734484),(1314,87971199107217),(1315,135254830145686),(1316,77682819070750989487849650),(1317,454896551270432809),(1318,127558718603428),(1319,8301967182756507205777),(1323,34088551882790),(1324,9445881522749001547998),(1325,116010624778388),(1326,103366375415956),(1327,74357424264358147099312296),(1328,76171182117838041390874820),(1330,454892702644117542),(1332,32989040255012),(1334,9076766473646994022553),(1335,1139538264443338957),(1336,463926291520200745),(1337,1107986125795016852),(1338,9224412492627606724791),(1340,51682885427219),(1342,441397847418920998),(1343,633898146676441616215547707565),(1344,391847256132993049),(1345,1148553161084747948),(1346,140204578291884),(1347,4685909891719534927897),(1348,30240126844950),(1349,29139205824520),(1350,118210788319255),(1351,508960090515308561),(1352,114905475416096),(1353,436871705521209361),(1354,633882126121282345673032933396),(1355,77380587633869427754893516),(1356,103366375415972),(1357,1139537711398584407),(1358,56628540219439),(1359,67627213692996),(1360,29140413874201),(1361,141304358969456),(1362,75318694191124),(1363,103366375415941),(1364,99517749108884),(1365,14765670421),(1367,69825297104947),(1368,391858252256043033),(1369,30830818381368988665061396),(1370,70126220757660545743331415),(1371,7895855029175781105673),(1373,104466222547089),(1374,81915763957782),(1375,140754602655920),(1377,117658549403664),(1378,238708374114467845),(1379,4685914399718014181426),(1380,391851654179504153),(1381,1044961022799282309),(1382,53332421533776),(1383,139103322169540),(1384,98410317651988),(1385,572010485164728400),(1387,29139205824534),(1388,572010485164728352),(1392,999887088206897294),(1393,14429904991),(1394,572019281996005414),(1395,92919471218836),(1397,15089828501747556081668),(1399,17181909223),(1400,14430011540),(1401,1121500773102272665),(1403,74357498236005667501957255),(1404,9445818464106941358256),(1405,74357129206533206764601396),(1406,60480052420678),(1407,495452589698629654),(1408,17181352081),(1409,9445872513349582291125),(1410,508967236468842544),(1411,1153060609002496181),(1412,1108018014988288207),(1413,572024230469492830),(1414,16712122593),(1415,1108003719121903763),(1416,118210789040275),(1417,1107986125593870486),(1418,9150553435095270719608),(1419,2028404386586195586886435954900998),(1420,12685058222),(1422,60480052568102),(1423,981902380337037398),(1424,16712122597),(1425,1026924081684324520),(1426,1144046262788087982),(1427,22542538678277),(1428,454893802491289620),(1429,152464114477142015958780054168560415612934),(1430,495452588557656105),(1431,4685981958109665878057),(1432,7181320242),(1433,436900846270357521),(1435,572024780225306694),(1436,140204712976573),(1437,1153045214430601376),(1438,1153060607928934560),(1439,633901773896041289189075361833),(1440,140753663131808),(1441,1153045214095081632),(1442,70126147096801536703266948),(1443,609136019573621941037767655577),(1444,32946918338680239438708780),(1445,77380661420841874503426226),(1446,574473998380395573308752715798),(1447,1148557009375109293),(1448,87971199107205),(1449,135800424702085),(1452,16174760113),(1453,17181409425),(1454,135254830145559),(1455,139104395649184),(1456,633902378470248625024578281678),(1457,139104999973052),(1458,633901773564580919047032856745),(1459,1153060608667295932),(1460,140200014921894),(1461,887293249366048900),(1462,9445872513900143747260),(1463,463901001410486280),(1464,9076843046387410083975),(1466,115461875736729),(1467,124807187701924),(1468,124806717800596),(1469,1013430327111630998),(1471,1148550411030290613),(1472,12148088965),(1474,1153024870982221999),(1475,1031423832416747653),(1476,1108016912255041711),(1477,9445881522744773197999),(1479,62129655373895),(1480,572019281995890736),(1481,1040435979809603759),(1483,572019282331623472),(1485,1008890439170834528),(1486,56631627399206),(1487,100617462030469),(1489,8855121781692070961176),(1490,140200014946454),(1491,1071978770998018193),(1492,140203907670193),(1493,108313439436965),(1495,1135039057156775977),(1496,8855464055267173736489),(1497,140752589291692),(1499,139104395649177),(1500,16980091054),(1501,756688860038086696),(1502,9445881518900173586611),(1503,12282282134),(1504,9445872504553489531099),(1505,56631627382820),(1506,1153054007906115744),(1507,1130533264211607716),(1508,77380587570812985120686244),(1510,15503908959),(1511,140754200363223),(1512,16712007895),(1513,1085491218543353992),(1514,15369183379),(1515,8855473082259450224692),(1516,125908847050900),(1518,633901773896658357116427010258),(1520,139103322169477),(1521,508929300297359377),(1522,108309143937125),(1523,139103321907345),(1524,1153060609002799278),(1527,103366241173637),(1528,9445881513949015679129),(1530,1080994217999442085),(1531,77380587620358628872519861),(1532,2150190453584585897409895756611588),(1535,1153054008510218385),(1536,12483698833),(1537,15503966423),(1538,14647012062339038109700),(1539,4685981958111746252841),(1540,140750106321049),(1541,1085494518219407496),(1542,123314603042287727034376258),(1543,138553499295951),(1544,1819512527668027438),(1546,1117025213370474616),(1547,508967237811044429),(1548,1130538760830238870),(1549,1139533865859792992),(1552,118211393142934),(1553,495452590638030889),(1555,990891435770577044),(1556,463924642386993193),(1557,100616052613255),(1558,140202162667727),(1559,7584178224),(1560,9445881516150992003248),(1561,968371786755506323),(1564,25994340335139282386731012),(1565,14094467093),(1566,1823994134646661126),(1567,508963389318750249),(1568,77380661434360918045065336),(1569,14429905077),(1571,34088551653395),(1572,88520819679252),(1573,69825498669088),(1574,16577495188),(1577,16980263117),(1578,12818825270),(1579,1080994217999442092),(1581,77078171589914098054824056),(1583,5903647236796637847588),(1584,70126220505421030774726681),(1586,8191210140627239051399),(1587,104466222629009),(1588,1153060609002873020),(1589,17114833111),(1590,21103644531929143198848045331077283846),(1593,9335097462319832539309),(1594,69827176046639),(1596,279807395833728110513388732462),(1597,120960373399685),(1598,1117015317564457080),(1599,1139547059596484728),(1600,139103321882676),(1601,9335083949869669654692),(1602,572019281996062790),(1603,69822679752751),(1605,1144034165945630846),(1607,1148557009710989502),(1610,17114521783),(1611,103366375375008),(1613,15369691284),(1614,103364830945329),(1615,140204713017532),(1616,436878303664742417),(1617,252569087675446006927650267140),(1619,81915763957768),(1622,1108003719927611575),(1624,463926290647785513),(1625,968378385771700374),(1628,1135006621900095622),(1629,32038969464754120205443078),(1630,122408425186410819356295234),(1631,119688342092277903713206338),(1632,33853833920188962826453008),(1635,277330608654923736974124138512),(1636,1153061706366836926),(1637,247725470584791078),(1638,1135025315879510148),(1639,906210194089666827543604756526),(1640,91816133935174),(1641,454892702778163205),(1642,463901001746030614),(1643,56631425687559),(1644,743156063674769425),(1645,59380540940324),(1647,463924644199129120),(1648,224305472905220),(1649,1080983771162443888),(1650,139100503318676),(1651,486444291670548557),(1652,14429888645),(1654,135254360342735),(1655,8412530502476195242009),(1656,609136625549358428175966994566),(1657,127557309087877),(1658,77380661380308928101482672),(1659,59380540940356),(1660,1153061709319864501),(1661,139100503318692),(1662,115461875736723),(1663,9445881521099197178046),(1664,1153061709319905485),(1665,633902378359595187678180262094),(1667,1153061704957354160),(1669,4685981960860659916841),(1670,9371914346387263750270),(1672,96114288681857373186736174),(1673,463893304023654407),(1674,108308808376356),(1676,1468220762757849127),(1677,76775645059172200757969032),(1678,463901001544548359),(1679,144296838723706290810476723457673614475268),(1680,56631426162767),(1681,77380660758732454125559833),(1683,7674638256168252850309),(1685,88255311515560969450618884),(1686,2040049),(1687,463901001544704022),(1689,1148550411634647238),(1691,1153045214564835488),(1692,140752589545632),(1693,139104932864183),(1694,87971199107219),(1695,99516540985477),(1696,139103322013844),(1698,9445881522745243041965),(1700,119859452272786),(1702,139103322128580),(1703,130298906689604),(1706,1148557009711120574),(1707,16980582646),(1709,950343643813716100),(1710,508960090381033489),(1711,87971198992519),(1712,10268844167),(1713,1153045214564942031),(1714,8560320698774741164228),(1715,1049447026616762533),(1716,87971199090823),(1718,8412530547011919970436),(1720,120960977502356),(1721,454896551404675113),(1722,1153060607928500248),(1723,990886487297138836),(1724,815243901531111464),(1725,1121500773102297223),(1726,1139548159443050557),(1727,454892702778335252),(1731,16980582615),(1733,98967322140813),(1734,16712122599),(1735,14765711556),(1737,74357424264358147300638888),(1738,53198824209243672341971077),(1739,15369732306),(1740,3800452665381587591190),(1741,55531914371117),(1742,423386197419933721),(1743,1153045214430232721),(1744,33539064520742),(1745,633901773121827541579378098328),(1746,9224480049372071608498),(1747,14765670533),(1748,53332488618009),(1749,103366241026201),(1750,53329870921750),(1752,140754468282521),(1755,9445881516150320775343),(1756,1153061707239112815),(1757,81917643235378),(1758,1108003719927685270),(1760,15503909014),(1761,15369142419),(1762,9335083949318839926916),(1763,1148545463832297679),(1764,391843405828882440),(1765,9445881521099398504670),(1769,1135039063399170237),(1770,1148555359906676919),(1771,10268885140),(1772,55529833930793),(1773,15369650324),(1774,74355948493288903081893908),(1775,10268868744),(1776,92919001432212),(1777,56629345574953),(1778,69826572509251),(1780,1153061708313141438),(1783,14094540948),(1785,9482765972356721746068),(1786,9224227824150620029075),(1787,391847256133115929),(1788,2804215865172004241414),(1789,123708817047700),(1790,135254830145734),(1791,1108007568553951367),(1792,1107989974488637606),(1793,1080994217999245484),(1794,77380144848956864620781744),(1795,136904097587335),(1796,81917643251765),(1797,114362498031749),(1798,1108003719927357575),(1799,16980304077),(1801,1153045214429700177),(1802,140752589652175),(1804,423386197419933718),(1805,508960090515251217),(1807,14430101639),(1808,1144046262788145329),(1809,103366643851428),(1810,131957302001805),(1811,1040435979809603750),(1813,9408911461862038323398),(1814,2576128490155799620174094440783916),(1815,15504023716),(1816,76473450461726243993059496),(1818,981897982155882520),(1819,99516138307731),(1820,123709689569415),(1821,423386197889835030),(1824,7600914342913118437519),(1825,135802840621203),(1826,1139547607070408852),(1827,8449626711987856973988),(1828,252559716987521837668862312452),(1829,1153061709319626935),(1830,139103321653272),(1831,423386199231766547),(1832,990907380098572422),(1834,1148557009711145149),(1835,47832447107091),(1837,53332488618001),(1838,62127776063527),(1839,122060220711065),(1840,572019281391935567),(1841,279807698028289527123580387394),(1842,122060220211335),(1843,2292162378722577750530310229311524),(1844,69826371084375),(1845,572017629976780822),(1849,262463237744553761983627837444),(1850,8412679160296561352741),(1851,792726454156722215),(1852,8892402627796626940069),(1854,262460819745340580137078677510),(1856,1008926177124515936),(1857,262474421489161483201370275844),(1858,122060220588179),(1859,1044931881915957381),(1861,119687567288493311217205314),(1862,14765203589),(1863,120960239321221),(1864,135802303979684),(1866,508967237542346769),(1867,15503908887),(1868,1153061709319880887),(1869,463904850171043881),(1870,4685972946511357853718),(1871,100616052613267),(1872,87971199082632),(1873,463904850170945558),(1875,1085497267938148548),(1877,454893802491289625),(1878,1153061709319946447),(1879,14610330271413866733609),(1880,16711983319),(1881,1139543212245418148),(1882,17181909221),(1884,55528894382085),(1885,3800452665381587591193),(1886,2150098843603716468584700197396484),(1887,486445391383273513),(1888,2804215876716876439558),(1890,53327991832584),(1891,810742502202318997),(1893,77380587633869427754885324),(1895,572024229798355023),(1896,5192923328738704825532679428243543),(1898,572019280922157135),(1899,17613609726801645310645872814238875652),(1900,15101255863),(1901,441397847687389234),(1902,6752080350259691896919),(1903,4501446951832817950759),(1905,5192925808548198156432496114892926),(1906,71335072983970160288530573),(1907,140204712902839),(1908,141304223744096),(1909,97315973308454),(1910,29140078370836),(1912,1008896482927362100),(1913,9482765963555997745204),(1916,1085497268072390852),(1917,846776247694762153),(1918,626467786025566774630070681732),(1921,132502493905049),(1922,138548733993092),(1923,10805313560),(1924,119687825601463185150787625),(1925,981897982156111924),(1926,104465886920839),(1928,76473081297118850762317849),(1930,138553566380241),(1931,1035947774888738918),(1932,936857587298934929),(1933,9408924967160610463913),(1934,141304357847136),(1935,633901773564567417045451612256),(1936,1153061704487477408),(1937,140204712468633),(1939,981897982156013608),(1940,123615875086315979421130761),(1942,8744801638765108428936),(1943,633898146381262183640384176297),(1944,508963388110798895),(1947,1040435979809603753),(1949,1008905832266203190),(1950,139103321907369),(1951,125906229469320),(1952,1008906931979452512),(1953,572024230469156911),(1954,572019282331172911),(1955,574473093752453557095543177385),(1957,8449545643346273575048),(1958,119688342092259209330933804),(1959,9445818437715709345952),(1961,1116993323036344440),(1962,628947897750361596845895303334),(1964,1116976830361927800),(1965,1139532215585505332),(1966,391843406298685460),(1967,1117016417612955768),(1969,132506520756388),(1970,10268770439),(1972,846776247426293908),(1973,495452590436704303),(1974,508963389318815791),(1975,9150233644884560715857),(1978,132506654990502),(1979,1139546510780178601),(1981,9335065932723052249140),(1983,8560325195776425787526),(1984,626473529050466816413817823404),(1986,129757741392005),(1987,1112516666678870180),(1988,1143998428126150782),(1989,97314363261008),(1990,311992928758700120052307689494),(1991,9445818463007429730480),(1994,633901773527669423099382169712),(2000,140204712960191),(2001,633901773527709959895349821600),(2002,9445881522749001294014),(2004,1139536614974398628),(2006,262463237818372264576912883718),(2007,77380587498685011130130452),(2008,140754200477925),(2009,8560221604188903317640),(2011,16980336836),(2012,1044961022799421573),(2015,851279296895164548),(2017,74357498236005667501695111),(2018,1044937379474096264),(2019,1080995317645164721),(2020,140749770711193),(2021,1139537711600148649),(2022,22541666254865),(2024,1139515721367593129),(2025,572019281996046430),(2028,626469297182814283415147675800),(2030,9445872508951535780017),(2032,38387564236863727164506116),(2033,4649056922774018629678),(2034,932333093527847048),(2037,100616052613256),(2039,2292182186367927534890498210152492),(2041,32946918338681888840368172),(2042,391835709717291015),(2043,9445872500152154193972),(2044,1067422938258866223),(2045,77380587633869427754893521),(2046,77380661434356521609126057),(2049,4095636590559383044100),(2051,1139510223205376148),(2053,1153060607929049248),(2054,124807321936022),(2056,436896996302168089),(2058,124809201172684),(2060,9076622340864987152534),(2063,74961813071865716085694484),(2065,29139474219027),(2066,391830761445163027),(2069,1067408640581115924),(2070,77380587588826833874542796),(2071,9335092958720138051752),(2072,1139532215585407016),(2073,77380587498685011130130457),(2076,74960115971435126545883161),(2078,684626314707345432),(2081,810731505945059460),(2082,120959433744517),(2083,1044961022799741061),(2084,1139547059931512928),(2086,54432134520902),(2087,139104864895072),(2092,1040433780786299047),(2097,436896996301938708),(2099,860239211713191958),(2101,5192925808548567077751486390018073),(2107,88520685461526),(2109,990907376541417604),(2113,5192923328738667936548134455541872),(2115,1153060607593390261),(2116,633901773527673929447788191856),(2118,1153045214430617753),(2119,140754468741327),(2121,9445872508401713160345),(2122,633901773527669425848026833065),(2123,1153045214564942029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc46b81190541 0x21340dd80b3117e 0xb4416d82dd05aa 0x23b477486570476) (w 0x342df8007124e 0x23c05280071256 0x424a047c2e9032a 0x424c6ba40a58ebe)) (q (w 0xb9e0e28d9e8167 0x654047875f0165 0xbae84790828167 0x3fda187c00704f9) (w 0x385400a432f837e 0x1bfc0758475069b 0x154c410906b0712 0x94c709869486c7))) (q (q (w 0x141c0bc42538cae 0x342c11f862102ae 0x32146038b1d04a6 0x40c08583630cae) (w 0xba47d7830f065e 0xbac4be80ef0aa6 0x65404780b3028e 0x8ec1738bb084a7)) (q (w 0x23c449a827d127e 0xba400382eb04a6 0x23c05981470aa6 0x2ce047875f032a) (w 0x8ee21a80590855 0x21dc3af80b12111 0x21f48468c8a8163 0x2ac2e8817884a7)))) (q (q (q (w 0x1a4425485a90ab6 0x72412981798cae 0x3edc38b86310c8e 0x154c6cb86c707e6) (w 0x41aa058c75f0162 0x18c414e81c902f2 0x154c6cb86c70e2e 0x2c63af80b1028e)) (q (w 0x1c720bcc9eb10f9 0x543238fa91f7e 0x1fc71c842d081a 0x3edc7468a3110d2) (w 0x139c36586c707e6 0x2ca0e4c5531b2e 0x654174808f0162 0x1bfc1a68836811f))) (q (q (w 0x42c08180eb08ea 0x3ebc46183890872 0x22a43af897d01de 0x24940ca89330aa6) (w 0x3c5a058c007011e 0x1d7c38b86471c2a 0x365c36383f31f6e 0x23c49285530162)) (q (w 0x3d945cd408f800e 0x21b404980071bbe 0x64c058c08f000e 0x4252052c0b1014a) (w 0x29472640b3a10e 0x2d9446b40a58162 0x12fc3568715152a 0x7c445f80f90c32))))) (q (q (q (q (w 0x23c17d86751836 0x64c003875d014a 0x46c0ed8ac68163 0x3f8c51f41938cae) (w 0x1c493872101f2 0x64c49841959bee 0x1c1828df7032a 0x3c820c9c5b71eda)) (q (w 0x3b7a129ca0d20ee 0x2c74280827d8e4e 0x195c08d8c851cd6 0x64c45f82531262) (w 0x16dc00382390232 0x94e0d58ad68327 0xc447e88bf706a1 0x80c12988bf0712))) (q (q (w 0x46c6428b1d0a0e 0xe647fe89310cae 0x23c11c819311ae 0x29400389231256) (w 0x9f473541938162 0x1ec4184876e84fb 0x18a439382150d76 0x39f41688ff8842b)) (q (w 0xdec6cd83cd0e3a 0x249c11c80f9064e 0x213214ec8d70742 0xbe40aa82e7835a) (w 0xa7438983cd01f2 0x12ec39686b30de6 0x2e7c45f8253042a 0xe845df8f410036)))) (q (q (q (w 0x1004101827d11ae 0x321458e85070a02 0x64c77486570236 0x23b4491892b0b6e) (w 0x2940478239000e 0x46c77141938162 0x16b43b48f950ab6 0x154c059411b967a)) (q (w 0x6fc08d40b38ebe 0x51c22b85530472 0x204208dc75f000e 0x6fc70a900b167a) (w 0x64c2a9875f0236 0x29605880a5011e 0x2e5a058c10b1071 0x1004287411b8506))) (q (q (w 0x137c7274193822e 0x94e309805a842b 0xa7657f83430bd1 0x1c27f825310d9) (w 0x94a174c0a5011e 0x393404780a509fe 0x1d7c4e6425385d2 0x365c365815285d3)) (q (w 0x3547028f1e85d7 0x183c31d875d05f6 0x177c2808ac681ab 0x24c432b829d138a) (w 0xc141a48211032a 0x65600381191bee 0x24c47748e4b1da1 0x21d45df429d800e)))))) (q (q (q (q (q (w 0x4032187c10f0a0e 0x184c7c285d31e82 0x24405e884c865f 0x1a44254816d00f2) (w 0xff41978631172e 0xfcc309830f15fe 0xa7432b8edd0742 0x354495819511ae)) (q (w 0x2ddc0a94079800e 0x1e445f81ed0712 0x7bc1754079800e 0x76c13e40bd9b8a) (w 0x2bfc394850e81ab 0x2f20a9c1190796 0x1e42a9814705d2 0x1e604780a504a6))) (q (q (w 0x1c492875f04a9 0x28b2052c07910e2 0x3e455940bd8e8a 0x236a0cac23902db) (w 0x236a0cac1951e7a 0x275413f8f5d170a 0x1b2438080ef1df6 0xe2421c80bf0356)) (q (w 0x1d7c0ca88c3126e 0x1c4928553011e 0x2fe05280791266 0x154c17481951185) (w 0x1e449280bf014a 0x57203cc08f000e 0x343ae8079063e 0xe24449408f800e)))) (q (q (q (w 0x296003808f117e 0x1c4c0478083117d 0x34003886d014a 0xe43c4883a8107) (w 0x3bc479d83110742 0xc32047c31f11ae 0x159c327869d08b6 0x143414f81cf0ad2)) (q (w 0x136c38e83390a16 0x312052c6c70d9e 0x1c7432782a50532 0x13042668e810dfe) (w 0x3341c28c00817f 0x1a442680a3017e 0x5540ab883b035a 0xe2407781030216))) (q (q (w 0x2fe452868b0eba 0x46405f80a509ed 0x1d741c489270bba 0x1e40a387b9001a) (w 0x23a052c007114a 0x692047cf3b0206 0xe3c2fc84a50942 0xd241a381770406)) (q (w 0xc0c36683150626 0x130421640bf8d86 0x55c0d68069109a 0xcd407784f302aa) (w 0x153c60d840b017e 0x23c08c80a50d16 0x20c0a387b90712 0x344528ee90e8e))))) (q (q (q (q (w 0x24c2041c00700f2 0x23e00380831e46 0x934047872102b9 0x1c03c886d045a) (w 0xc0c77d408f8106 0x2961c7899b068e 0x3f1205fc2f91575 0x182480382790442)) (q (w 0x3d740ac80ef00d2 0x29405f884d035a 0x3f2c1c488d70232 0x20c04781470f72) (w 0x225a041c00700f2 0x2a6c0038503017a 0xb3a047c08300f2 0xda052c3590332))) (q (q (w 0x154c3cd4037852e 0x316041808f017b 0x18243ad84d10119 0x20c2a980790166) (w 0x2212041c0c5011e 0x1c3c006408d83ee 0x2a6c817808f878a 0x29c2dd83f30ba6)) (q (w 0x2ce04180790bfa 0xfcc2e981c9011d 0x1e42fe80a70b76 0x23e059831f0106) (w 0x2dc474084131f65 0x1b0427384e507ce 0x106464e814c818b 0x1c4431d892b1dd2)))) (q (q (q (w 0x1b8c46b8f5d0356 0x3145ec80b501de 0x1c3c3858be3109a 0x34452892b10da) (w 0x29bc05381cf000e 0x17f41f985d30c76 0x38bc05981f70b76 0x1e047808300f2)) (q (w 0xf9c71c84130855 0x35dc6cb8fb70206 0x2cc0fb80070aa6 0x17f42e980a70c92) (w 0x20c2dd8e2f07e6 0x32ec525400780f2 0x1dd43e3400d9afe 0x274c38984f680f3))) (q (q (w 0x20e08486ef0d82 0x1cba047c55b1c31 0x9fa053c6f70722 0x1c142da85ef14fe) (w 0x2ea467f86c50e06 0x2ce1d187510cd6 0x6a205ac10b170d 0x162c1c640c58112)) (q (w 0x53648b895912aa 0x57631286230bc9 0x2aa0cac1410a2d 0x245c0a6872115c6) (w 0x1a1473c40ab91ba 0x53613984470996 0x16aa0ccc2051dad 0x13d20d4c5730a96))))))) (q (q (q (q (q (q (w 0x13120e4c4fd057e 0x23dc49e41db8afa 0x121c826422d925e 0xe045ac424d9a42) (w 0x94e5e28b411766 0x1bfc2688d971ff5 0x15342d484e50a9a 0x95213ec56f04ab)) (q (w 0x3e8a12ac75f0ae6 0x1c6c38b89d90716 0xf4214ec75f0aa6 0x33ec1c481f30756) (w 0x1c5c3b48fd8857f 0x95414e82bf0aa6 0x1da44c9429d8ebe 0xa7400385531a76))) (q (q (w 0x34ec4d2429d8ebe 0xa7614e8591000e 0x1dcc1a886bd16c5 0xeac1e78fdd0602) (w 0xc441c4875f03e6 0x2f605e8be719f6 0x21ac45190331225 0x2c441f142bf917a)) (q (w 0x2f8470781851016 0xafc12a84e3159e 0xa7405e875f0aa6 0x2f241c58034857f) (w 0xfc432384810e3e 0x358a01ac75f0992 0x3a1442342cf8aea 0x2f846d185751bfa)))) (q (q (q (w 0x423a174c6e509c6 0x1b1c0bf42eb8ebe 0x191c38b8b670d8a 0xba417583fb163e) (w 0x1d7c05e82bf0aa6 0x2f679e829d04aa 0x5fe1dd8a1b1771 0x17e214ec9570e59)) (q (w 0xd215fc5bb20b2 0x15d469b40358aaa 0xc063728a6c85d3 0x2cf42a9876906dd) (w 0x70c12a875f1856 0xb7434a40bd817a 0xc361f18ace84ab 0x91c00a8553059d))) (q (q (w 0xba2123c75f04fa 0x138c123430f837e 0xcbe35e8c18848f 0x2622123ce0f048d) (w 0x1cc2174c2e91892 0x202a1a6c5650cba 0xd8e5878a470a62 0xdbe33b84151c55)) (q (w 0xe160a1813b07c5 0x760ac801d02a9 0xe3610984011591 0x3321ddcc2f1299) (w 0x14cc2ac43c5838a 0x27021eec4fd09f2 0xe0c6fa43df8742 0x2de456543e18e02))))) (q (q (q (q (w 0x11c2f3440183ee 0x11e1328159008a 0x9961f283e70a29 0x10563e288270c71) (w 0x2d2a20bc4b1182d 0xa5413f8a8506da 0xe8c1d983d507a2 0xdb618b8b58852b)) (q (w 0x228a20ccb191ed1 0x10e645e841b99de 0x1efa221c0071179 0x2e3c14184050fd6) (w 0x15aa229ccdb172e 0x1d0c5b644579352 0x154459d445b8dfa 0x1e603c82de88df))) (q (q (w 0x101223ac3910975 0x34642f144799356 0x1d644da44878bca 0x127e1828aa0891b) (w 0x2d0a256c7651369 0x152c2d644c5837e 0x140e022815689f7 0x195c10185f9106d)) (q (w 0x20d4735834b0caa 0xfa428f810f0282 0x146a282c3e707ca 0x3c62297c3e707ca) (w 0x2a34735454d89a6 0x261a2aac657145e 0x14f440c456789fe 0x20d441b81b70ba2)))) (q (q (q (w 0xf9428d86e50dc2 0x145c2ad856707ce 0x31e229ec3e50ace 0x206c3488c850916) (w 0x10c421686130952 0x195c1f283e307b2 0x1a461d81568917 0xf8c15088190916)) (q (w 0xf9428b810f07ce 0x353440e448b8ab6 0x122c2af8e810acf 0x115422783e707c6) (w 0x20d41c983910892 0x20dc29e88390dca 0x1f2416f448b8dc2 0x337c3dd86950366))) (q (q (w 0x206c63c86350956 0x205c1f48631137a 0x165640c83e307b2 0x1a445c784b108f1) (w 0x91c2f18e810b2a 0x84c40e86af0dea 0x205c57285d11616 0x14f441c84ff07b2)) (q (w 0x1b9441a83930722 0x122c37088370cae 0x91e224844f08aa 0xf9474085791bf9) (w 0x91c2248455089e 0x17bc164868288f3 0xf9c656448b8bea 0x122a2cec3e5048e)))))) (q (q (q (q (q (w 0x113c39082470c12 0x16be34383e907ca 0x206c2d78eab1031 0x1c84123848b0bfa) (w 0x1a1c1f483e5089e 0x167441a853d1072 0x33bc30488188b3b 0x17f42ce886909fe)) (q (w 0xfa41f287210916 0x14f441c82470d0e 0x159a23cc479089e 0x38b2245c3e707c6) (w 0x148c23585650512 0x357454786910d2a 0x11ae25b81b30cae 0x9922cec7eb090d))) (q (q (w 0x5045df4247848e 0x12a47a5881084cb 0x2442ca869108a6 0xd0c15080191032) (w 0x13c132883508d6 0x1abc1b386f50bc6 0x2b9458582030562 0x122c74082470ab6)) (q (w 0xf8c22a83d9102e 0x13fc224844f07ca 0x20dc32b853d1072 0x355c40e424788f2) (w 0xe2440e42658dae 0x20dc370850488a7 0xc36186881c88d7 0x1cb42ad865708d5)))) (q (q (q (w 0x336a235c2470e5e 0x3a4440d81cf18f2 0x84410588191eee 0x20d43708345106e) (w 0xf642ad8c430a0a 0x28841a6881d08a6 0x11ac37b86b3048e 0x113c224830d1d02)) (q (w 0xee441a430d88aa 0x17e436882030622 0x1cc441b86550dc2 0x11ac379830d145e) (w 0x91c1f383e507d2 0xee60878516861b 0x20d439686b3068e 0x28bc2ad83e50dca))) (q (q (w 0x91c37088370cae 0x20d40a0852e87b3 0x19542fc820314ae 0x28bc3988869106e) (w 0xf941f4855b061a 0xf64282824707b2 0x162c4104247848e 0xf9c1f28515048e)) (q (w 0x91e12388210dba 0x355a186c2dd0d2d 0xc1441a83d98db2 0x184477e44539afe) (w 0x3bc40e84531022 0xf9c1f183e909f2 0x11242278239063e 0x1c40e445388aa))))) (q (q (q (q (w 0x91c58f8453120e 0x114e22a8449089e 0x1362235c3e720f5 0x11e621584310122) (w 0x186c48380070ab1 0xf941f1868708f2 0x113c22a8247163e 0x11ac22988190892)) (q (w 0x114e1f383e30ace 0x27da235c3a9017d 0x11e636c83111492 0x3a0423c90631069) (w 0x2dd46a680ef1072 0x1c47e84f909ea 0xf9c1f183e9103a 0x113c22a8247163e))) (q (q (w 0x91e22988690892 0xdd2229c311170d 0x29821bace3709ce 0x122e21584799aca) (w 0x91a282c10709f1 0x5c297cce30022 0x284229ec4c91c72 0x3c4812456780f6)) (q (w 0x16be7c481668b2b 0x179e4da861b0105 0x37cc01e84290b5d 0x259c2f389530106) (w 0x13e2041c8cf13d6 0x186c37786c11a2a 0x16be49f86071296 0x1bc430b8bf712cd)))) (q (q (q (w 0x16bc19889a70dda 0x233c4b281ed039e 0x179e36a8d8c8b5f 0x1bc43608d6709f1) (w 0x185e3b286078dda 0xb1c05683510289 0x111c2c781a50346 0xef41e48d4907ba)) (q (w 0x139c27287131632 0x13e427e86c109c6 0xcc419686171756 0xcc430389650536) (w 0x252a056c9650536 0x46455e41a39786 0x69451e8334834b 0x69646781190416))) (q (q (w 0x25940d285e71295 0x3ac467741a5916a 0x31546bd432d9242 0x6944738aa71042) (w 0x27e445a887d065a 0x233c04185af015a 0x20c43e81af12ca 0x172c4b3408392ca)) (q (w 0x20e4b280831262 0x2b601e85cf03fd 0x13f42bb803d03fd 0xfcc5a28d96834b) (w 0x69401c81ff0c22 0x1d940df8d38834b 0x6942a8854b1916 0x138c676432d863e)))))))) (q (q (q (q (q (q (q (w 0x239c808892113be 0x153c2ab89f71916 0x24c443e8967134e 0x4112196c965065a) (w 0xfcc5a243bd807a 0xc7c19681a48793 0xa6c38c41a592ca 0x41c0ff81f90b9a)) (q (w 0x1b0437880ad09f2 0x259c6ab87590d7a 0xf246ed40ad863e 0xa6e2c1809683ff) (w 0x2b64b280ad0349 0x59c27c803d1f11 0x41c7c4899c834b 0x24c37786c1034a))) (q (q (w 0x69605689650c36 0x239c18281cf1541 0x276a196c87d0db2 0x186c37543c9839e) (w 0x2b40d289b3065a 0x4e468640ad92ca 0xcb601c84f8834b 0x9fa041c0ad0105)) (q (w 0x145a056cb13062e 0x6944c441e183c2 0x138c4e3854b1916 0xec4546815487bb) (w 0x61447343b1835e 0x5e45ea89db1042 0x3bc27181cf10fa 0x259a2c7cc9b0072)))) (q (q (q (w 0x208406e83630aae 0x276c47386e5030a 0xec21b1c0ef09c6 0x233c08188210822) (w 0x163c1ee893106c6 0x3bc15383f3039e 0x145a1eecc9b0072 0x33c22c7c49d0942)) (q (w 0xf457845af9f86 0x68e4e181a28b9b 0x68a196c4e30659 0xfac49f84e3039e) (w 0x68e1ee803d034a 0x202c1b183b102f1 0x3edc62984f51262 0x13e40778967159e))) (q (q (w 0x68c27181cf065a 0x68e2a884ce82f3 0x214a0bac70702e9 0x139c67e41a588ce) (w 0x104c03d842e865b 0xf767c6834686c7 0x2484217c00712cd 0x20e0418179099f)) (q (w 0x14120bcc56f012d 0x40c27b450587ea 0xe246e945cf89ce 0xa14141832a8c0f) (w 0xe407083e48c2f 0x2d4408089188c57 0x172c0dc816902ca 0x40440e812b0373))))) (q (q (q (q (w 0x2daa317c5cb020e 0x18bc0dc84f91ad2 0x70c3768b530d82 0x3e3a0dcc591132e) (w 0x3b14431462f8c8a 0x40403f88688c6f 0x1a4077802d0c6e 0x202c20480108c6f)) (q (w 0x3c2a334cfb70c8b 0x19d6298849508e2 0x230a1fcc3f91bf5 0x22244664677990a) (w 0x1a267d08fa48d0b 0x1f0465f86f51615 0x1efa345c7e90fd6 0x191428d459d8b3a))) (q (q (w 0x138c7078a470b06 0x369a347c1410d1b 0x4e4132869b9eb6 0x138c3468a1719da) (w 0x1742132c8cd0dae 0x22f4464868d8ac6 0x27dc13289d1116e 0x226c34288cf0eb2)) (q (w 0x230c46685cb117e 0x158c57242658bce 0x233424682648b97 0x1236007810c84cb) (w 0x3c2a245c3f30915 0x336a342c553059e 0xa0e31a8b970506 0x18d61fe840f0ced)))) (q (q (q (w 0x19de39b8fc7079d 0x182e3b1860b0dd1 0x1a762ad856315f5 0x121a35cc2651195) (w 0x6bc56c46c98d16 0xbb45dc8fdc8dd3 0x146429c86d08dd7 0x3be2070c0dd01c2)) (q (w 0x4e443445198c7a 0x504372851e8a73 0x6cc72f88628df3 0x19d42498e5e8e0b) (w 0x22fc6d488630886 0x3d6c2a184a90aa6 0x1c2e3a88dca8ceb 0x2332387c0a30341))) (q (q (w 0x37f233ac6b90cea 0x18fc77c46b98dae 0x168625b85a08c7f 0x3c2a388ccd71a39) (w 0x9f2389c5830b12 0x232c22188bf1de6 0x1d74375471f84ca 0x110c33a82a68dd7)) (q (w 0x110a33ac2651196 0x1c9e13288cb054e 0x1c9a344c6dd0d11 0x191421547278a9e) (w 0x110c3938e0f07e6 0x1c9e33a82651196 0xd413e830f1e15 0x99446584430ebe)))))) (q (q (q (q (q (w 0x65201ac7270c26 0x18dc21641958ab6 0xd445f8c9b07e6 0x99446584430812) (w 0x1d1c34440358cea 0x110c7ad82a6861f 0xd601a82651196 0x16ec2fe82c90be9)) (q (w 0x19fc34186e1081e 0x230431a84428593 0x2246ad45f5806a 0x232c27184428c6b) (w 0x383c221463784ca 0x38b233ac2651196 0xa0c2cf84170abe 0x230c5eb85430aaa))) (q (q (w 0x33b435e86e1152e 0xd446088c51172 0x191464088bf0d0e 0x3c2c61688cf0906) (w 0x99446586370886 0x4bc38985168507 0x150c747455590c6 0x145412384950b3e)) (q (w 0x1b940c28b11032a 0x320445f8283116e 0x18dc2218f0b0c8a 0x22fa0cac2651196) (w 0x15540ca8c81035e 0x99446584430c8a 0x65437f8eca832b 0x110c7078687006a)))) (q (q (q (w 0x10b20cac2651196 0x17d4467428387ea 0x99446581950e8e 0x91c241869a8beb) (w 0x4e42db84170d92 0x145c0c688c317ae 0x17d470787131806 0x22e40ca8747119e)) (q (w 0x230422184ff118a 0x22fc31b8687006a 0x65613288cb1902 0x16a22fac6dd0cc9) (w 0x22fc77984d11ef6 0x28922d4c1951192 0x383c27a86450076 0x232c221841109c6))) (q (q (w 0x232c2218a0704ca 0x156c7ad863784ca 0x99446584430812 0x167c2a186368ccb) (w 0x110c20485a90362 0x1c4a2d4c2651196 0x110c33285a91c1e 0x16a642182651196)) (q (w 0x1aac320841f0cd1 0x13543ae82ff0d52 0x65446486550b52 0xff401a88c1133e) (w 0x232c221840f1186 0x186417e441f84ca 0x19d434242fd89aa 0x22fc0ca8ef30e3e))))) (q (q (q (q (w 0x16a613288cb0886 0x14e628b818d0a71 0x160c29c46378ab6 0x9944658443083e) (w 0x232c22184e91b4e 0x2a7c39744e984ca 0x3c2c7ad84e88c83 0x82c74e44e98cea)) (q (w 0x1864461889b1846 0x145c67986e1021e 0x1be445b86370d3a 0x107c46084430ab6) (w 0x65446484e9097e 0x99446580350b52 0x18de33885f4806b 0x13a431b8035119d))) (q (q (w 0x232c22181951192 0x3a3c29c403584ca 0x210c382859f0a86 0x13a425f841f174e) (w 0x232c22181951192 0x117a29cc5a904ca 0x121c3f487c1035e 0x1cac46186af0dea)) (q (w 0x22e429c86550cda 0x233c24184ff118a 0x65446484e90c6e 0x16a413288cb0886) (w 0x99446584430aaa 0xd42748447083e 0x99446584430b12 0x161c2fa403589d2)))) (q (q (q (w 0x138c01a41958ce2 0xd613288cb0886 0x319220fc7431a01 0x4ec1aa44438752) (w 0x2fa2274c6e50632 0x3741f245398eba 0x155635c8e0710fe 0x68a01ac0351199)) (q (w 0x4c24641a38ece 0x13d401d8540891b 0x16a63818d028077 0x1ce41b582cb14b1) (w 0x17d63a1836b8dfa 0xe161fa83851b81 0x93231bc12f1339 0x109c28d424d890a))) (q (q (w 0x3ec00f89da890b 0x30041e24665958a 0x120677284808cd3 0x22f4338c0f910d5) (w 0x19fe01083ec8ceb 0x2bda342c0071211 0x2902344c6e30826 0xb2c1ac44ed89da)) (q (w 0x1b8c11588130d37 0xdc40818a5c8d3b 0x16ec37184e70da2 0x40c19c43718622) (w 0x7cc2ea82a30d53 0xc442dd822b04fe 0x3741aa46c986e2 0x1be637186c90622))))))) (q (q (q (q (q (q (w 0x7cc2ea82a30671 0x29bc37f80168547 0x1c143848e508e0b 0x19e434e80e90da2) (w 0x127437c82a304fe 0xdc436489030be2 0xc442dd86e30026 0x175c56583e281d3)) (q (w 0x8bc1f281f706e3 0x3a42dd85f10bde 0x91c41446c98dc6 0xdc61b881f70df3) (w 0x7cc15184f10bad 0x2c9439983ad0da2 0x240c031869d06b2 0xc442dd8371045e))) (q (q (w 0xa8e36486e301d2 0xf942e986990855 0xa8c3448fb907e6 0x3a607485bb0d92) (w 0x17b418883a11c4d 0x8ac34d42a381d2 0xc44371827f057e 0xc441ba8aa90546)) (q (w 0x4dc2dd86e30206 0xafe2ab871c826f 0x2a621acc1f31c8d 0xdd61d58b1903e6) (w 0x1b8c11785f90596 0xc443c482a30b76 0x1be408584528547 0x4dc07485fb0546)))) (q (q (q (w 0x4de0f98c8281d3 0x13e2151c3fb0ba5 0x113a165c4e5091a 0x2852229c101020e) (w 0x40c05844f1862e 0x17b61f9863e8163 0x22422fcc4cb0869 0x3fd43b845fb81f2)) (q (w 0x154447e463f833a 0xb1c11846998a96 0x17cc25386e300ba 0x1d1c72544a78bde) (w 0x1a762a98c1a8d37 0x3bea058c1090161 0x6f452746c9870e 0x1c162a89096837b))) (q (q (w 0x1002015c6130055 0x5041ef44018216 0xe6e1cd83e087bf 0x31a21bac39f06e9) (w 0x153c5e043e18eba 0x2ce36f80b28e13 0x3e0220ac6210829 0x9cc7a347138d7a)) (q (w 0xae015805a8e3f 0x408a02dc76704a5 0x204316425381e6 0x1c9e1d58f368c5b) (w 0x380228cc3f10a31 0x28d43294733875a 0xf9c18088348ca7 0xeac1a8430187ca))))) (q (q (q (q (w 0x1cf6665824286a3 0xd7e1af835d068d 0x1b842dd85fd137d 0x1d6e37288da8e8b) (w 0x17a23b4c0071165 0x13ea3b9c2b10572 0x12b445944fb8ae6 0x1e2676c88e48f03)) (q (w 0x3ad44af8c071279 0x2664182826500b6 0x82c2c889970692 0x2c3436989670f02) (w 0x5e478a84c484cb 0x43c08c891f0dae 0x265c0dc887b04ca 0x1b5458641798b22))) (q (q (w 0x27da0bcc1791292 0x5e447281b9932e 0xfac53841798b22 0x1b564cf893c84cb) (w 0xc2c06b8edb188d 0x34ac3d287750ed6 0x2f0c67b8025051a 0x152c6cb40d78b6e)) (q (w 0x1d4c691476b89ca 0x2bfc287872912ce 0x4641fe87298796 0x4643944781923e) (w 0x1e5663c86908e53 0x26bc4b386570722 0x17843ca479b9212 0x1e6c1a3834b0616)))) (q (q (q (w 0x3db42a585211212 0x3c5426885b712be 0xffc49e81190952 0x2aac0aa45218e52) (w 0x152c2b985ab0356 0x15ce290811909ca 0xd2c53e82b90f85 0x82c61181d30a02)) (q (w 0xfac45985c71d76 0x30f4034842d17a6 0x16c40d5815502b2 0x46448489550ece) (w 0x1ca41c6893d0b6e 0x8e406b41d38a42 0x10b421983eb0c3a 0x5540ac8ad700d2))) (q (q (w 0x3544e240d78bba 0x2e9c4b386550b4e 0x6b42d8885b0ea6 0x15441b980d70356) (w 0xe3408c890912aa 0x257c7b685730a42 0x5e449e85b703a6 0x16ac0d580d681ab)) (q (w 0x74c4af8f6d01aa 0x16dc08c890912aa 0x14840bc838d127a 0x10b43198be481ab) (w 0x56400e80691d06 0x7c0128dc881af 0x171c2e186331d06 0x6b442d41d38b6e)))))) (q (q (q (q (q (w 0x74c1f5854d0867 0x1484394895501ae 0x46428584dd14f2 0x3542ad8ebb1166) (w 0x12841b940d7927a 0x186421583ef0ca6 0x22cc06b895f0ece 0x15cc06a855b1d76)) (q (w 0x156c14840d58a42 0x169c32a8d9d0696 0xa844b381190416 0x184c30688b312be) (w 0xfcc3b58f150856 0x247c08c878101aa 0x5640d9885a81ab 0x271206bc0690122))) (q (q (w 0x54c2b181d38bc2 0x6bc00e41538232 0xe5c3ea89090ede 0x143437d88ac803b) (w 0x741cb84df0faa 0xa461088119067e 0x3c6c49e8e6712bd 0x25fc46680d71e7e)) (q (w 0x156c2ae85610bbe 0x4644848e3b0796 0xc2c4b383a90422 0x38ec1a3834b0ac6) (w 0x1574148433f8232 0xa4453c801c8523 0x54c108838d0232 0x17140d28bc28523)))) (q (q (q (w 0x95c0f6893d0b6e 0x418c078815900d2 0x275453488cd035e 0x80c148835b06ba) (w 0x696459838d0232 0x395c2b1830b0039 0x169c15c8d9d0692 0xcfc1c68119034a)) (q (w 0x36ec46641a59166 0x41608281b715ce 0x73c30481a51291 0x21ec06b82571f8a) (w 0xd2410189d5020a 0x22cc185835b06be 0xe442bf8966820b 0x24bc06a8949068e))) (q (q (w 0x13fc466830b020a 0xa4617d83d4820b 0xcfe08c85631b31 0x2bca1a3c0891231) (w 0x2e04782435f8742 0x35a440e43cb9bc2 0xf2c0db817d1a7e 0x29a465d89da8797)) (q (w 0x14363a88cf48943 0x369436d8a8712cd 0x239440e8535062a 0x3a47dc89fb1ae2) (w 0x13941fe83f30b76 0x139401c8dda8a43 0x12fc2098373103a 0x2f541a384350862))))) (q (q (q (q (w 0xd1e28c83f31c5e 0xc5c38384e51b49 0x16d4584827f06e6 0x14642f685bb0dc6) (w 0x16ec6e085af0a9b 0x23a2aec6e1081e 0x12fc33684a70406 0x3184497408f9eea)) (q (w 0x46404783730ed6 0x247c1a3851910f6 0x259c2a688e50aba 0x2332047c5bb1a66) (w 0x1dac49785211b5a 0x21ec47283730232 0x247c1a3854d0a32 0x23c207840b0826))) (q (q (w 0x2f647288ec6811f 0x207401c8576868f 0xa7c23d834709ce 0x38bc1f985d314c2) (w 0xd1e04785bb0826 0x129e1f88f2d0ba5 0x16ec04783470915 0xd1e58c8a98811f)) (q (w 0x1dec245ce8b0305 0x5cc0c745218ee2 0x1536273877d02e7 0x35121e5c1090795) (w 0x61c0ad455d8716 0x704522418782aa 0x61c3f2867e8ae7 0x61e7fa88531bf2)))) (q (q (q (w 0x2bc22bfcb8914bd 0xbc52645c3805a 0x30a22efc6cb168a 0x1d9c05745e18d6e) (w 0x17b630080b2815f 0x187613f8a8514e9 0x194e2e9847b14c1 0x922336c75d1e9d)) (q (w 0x386237dc0210052 0x1d44148415382a6 0x1c1e0df85b08523 0x1e22d4c4510b51) (w 0x1e634886950512 0x5d2394c11910bd 0x2d620bacc670626 0xbec1c486eb1646))) (q (q (w 0x816102873c8dd7 0x2d1a39ec98f0069 0x2dba1b6c3d506da 0x1df616882ff156e) (w 0x2c7a3c0cb190069 0x1a6c77385310aae 0x1e6e2688f2e8f2b 0x28fa3d1c3890069)) (q (w 0x51c58c80350cea 0x27e465c47b386f6 0x5623dccb190832 0x3f1403480910866) (w 0x69449744338c12 0x73c219894901aa 0x8e427f8315066e 0x9e41e5887b0232))))))))) (q (q (q (q (q (q (q (q (w 0x388a3dec0070832 0x95c17289d51632 0x24bc0d280d7039e 0x8e427f811901aa) (w 0x35e00383cb10f6 0x1b241d5813d069d 0x35c4728311173e 0x1ef206bc0071292)) (q (w 0xf3412c86f90662 0xb941d282211466 0x346c2f941a58c12 0x204316806100c6) (w 0x2e0430481a50f72 0x26643ab80d51292 0x13fc4b38563125e 0x18600383cb10f6))) (q (q (w 0x3bc42d81ad1eb9 0x21ec58c841908d6 0x1ee20d2c0070796 0x182235c2270442) (w 0xf2c43d8d9d034a 0x1b24393462d800e 0x18483346c98622 0x6b442d81a5017e)) (q (w 0x2c6420c80ef02aa 0x21ec36488e50232 0x10ca030c0070796 0x9e41e5887b0232) (w 0x11ac36488e500c2 0x744974061800e 0x4141a58e5701aa 0x13fc1c685a70e52)))) (q (q (q (w 0x80c4a48239063e 0x1c1e5887b0232 0x18b403080d70552 0x7603080d70406) (w 0x239410e82230f71 0x1c03080d7003a 0x1dac78a842c803b 0x60c1268cc680c3)) (q (w 0x2bac2d18c4b08be 0x5540ad807500e6 0x1844978563035e 0x24244aa81f31756) (w 0xd1c1e5887b1166 0x26e44b38a5d01de 0x8bc4a4805700ca 0x27e41888bef103a))) (q (q (w 0xb4c42d40619632 0xa4c64b81bb1332 0x21ec459806103fa 0x297407783470796) (w 0x18658c831117de 0x2fe472813d10a9 0xc4458c8bef00c2 0xf427c406191ca)) (q (w 0xc4405f810b066e 0xc441a886c111ca 0x6ec6ca40bf91ca 0x4160be881c81af) (w 0x1d408280d710b5 0x22cc0e7836500d2 0xb1c11483cb10f6 0x40c65c40d7857a))))) (q (q (q (q (w 0x5f406b833682fb 0x9cc05f83110452 0xcda030c8e500c2 0x50c666817d0b9a) (w 0x5f205fc91f0622 0x2fc1aa8a731c1a 0x18448f84e30dca 0x2072030c8e50622)) (q (w 0x2fe3678315131a 0x10b42388f150ab1 0x14cc48f8ab107fa 0x35e43d84db09c6) (w 0x171c2e28467030d 0xf406b84f8830f 0x2fc19b83cb005e 0xc2c1a4402f82fa))) (q (q (w 0x158c1058a81072e 0x1cc08c850b1946 0x23e2fe808e807b 0x36743ec85010079) (w 0xbc082403d987a 0x2fc613402f80c2 0x65c017c02f02fa 0x10441f983b0817f)) (q (w 0x13fc4978cef01de 0x33bc64d83cb10f6 0x22cc27f80bf125e 0x2fe01783cb10f6) (w 0x55415c80f10079 0x243c54085a702b2 0x464484803d8416 0x61a06bc92f035e)))) (q (q (q (w 0xc0c35a8349047a 0x3bc0788d6d1946 0x24f40ac815500e6 0x6bc06b8949011e) (w 0x4644598909125e 0xf1206bc3cb10f6 0x10b40518567006e 0x1d442d81c509a6)) (q (w 0xde1e5887b00d2 0x134c03d83130cd1 0x3bc42d8d6d0146 0xdc0ac8dc9035a) (w 0x3544a4808f0826 0xf2c43d81191166 0x10405f891f01ae 0xbe030802f001e))) (q (q (w 0x2c2a01bc58718b5 0xe3c52b408f966e 0xb446b9837b079e 0x22bc4a2820b03f6) (w 0x3ad44da86051272 0x257a051cd2d0de2 0x238405180bf8eb2 0x1fc6af40a39a5a)) (q (w 0x35409286f881ab 0x1d645818bf681af 0x592082cd570712 0x35437c80ff01ae) (w 0x34b405180351a7e 0x303c20e40a3836e 0xc641af40ff885a 0x30ac6968b510df2)))))) (q (q (q (q (q (w 0x5aa092c0a3036e 0x49c37c80890ada 0x6dc6158d2d024a 0x4144af40a38146) (w 0x2512082c0351a5a 0x1d4660412595de 0xc1469788ae830f 0x27dc47081250232)) (q (w 0x26d443b89f31236 0x28e08280a3017e 0x28a05fc6171981 0x36840c340a39a5a) (w 0x914310828905e6 0x75c75f81fb1ae6 0x301465f41058416 0x276c0a58244824b))) (q (q (w 0xe44088811518da 0x61e1058a5719aa 0x154c70782cf19c5 0xaea0d2c75f04fa) (w 0xacc3318211153a 0x1c4ae41fd8726 0x9363328c048453 0x338a139c1af1b5a)) (q (w 0x9f40df8b3d05d2 0x9cc3df42898ebe 0x246c144892b06fa 0x62414583230452) (w 0x24044a681fd093e 0xaea114c945060a 0x8a44af4289990e 0x246a114c0a312c2)))) (q (q (q (w 0x8a44af800718d6 0x246a114c0a312ba 0x51c18f8f11034a 0x3a5c1e041a592be) (w 0x127c0c4891b0646 0x257c0a3831f1e22 0x69611481a51256 0x4a42b681710df1)) (q (w 0x8a66eb81718266 0x24e467b8d7d147d 0x25141f583f309e6 0x1254671429381de) (w 0xcbc1498fb7085a 0x15b403f84110a2e 0x383c0b88dc10452 0x257c43b80071236))) (q (q (w 0x5c60d280a312ba 0x246c0d2c00712bd 0xa4e2a882b68453 0x28c0d2c1a512b9) (w 0xaee09c8988856f 0x173c4e3854b19c6 0x33a437c42bd89d6 0xd415b891b057a)) (q (w 0x65c11442b782e2 0xade051895d056e 0x257215ec40d0855 0x257a114c0a30452) (w 0x16242c18ce31c1e 0xd467486f9031a 0x4e41c4854c858f 0xd4163810313f2))))) (q (q (q (q (w 0x5c615b81710452 0x327c4d68bf50675 0xc6437c42298712 0xb1e372868e856f) (w 0x23844af80071236 0x5c60b880a312ba 0xba603280570859 0x50e0a1813b0df1)) (q (w 0xc4e26887670989 0x2ba17bc2f70c5d 0x102c47d43238aa2 0xd1e05e8372865f) (w 0xd3a1afc7671a71 0xd7a1b2c05700aa 0x2ba1a3c347037e 0xd1e0b883470a96))) (q (q (w 0xd1a1afcb7f0069 0x2b42191c1710646 0xa54059434786f6 0xa561778bb88167) (w 0xba1b9c7d50729 0x1ee200ec91f003a 0x1b9418889f50bd6 0xd419e8061003a)) (q (w 0xe261e5887a80c3 0xd4030875d160d 0xb4227406182e2 0xf0600389148763) (w 0x3b021e2c0071221 0x336c169841988ce 0x21ac4258a711a26 0x1c45189131cea)))) (q (q (q (w 0x55a219c3c1078a 0xb1c219446b8246 0x27fc030832317fe 0x5c41f0875d0742) (w 0x3022219c171176e 0x19d4815449f8eba 0xb1c45189130e32 0x2a6c3ae89ff07c2)) (q (w 0x3a0224fc31f093e 0x150c0d586ad1522 0x2d64336864305ee 0x1bfc38985391612) (w 0x1b8c24f86c50e02 0x18419184330c02 0xbde0b8875d0742 0x19bc11586cd0149))) (q (q (w 0x29630086e30b6a 0x228c48986751141 0xbb41e74433863e 0x5c43ae83a105ee) (w 0x56c0218fac85ef 0x229c0d780f915ae 0x127e47889351246 0x13ae0eb80f90655)) (q (w 0x3e4023818111dd 0x227c45485b7035e 0x2292023c4eb1156 0xdec24f804709d6) (w 0x10ca023cbb90552 0x1a942f98631081e 0x1804337822b1536 0x1d7418f8147008e))))))) (q (q (q (q (q (q (w 0x2d7a023cbb905da 0x336a052c2ed014a 0xf0400389131cea 0x1d747e489e88457) (w 0x90a219cbb9014a 0xc1c17a82e3041a 0x75c4698a4b08ce 0x127e430886f10e2)) (q (w 0x127a275c0071225 0x11c05284331f92 0xdec1d0875d0646 0x5c417b8bb90552) (w 0x1d42fd404780c2 0x15fa052c84b00eb 0x261435286bf0d9a 0x11c306863b1c62))) (q (q (w 0xe843ae8061063e 0xbdc5dc82ed0716 0x410c468404782e2 0x87438f8f031d0e) (w 0x11c30c839902fe 0xc7c17b8bb905da 0x11e0b8875d00c2 0xdca0bfc4670cfd)) (q (w 0x160c71a42ed8f76 0xc9c0798b1685ef 0xe660bc892e86e7 0xd2219c3a30ab9) (w 0xe84786449f99de 0x2ca2117c22f0a03 0xc54354453381de 0x15360dd81a68a73)))) (q (q (q (w 0x14102811d0019 0x360eb8305067a 0xd22aec12f1841 0x38e405041098212) (w 0x1362264c4c9097a 0x10ac218847100f6 0x42c1de8a5a8acf 0xa5c04e43bd98f6)) (q (w 0x14ba066c0cd018e 0x106c4884297802a 0xa5e00b82968837 0x282297cc470ee1) (w 0x14c414b40a1802a 0x1bf43a085f70e36 0x153c2ab82968adb 0x16d665f80a68aff))) (q (q (w 0x369c2a080df07c5 0x3cc0aa40df89ea 0x10d427384c88a83 0x17361f9876b1b2e) (w 0x184427c86c10ddd 0xec27b45f787e6 0x1c6a302c6ff0a9e 0x130c793462da062)) (q (w 0x130e0df84fb0346 0x3c9a30fc61f0839 0x6fc69c84fb08de 0x112c81646698eca) (w 0x1b4c2b885a88897 0xe1c19945a98bce 0x36ac01a438783e6 0x19be2a7844a8cdb))))) (q (q (q (q (w 0x383c3378ced1e4d 0x1d6436b8d2d09c6 0x1b5c7d846759166 0x19d645987590cea) (w 0x112e7db83f30895 0x3c9c62986c10dd9 0x1d64696857f0896 0x256c54b444b9166)) (q (w 0x179c45485631f62 0x2a5a33fc8b3115e 0x19fc35e86c11b2e 0x10a46ef467f9166) (w 0x2184378842989e6 0x111c33f85430dd2 0x19d44518d2d0896 0x22cc3ac8669114a))) (q (q (w 0x3b42d088408d1f 0x2eec03f840d085a 0x355a076c56308a2 0x218434780ed189a) (w 0x22bc33f85430dd2 0x1d6433488a51a5a 0x111c45986751146 0x28ac45a40ed8896)) (q (w 0x127452c40ed81da 0x112e36e858712e2 0x39542c083fb1c05 0x26041b58a0f09ea) (w 0x138c22590310c5a 0x1bf400388a30dba 0x22cc07688b10e8e 0x4bc6eb436b916a)))) (q (q (q (w 0x16865f7803487f7 0x1572261c7670985 0x1da4451455d8812 0x18b607688b10aba) (w 0x19a607687691161 0x19d628b81391031 0x16242048ce9031a 0x36b233fc6691146)) (q (w 0x102433f80350772 0x218433488a30b12 0xee626188a50c5a 0x1bfc2c1818d01bd) (w 0x138c7078a071e4e 0x22cc3b490311146 0x3b445883b901bf 0xb3c13e8f268773))) (q (q (w 0x228c70785530ebe 0x22cc07688b10ed2 0x3b406f88b0859f 0x1da470f88a281bf) (w 0x1fd2261c0ed1162 0x22741388c4b04e6 0x21845888035035e 0x130c5dd88191af2)) (q (w 0x281c06f84830812 0x22bc455889f1b4e 0x228c271836b0772 0x229407688b10ed2) (w 0x4e428b40df859e 0x382c2ad867484e7 0x12a425b88410b3e 0xee445781af0b4a)))))) (q (q (q (q (q (w 0x10242a182cf114a 0x22c43b488a32062 0xb3e45980df01da 0x228c167855d10c1) (w 0x40c407688b10ed2 0x1472076c8b301be 0x130c07642cf8812 0x37e45980df2062)) (q (w 0xd2076c3f30391 0x31d434a41c9862a 0x1c4aa43158cbe 0x3f840ec8e6686d7) (w 0xee61468b9683b3 0xc720f2c1e50069 0xccc01a431d863e 0xcde19b80348667))) (q (q (w 0xd21abc3570069 0xe0401a4335866a 0xce619c80348703 0x43219dc33b0069) (w 0x40c01a410d863e 0x42e08580348207 0xd20f5c1eb0069 0x7b401a43118622)) (q (w 0x7ce0f9803483db 0x7e20fbc1f70069 0xc7c10041f9863e 0xcc619880348403) (w 0xd2261cb030069 0x2dd401a451d974a 0x19a65bb80348c5b 0xd233acb790069)))) (q (q (q (w 0x32cc01a467f97ee 0x1a9667280348d1f 0xd2354ccfb0069 0x26b401a46ad969e) (w 0x1c4e58080348d93 0xd238fca310069 0x391401a47279406 0x1d5e18f8b448e83)) (q (w 0xd23b2cce90069 0x27ec01a47b99ca2 0x1f066c980348f7b 0xd23e3ce910069) (w 0x3cfc01a45c98b92 0x1f5e18f8efc8fa7 0xd23edcc730069 0xc7c78847dd9f72))) (q (q (w 0x7c60f880348fc7 0xd23f8c31f1b45 0x100401a408d811a 0x16e02d80348803) (w 0x410a3fec31f1535 0x173c01a47ff863e 0x181e30380348b9f 0xd2403c31f1f7d)) (q (w 0x27e401a432d865a 0x204618f8d8a9017 0xd2409c9b90069 0xdd401a40e981d2) (w 0xdc61b8803486eb 0x12021acc3590069 0xc7c1654481863e 0x2c605880348597))))) (q (q (q (q (w 0xd2246c31f0919 0x4dc01a40b5816a 0xf2e1e58034826f 0xd22efc31f0bbd) (w 0x7401a43898712 0x5d60ba8034803b 0xd229cc5390069 0x1bac01a417d82fa)) (q (w 0x205e67c80348dd7 0xd20ffc31f03fd 0x8a401a402f805e 0xef61de80348453) (w 0xd220dc41b0069 0xc7c0764035870e 0x16dc32b848681db 0xf547758160863f))) (q (q (w 0xf5c1d287b282c3 0x23543b381bf07aa 0xe1e48d82fb0646 0x246c0e184d7123d) (w 0xe941c3886a874b 0xbcc75e43879146 0x1ce21d2c3050692 0x3e847d28b6d0ada)) (q (w 0x1d6449089df0dfa 0x1ce607d88328adb 0xc9a1d2c3910749 0x295a40cc37b0ce2) (w 0xe960ea81d1074a 0x82c474891713be 0x248240fc5e7122a 0x23a448b874d074a)))) (q (q (q (w 0x3ec42f389150416 0x207e11c8e75103e 0xc140a386710651 0x8947aa481f903e) (w 0x382c48348238c12 0x12f4383482580f6 0x1d2c2d482970af6 0x14f2149c3770526)) (q (w 0x104c1b844bd897a 0xcb42dd85fd0856 0xdc43658dda8a7b 0x10ac21a80590f7a) (w 0x20140724371865a 0x42c01f84f901cb 0x16a6196890703ee 0x258a33ac6750bad))) (q (q (w 0x247463e891d1c1e 0x14c423888fc8e0f 0x16ec36d85ae8e97 0x20162718c2c8b5f) (w 0x1b2c08388070bb1 0xf92403c4f509fa 0x1324215848d005a 0xfcc2e6857709ce)) (q (w 0x271a2e6c76b1b2e 0x369c3ff482989c6 0x145c01d80169057 0x369c3ff810d1312) (w 0xee41484e30d7a 0x52418c0af0df1 0x20ce208898916f6 0x5c2b7803b012d)))))))) (q (q (q (q (q (q (w 0x4c2e780dd1312 0x369c418403b9052 0xee01d819709c6 0x13d41f181331065) (w 0x20a42718e8d0202 0xee27184f70076 0x15442a582bb002d 0x39941d840978076)) (q (w 0x1be215dc4f3085a 0xaec27c83f5032e 0xa5c25e86450aea 0xec2a8854b09c6) (w 0x143a01dc313012e 0x169a04bce19169a 0xd120cbc20b0e52 0xf0c39f42bb8bc2))) (q (q (w 0x160439a43458e6a 0x1fd21d8c6dd0e06 0x3ec0a4877108be 0x24bc3c4891e8787) (w 0x2f401d88d48a1f 0x15d616388d68adf 0x143e287856f1222 0x1a4c34a8ed51fe5)) (q (w 0x1da40178a651cd2 0xbe28780070d0a 0x1b8c79b86cd1045 0x11845a48b1d1292) (w 0x39a434986951daa 0x1a143908687005e 0xc8c287800711ca 0x143c00388e5125e)))) (q (q (q (w 0xe4c15682b10572 0xbe1c782a904c6 0xcda164c2c90175 0x165c231450f8d86) (w 0xaee10582ba88c7 0xaec1c78db91659 0x10ce3a384328adf 0x165e1f8863d1d4d)) (q (w 0x169e03f813302c5 0x1f94450817f0b8d 0x11447483090ef6 0x29940eb8d7f0d6e) (w 0x171c12486fb1146 0x228c0eb8d7f0d6e 0xbec3a88d06808b 0x118e23185a482ff))) (q (q (w 0x13e401c829f03f1 0x1afc3608f870ba6 0x184c0f685da8b9f 0xcd43678dda8bc3) (w 0x1e8c48f43358212 0x1d646d84335866a 0x1d0231ec91f123a 0x1a1648e81b70212)) (q (w 0x247a336c1b70cd9 0x1c240bb46858d0a 0xb040808e75033e 0x2ee41c1816518be) (w 0xf541e8898705a2 0x2d4c46a8e9b071e 0x1d646ab83d90de2 0x228c2f38915123e))))) (q (q (q (q (w 0x1a1448e81b70c7a 0xad415c8a5682ef 0x2a240878160833f 0x245451f820b01de) (w 0xf541e88ba906f6 0x58645183a90ea2 0x58215ac7150ca1 0x6dc39e83a90522)) (q (w 0x1b7c059836c82c3 0xea4148816111aa 0x2ce48d8751036e 0x58651f8b270f2d) (w 0xa461be837f1d79 0xbec3a88781157d 0x276c20c8bc28573 0x302160c5b70b8a))) (q (q (w 0x121c690848f035a 0x1dec3e787ef05c2 0x212c41780d10eee 0x1a404580910102) (w 0x73c0ee81df04b6 0x84c30c82b90582 0x2c744cf82030422 0x21ac46a88e90b6e)) (q (w 0x195417d82390166 0x246c33589150ce6 0x8463d9886a8183 0x844109c45b123d) (w 0x84648988d51236 0x246c05986730182 0x212c2548b328183 0xae630c82fd0d56)))) (q (q (q (w 0xae2160c585163d 0x24441d4873b0ab6 0x8e417d80c1070e 0x2cc435891b0ea2) (w 0xae640c83ce8183 0xb862c8860d0835 0x1d4417083050571 0x1aac1d4886b11aa)) (q (w 0x1d446f442b98ea2 0xae61d482b91222 0x1cec66484cb0581 0x2452160c7510752) (w 0x228c46a8ba90efa 0xb8416082b885c3 0x308c10842b990d6 0x19543358673122a))) (q (q (w 0x235406088a30572 0x247a060c0b31236 0x84e10982119772 0x19c40ad823f0089) (w 0x6ac1098913163a 0x24543e0821107a6 0xe8c3a886550cd6 0x11643588a30dbe)) (q (w 0xe8c0228d55123d 0x2943e040458dbe 0xe8c0228ba905fe 0x11643588a30dbe) (w 0x1143398e99123d 0x304059891b0ea2 0x19cc5de85ea808b 0x1b7c022817f0422)))))) (q (q (q (q (q (w 0x246c3a880c10746 0x16e0df805a808b 0x120c48a8405165d 0x30442bf8e2f0fda) (w 0x28fc48f8041039e 0x1414077882f0652 0xc1448b8ddb1b2e 0x3c22052c68717aa)) (q (w 0x101421687eb0952 0x2a242b283fd009a 0x82c2e884750bd2 0x102c58f40b38cae) (w 0x3b4218843508e2 0x18d405989150bfa 0x245c17980a509ca 0x2965ea83f31146))) (q (q (w 0x7d42ec82a5007d 0x251c59788e2807f 0x81410484a08167 0x255447283051512) (w 0x1562060c1470396 0x30408781630386 0x139432885d9039e 0x2482060c6cb007e)) (q (w 0x1c1e288d5014a 0x2594346892c814b 0x29448e894711c6 0x37c0b880c111d6) (w 0x1b0436384e30e1a 0x103422983e50aee 0x111c216849d0936 0x10d4308860d0bfa)))) (q (q (q (w 0xfcc5ea8635046e 0x2965ea86350b32 0x7dc04682b50671 0xf942bb803f014a) (w 0x1b3c223840d08a6 0x10d4306842d0d96 0xfe1f98bd50c6a 0x1074031810902cd)) (q (w 0x10d42fe84e3007e 0x2f5431a83f3085a 0x18c2778a28811b 0x10d42fe84e3083a) (w 0xfc31a83f3085a 0x28fc47240a597aa 0x395c3b9800a8183 0x252410582bb06fa))) (q (q (w 0x276c59881d5123e 0x136c47280df060a 0x406406084e301de 0x191c07786cf0d82) (w 0x2942bb84810c96 0x10741748063011a 0x17f41fe803f0142 0xfcc11b8435085a)) (q (w 0x18d427184e50d96 0x11c42ac403f97aa 0x2962498010811b 0x139401f84c90119) (w 0x1adc61f40c197aa 0x58e776832711e6 0x110a0b3c2d51e61 0x156c4b3885b0256))))) (q (q (q (q (w 0x166c56981ab0362 0x1514326417f8b4a 0x59c1be817f0363 0x24bc776896902c6) (w 0x247c4af88b31292 0x18342fe804112aa 0x15dc07683e701de 0x51c0e580c11d1a)) (q (w 0x132425484e309b6 0x3065ea84e5007e 0x10c423984930141 0x1b2c1f98613137a) (w 0xfc5ea863509ca 0x1d5c53780a481db 0xafa052c6cb0862 0x2842bf8473100e))) (q (q (w 0x20a0b3c4e50d8e 0xb7434a87470cae 0xf04451891b1096 0x1c344b2417f800e) (w 0x251c42c82dd1722 0x1b040bf88b112ba 0x1b1c36585d909c6 0x7d616e8b9082ff)) (q (w 0x25744a3821190b2 0x7d442542139162 0x1c1e088a31236 0x5fc52c80830426) (w 0x138c36586c10bb2 0x246c186884a82ff 0x21620fac0071146 0x7d4458895d061a)))) (q (q (q (w 0x130424a817f0c62 0x18342fe8167092e 0xfcc06080a50c22 0xfc254863509c6) (w 0x2960768bd509ca 0x84c4b2896b0e7d 0x306254808d026e 0x30419a80070119)) (q (w 0x124c24a84310bfa 0x28425f84970982 0x1c7c08484710bee 0xfc26480ed014a) (w 0x1b2c27284e30c6a 0x2f541f986c10d8e 0x327c32b8920807f 0x58c16e837b0d2a))) (q (q (w 0x228c48d884b0c62 0x303c00383c103ea 0x12a4238826f09b2 0x30625b8e5a814b) (w 0x15fc497895f10b6 0x150c052842d081a 0x277414b40a58082 0xfcc3b585511c72)) (w 0x2f5437c807f1b2e 0x76c03f0a0a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1491011),(3,16979533911),(4,127008023134415),(5,17614035657403322253988199937570127876),(6,3911164655021236592681),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,138552827387956),(17,10773348923201055662093),(21,9335097462319027134617),(23,572023679572500527),(25,66800826099900788803485832),(26,125906028175412),(27,9408956492909435781240),(29,1843415),(30,17115778054883862216673961284951261190),(31,15369658521),(34,140202094755926),(35,139100502827120),(36,1153061699789250623),(45,16175079476),(48,100613435031604),(58,29139809804305),(60,279807698249605407915045617680),(65,17047003262),(70,1135030266232520913),(71,572019281996005446),(75,70126220505419381507285014),(80,981900731069595794),(81,2039920),(82,179610332779242289726930527187544098809586780402524180),(83,69825297080375),(85,7181353014),(86,1107986125325435030),(87,16175079644),(88,81922609283096),(89,614087779435363323488745603113),(90,125906027847732),(93,130857387729111),(94,16980385975),(95,277330607474205999522214215696),(96,62128917282833),(98,10268885125),(101,495452587550908438),(102,62871669612198455084646532),(105,1153054011261837488),(106,10738671751),(107,1080951881768034436),(109,391843405895991315),(111,1376296),(112,74357276821027540949966995),(114,76171182104317344890519693),(116,127008962437172),(117,1153060607593316540),(118,131956765106329),(127,5111736740246292544945656947605638),(129,10000425012),(130,314470623701919972427928248345),(133,10000310324),(134,684629066775560245),(141,4685981960860659458085),(142,391843407506776071),(143,572010484829118496),(144,1744450652739608897723787269685252),(146,21103644608692608973194863281422131204),(158,138550747259012),(161,1080982120351064196),(166,76775681921134051743604901),(169,314467903397433403022699077654),(174,7181492262),(176,117068101568848822630553852689711829762054),(182,3763527634444456624153),(184,1966192),(185,9298167934925269008531),(186,986392784616431668),(187,117658012811350),(188,16913473761),(190,138548465418292),(192,3726683684792017559557),(193,123314603042287727302688800),(194,118211594346631),(195,314468810313032924497208221721),(196,32989040255001),(198,14899929223),(199,1135030266031128724),(201,463922444504342535),(202,1148557009375387855),(203,38387195193887067367219222),(204,2150098843603716459575852614696964),(206,22542136057861),(207,61026586763311),(209,132506252320928),(210,136355548889175),(212,123709756670112),(216,262472608211071987804788867116),(220,16711606368),(222,1013423728363749521),(227,2679109),(228,12013690932),(229,548888),(230,17114800343),(233,38387195225429858958237718),(236,95043005558947129734690417950801303751046268369125382),(237,1013430876330262673),(240,7933032305682778603656),(241,10773348923201055662084),(242,95119098552372),(245,92919806599220),(246,125905424130100),(248,139104395534388),(249,125905692565556),(251,125905155432500),(252,774711505958502453),(253,3800484172986658979881),(254,572013781216280623),(255,8560320666884809719861),(256,1026915284114505781),(258,247725470450524196),(264,614061785501068231807085445161),(265,614090803520984451917600981072),(266,51682885181459),(267,10847144912193109426215),(268,10847144907794660253702),(269,252559717282696764445979361284),(276,9408979020254293426228),(277,626467181525709420575413076021),(278,1135039606376136800),(279,15503646855),(283,125908041408665),(285,127557309071495),(288,1139547059999326328),(291,80273342496881),(293,262474118076930293647676858374),(294,119988322814696793961603095),(295,56630687752199),(297,29139474259987),(298,508967236401438737),(306,887265758219247657),(308,17114800360),(311,16107003984),(312,62128917159968),(313,122060220711059),(314,238713322386694149),(315,62128782958640),(317,104466222547097),(318,1153060607929049303),(319,12483674284),(321,114362497958021),(323,454889953395154949),(324,38387453335714109019439118),(327,508967235126427693),(328,2150098844510410864821968981647364),(329,1148549861475516536),(330,76473450358121460384538760),(331,131956026753228),(333,135254628819094),(334,572017632728301606),(336,4685981958108659130390),(337,8707908163813708087502),(339,15369732311),(345,30239925592079),(347,1080964527896445060),(350,1044949476652384391),(351,1139548160517578940),(355,16980304055),(356,9372026980363983839438),(357,986396080735313973),(358,131957436235919),(359,968387732492722311),(361,436871705521192977),(364,114362968227976),(369,4132561606655657517102),(371,1008885487810912281),(372,114362363994247),(373,16980385999),(374,3910993502292410744876),(375,8892267488468502978696),(377,571987392802971689),(378,3726584609449915523078),(379,8228216244057733791768),(384,7932789082711437377590),(391,1148557008570081487),(392,12282388532),(393,16175079639),(394,572024230469304367),(398,837769598262722613),(399,98532140280550389485060174),(401,15100993648),(406,13154541620),(407,1085494518890488004),(408,103914923008052),(409,103366039732276),(411,97867541938228),(413,103365100077108),(415,38387195238940656766623769),(416,1035911484024823841),(418,9408965512754617893025),(419,103915861745684),(422,572019281593229374),(423,104465886920854),(424,1107986125593870502),(427,1107989974219931700),(428,8449626711987856973876),(431,1148550411030290484),(432,441397847553171511),(433,8560329696077518348423),(434,104465886683271),(436,4649056922774018572332),(437,8121049175),(439,9408884439714182652111),(440,8855482116402176360500),(441,2028404386586195586886435954958342),(442,125906900672564),(443,1148554260529291384),(444,311994441502579288907440308268),(448,12685107252),(450,127008023027895),(452,16911859736),(454,463918594066161671),(460,16913473632),(461,139100771729555),(466,2576128482901396048662391750434841),(469,12819292332),(470,140200551833772),(471,1153061708514320556),(472,1153061708313092311),(473,1153061707843035311),(475,631416523462150734003139920014),(476,4685981958108189401125),(477,16107003952),(478,14765039668),(479,314467601055266492132563820548),(480,1139537163924217958),(481,1182071540700742911100902374766373612128714758),(482,1139533865389334624),(484,90713400713236),(485,16912687156),(492,16980582583),(493,132506520838351),(494,38085074302354262623354902),(495,14429905074),(496,139104396026044),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(502,178125984538628),(507,70126147164335738092437637),(508,125909182554260),(509,14429659284),(512,127558717841460),(513,1468229559387799623),(514,1468220762757849094),(515,1468229558850871302),(522,4021840609816753848364),(523,508967237811183693),(526,1035945575865442438),(527,140204713058509),(532,128107937308825),(535,139646433435735),(537,140204712583341),(540,68916667681155480130322457),(546,15053020595190753755202),(548,112709740839044),(549,9445881522746920943823),(550,391843407708028953),(551,113809252466820),(554,120406322233476),(555,262472306053458114634320543810),(556,224307217989731),(559,53332622811168),(561,29319956421402261364883476),(565,688320655740154108318809391110),(567,140752589529248),(570,69826370822199),(572,76171182117838041390915780),(574,1035950524204638342),(578,9076847541189870796937),(579,12027772588649064611918),(580,62129655373872),(581,8276203600957061104902096953032736),(582,83572884037685),(591,8412152194057900466201),(592,32038969437732522441342982),(595,8560320698774472671368),(598,16711950505),(601,53331481591825),(605,69826370846779),(606,131956496613585),(609,9445872513349582290996),(610,140752589611216),(611,936845489248256140),(615,139652339056761),(619,139104395993248),(624,1751949738842415122),(628,118209782268051),(629,1139536064412590180),(630,9076816019291618295955),(632,860288146155643045),(637,140752589643936),(640,12282282119),(641,175654130839355399),(642,14094114949),(646,9408924972660920287408),(647,135800693096500),(648,1004350551162929174),(651,122060220711062),(652,132506655170765),(654,140200014692404),(656,18777495616066588343973959022728495108),(659,441403896880578610),(663,119988322846223090394906628),(665,671091873506828329),(668,103365100068916),(669,116011228913830),(670,8855477612802548990004),(671,1044962120297414791),(672,238708374114582547),(678,999903580948406414),(682,1121518367435563140),(686,14430101657),(691,594281344819656934246227411079),(694,76473745600615977686384726),(695,77380661294669605875671081),(697,10268885137),(698,1139533865456238646),(699,15369732244),(703,139104328851662),(711,131406069620886),(713,572019281995980887),(714,47830903496723),(715,132506520928461),(718,2231327530823468051520077376634924),(720,103366039478324),(723,968361891083747463),(724,5111781310923705163894869495578676),(727,631419546256508783923033342103),(730,980486898419940576772554711095),(732,213861857525859),(734,15436906723),(736,4501496501875354517541),(737,118210654445701),(740,9408979020803647176756),(741,4685981958111478079526),(742,8560320698225723113525),(743,9113736533433304547381),(744,4685981958111276490793),(751,70126147096801535897706549),(752,1062975419295539252),(755,2040039),(758,140203907670199),(761,1071984270166769830),(762,9408979023553701331164),(764,1085495067304034440),(765,29138735996936),(770,9335052420824927101062),(771,1080994216388567092),(773,136905708413157),(778,140754200477937),(779,29140346839060),(782,77077544414123640489361580),(783,69521425946093487897444506),(788,56631426015279),(789,896314743211597958),(790,115461875507252),(791,9445818460806594298029),(794,116008745582729),(795,14429659272),(796,1639370194458083372),(799,119989097627480888594079762),(800,4685959439013628117054),(802,119861197504711),(807,1080994217999302828),(809,76171182117838041391014084),(818,247727118711201797),(819,8892375587506359509128),(820,124807187562548),(822,12617719860),(823,1153060608935755995),(824,963853888912793621),(826,8560320682279046381620),(827,5192928283521803777459651633201340),(828,9408884439714383716527),(831,77380587620358628872519732),(832,633902378470275652120437309614),(833,1144046262788145326),(836,1044962122311065735),(837,6632662411320140293001569326694466),(839,968378385771446324),(844,1117016417478754424),(845,140204712779959),(846,139103053660256),(850,139100503048244),(852,139100503179316),(854,1148557009375043636),(860,136904097587398),(868,140204712886324),(874,1135032457805750342),(884,572010485164728345),(885,139104395599924),(892,131951194325124),(898,140752589668557),(899,136354408104022),(901,1148555360108077278),(903,8191075029339883053191),(904,463924641380319239),(905,17181057076),(913,9297848146915528572982),(915,1153060609606778932),(921,9408947465916823994534),(924,238718270792998917),(925,1153061708313116862),(926,140203907088436),(930,127008962699430),(932,17114800369),(933,9150589484786903531640),(941,1112515566226948150),(946,14429495348),(949,15369773275),(950,53332622934041),(951,1769950938648330244),(952,1787965337157812228),(954,1751958533056086060),(956,3318039),(957,1842008532686258180),(959,19948751844240868136501252),(960,12685000756),(961,3252489),(962,1765480327390117934),(963,3350793),(965,129757943210148),(966,3318029),(967,17114521753),(968,3186959),(969,9150553446643296927864),(970,9408979009807993725014),(971,25994340200031293565616132),(972,3252503),(973,77380144821931418901315753),(974,1153060608666992819),(975,3350807),(977,16980090932),(979,3219749),(980,3252517),(982,3350821),(983,3186983),(986,3285287),(988,990907380098187316),(989,1769972931565568044),(990,109411407282228),(991,1783483730447679532),(993,1819512527466643500),(994,1842030525603495980),(995,135802303840308),(998,1148557009375445207),(1000,3350833),(1001,125905423892532),(1003,626467786025566774629265080373),(1005,9335097462319832473652),(1006,1044961022799028276),(1008,17248010352),(1009,9335092916379678318617),(1011,3187015),(1014,3318087),(1016,633901773121827541579377868853),(1017,1824007332880343058),(1018,14610298737421724516418),(1019,1801492083522560018),(1020,1837518131762454546),(1021,216060880781411),(1022,1139537709519003701),(1023,684630166488514613),(1024,118203875909655),(1026,17114521807),(1028,3187055),(1029,12617670708),(1032,92370050850869),(1033,140200014569524),(1035,1153061709319864372),(1037,1026900988382969956),(1038,138548264091780),(1039,75263527864814021894283289),(1040,1143994578694602878),(1042,74961075553434672305348728),(1045,8117513231926968885301),(1046,140750106321072),(1047,963850593599782998),(1052,684627416702812184),(1053,1008886589873487968),(1060,140204713033911),(1065,342311506240749574),(1088,140204712960173),(1092,17114833145),(1093,140203907317905),(1094,3579060193706555678737),(1100,127008022667411),(1128,139104396026004),(1147,132506520920200),(1150,1117012568181407864),(1155,1116972980930379896),(1159,3800421130838347161625),(1195,67627347927078),(1209,1416241616446957777358985134688689933623803908),(1215,34088551882774),(1216,1153061709319864540),(1217,6752183940748373975134),(1224,32988906012697),(1227,17249017952),(1228,16912752736),(1229,1564844),(1230,10268885128),(1232,140204712886460),(1234,136350247354464),(1235,17249017982),(1240,140204713124072),(1241,17248010360),(1242,17181909161),(1243,1153021568218480680),(1245,1139543212245663940),(1249,127008023134358),(1250,572017632124526614),(1253,122060220317831),(1261,30240126828564),(1262,936862535100989575),(1266,16712007863),(1267,16711606441),(1271,262470492037476332793191841836),(1275,17181909175),(1278,16712122537),(1279,1153054008510218409),(1280,118210855846020),(1283,14765711508),(1284,1148518522240204950),(1291,135254360342663),(1292,572010484829126688),(1295,1153060607592603709),(1296,69825498669118),(1297,968374535467376775),(1299,7010483406423381401742),(1301,2089209),(1303,572019281996005438),(1311,32989040254996),(1313,8560172009060684734484),(1315,135254830145686),(1318,127558718603428),(1323,34088551882790),(1324,9445881522749001547998),(1328,76171182117838041390874820),(1330,454892702644117542),(1332,32989040255012),(1335,1139538264443338957),(1336,463926291520200745),(1340,51682885427219),(1345,1148553161084747948),(1347,4685909891719534927897),(1348,30240126844950),(1349,29139205824520),(1353,436871705521209361),(1355,77380587633869427754893516),(1361,141304358969456),(1362,75318694191124),(1367,69825297104947),(1369,30830818381368988665061396),(1370,70126220757660545743331415),(1373,104466222547089),(1375,140754602655920),(1377,117658549403664),(1382,53332421533776),(1387,29139205824534),(1392,999887088206897294),(1397,15089828501747556081668),(1400,14430011540),(1404,9445818464106941358256),(1406,60480052420678),(1410,508967236468842544),(1413,572024230469492830),(1418,9150553435095270719608),(1422,60480052568102),(1423,981902380337037398),(1424,16712122597),(1428,454893802491289620),(1429,152464114477142015958780054168560415612934),(1430,495452588557656105),(1431,4685981958109665878057),(1436,140204712976573),(1438,1153060607928934560),(1439,633901773896041289189075361833),(1444,32946918338680239438708780),(1448,87971199107205),(1453,17181409425),(1454,135254830145559),(1456,633902378470248625024578281678),(1460,140200014921894),(1477,9445881522744773197999),(1481,1040435979809603759),(1483,572019282331623472),(1486,56631627399206),(1489,8855121781692070961176),(1491,1071978770998018193),(1492,140203907670193),(1495,1135039057156775977),(1500,16980091054),(1507,1130533264211607716),(1510,15503908959),(1511,140754200363223),(1512,16712007895),(1514,15369183379),(1516,125908847050900),(1518,633901773896658357116427010258),(1521,508929300297359377),(1528,9445881513949015679129),(1532,2150190453584585897409895756611588),(1537,15503966423),(1538,14647012062339038109700),(1541,1085494518219407496),(1542,123314603042287727034376258),(1543,138553499295951),(1546,1117025213370474616),(1557,100616052613255),(1560,9445881516150992003248),(1561,968371786755506323),(1564,25994340335139282386731012),(1566,1823994134646661126),(1568,77380661434360918045065336),(1571,34088551653395),(1573,69825498669088),(1579,1080994217999442092),(1584,70126220505421030774726681),(1589,17114833111),(1594,69827176046639),(1596,279807395833728110513388732462),(1598,1117015317564457080),(1599,1139547059596484728),(1602,572019281996062790),(1603,69822679752751),(1607,1148557009710989502),(1610,17114521783),(1613,15369691284),(1615,140204713017532),(1616,436878303664742417),(1619,81915763957768),(1624,463926290647785513),(1629,32038969464754120205443078),(1630,122408425186410819356295234),(1631,119688342092277903713206338),(1632,33853833920188962826453008),(1636,1153061706366836926),(1638,1135025315879510148),(1639,906210194089666827543604756526),(1640,91816133935174),(1641,454892702778163205),(1642,463901001746030614),(1644,743156063674769425),(1645,59380540940324),(1647,463924644199129120),(1648,224305472905220),(1651,486444291670548557),(1654,135254360342735),(1657,127557309087877),(1659,59380540940356),(1672,96114288681857373186736174),(1673,463893304023654407),(1679,144296838723706290810476723457673614475268),(1683,7674638256168252850309),(1686,2040049),(1692,140752589545632),(1694,87971199107219),(1696,139103322013844),(1703,130298906689604),(1707,16980582646),(1710,508960090381033489),(1712,10268844167),(1721,454896551404675113),(1727,454892702778335252),(1731,16980582615),(1735,14765711556),(1739,15369732306),(1741,55531914371117),(1742,423386197419933721),(1746,9224480049372071608498),(1747,14765670533),(1750,53329870921750),(1755,9445881516150320775343),(1758,1108003719927685270),(1760,15503909014),(1761,15369142419),(1763,1148545463832297679),(1764,391843405828882440),(1770,1148555359906676919),(1772,55529833930793),(1773,15369650324),(1774,74355948493288903081893908),(1777,56629345574953),(1778,69826572509251),(1783,14094540948),(1791,1108007568553951367),(1796,81917643251765),(1797,114362498031749),(1799,16980304077),(1802,140752589652175),(1805,508960090515251217),(1807,14430101639),(1808,1144046262788145329),(1810,131957302001805),(1811,1040435979809603750),(1815,15504023716),(1818,981897982155882520),(1821,423386197889835030),(1824,7600914342913118437519),(1825,135802840621203),(1828,252559716987521837668862312452),(1835,47832447107091),(1838,62127776063527),(1840,572019281391935567),(1841,279807698028289527123580387394),(1842,122060220211335),(1849,262463237744553761983627837444),(1851,792726454156722215),(1852,8892402627796626940069),(1854,262460819745340580137078677510),(1856,1008926177124515936),(1862,14765203589),(1863,120960239321221),(1866,508967237542346769),(1869,463904850171043881),(1871,100616052613267),(1872,87971199082632),(1873,463904850170945558),(1878,1153061709319946447),(1879,14610330271413866733609),(1880,16711983319),(1881,1139543212245418148),(1884,55528894382085),(1887,486445391383273513),(1895,572024229798355023),(1900,15101255863),(1902,6752080350259691896919),(1907,140204712902839),(1910,29140078370836),(1923,10805313560),(1934,141304357847136),(1940,123615875086315979421130761),(1953,572024230469156911),(1954,572019282331172911),(1958,119688342092259209330933804),(1961,1116993323036344440),(1962,628947897750361596845895303334),(1964,1116976830361927800),(1966,391843406298685460),(1967,1117016417612955768),(1969,132506520756388),(1973,495452590436704303),(1974,508963389318815791),(1975,9150233644884560715857),(1983,8560325195776425787526),(1987,1112516666678870180),(1989,97314363261008),(2000,140204712960191),(2002,9445881522749001294014),(2006,262463237818372264576912883718),(2008,140754200477925),(2011,16980336836),(2022,22541666254865),(2025,572019281996046430),(2032,38387564236863727164506116),(2034,932333093527847048),(2037,100616052613256),(2039,2292182186367927534890498210152492),(2042,391835709717291015),(2045,77380587633869427754893521),(2049,4095636590559383044100),(2053,1153060607929049248),(2054,124807321936022),(2056,436896996302168089),(2058,124809201172684),(2063,74961813071865716085694484),(2066,391830761445163027),(2076,74960115971435126545883161),(2078,684626314707345432),(2083,1044961022799741061),(2084,1139547059931512928),(2087,139104864895072),(2097,436896996301938708),(2118,1153045214430617753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca084c4c113b9 0x1c3a02fc42d00be 0x23429885370256 0x4242bf81b500be) (w 0x3bc0a381cb014a 0x17f429f405f80fe 0x15fc298808c814b 0x10441678517085a)) (q (w 0x17c095c07f0266 0x5a4061825e80bf 0x11c4031806509b2 0xac11b8431181e) (w 0x18b402f802b8c26 0x4ac03f80a51bb6 0x14145ea86f901da 0x17e1f9803f1b2e))) (q (q (w 0x3b4095807f0055 0x365c2828bd50df2 0x1362015c3f3007e 0x1be407684931ac2) (w 0x365c238850517aa 0x70438740c3807e 0xa5c3a585371eb2 0xeda095c47109b2)) (q (w 0x19c6ea823304f2 0x84c4b286fd1eb2 0x125460784970932 0x184409584510982) (w 0x29425480c30862 0x1be4076805f00fe 0xfc6cb850517aa 0x258a015c02b07e6)))) (q (q (q (w 0x10b4308840d0afe 0x1fc02f802b086a 0x14141f98bd50df2 0xf92015c03f1b2e) (w 0x17e21a842b00fe 0x19e2d281ab0c3d 0x14dc2a78411045a 0x5405284310a62)) (q (w 0x12a42a185bf00fe 0x17c25f8d9708e2 0xac5ea85050c1a 0x1f5a03fc3f3007e) (w 0xfa421885590126 0x134403f83e508aa 0xac306805f08e2 0xfc3168d970a0a))) (q (q (w 0xa8a015c3f317aa 0xfe2ac90150c76 0x17e42d85fb10f5 0x17a03fd03d0b49) (w 0xfc2a780690056 0x11c426884d5097e 0x18341f984310856 0x1b8c4ed88e480bf)) (q (w 0x376c077862b1b4a 0x73c2ac84e50a6a 0x303c20e8e2f0a32 0x164402f84ff000e) (w 0x383c7db803e814b 0x30e1ed860d07e6 0x3bc0618a4310f5 0x183401583f31936))))) (q (q (q (q (w 0x21aa076c5910a86 0x29407686711486 0x150c306802b07e6 0x24bc2a983c4814b) (w 0x1d9c3cd40ed814a 0x376c01680948257 0x4ac2d885df038a 0x183401583f308fa)) (q (w 0x2563b388f709a2 0x22c01685df1bb5 0xcbc04a412b87e6 0x154409583e5002e) (w 0xfcc07688f70ed6 0x7e2076c05f0c1a 0x30c497412b84a2 0x29605280ed0076))) (q (q (w 0x176c34f8bcf12c5 0xfcc0168039086a 0x258a076cc9b0c1a 0x3b664d80ed0aaa) (w 0x3b4289860b12c5 0x29402f803b0186 0x3b605289628187 0x3dfc73c812b0d4d)) (q (w 0x1f8c60a8039093a 0x3edc468863b0482 0x17c30683f301da 0x29448e802b10f2) (w 0x25460740398186 0xe47178eb3083a 0xe6061805f07e6 0x12b43b085cf0c29)))) (q (q (q (w 0x1a8a04ac60d07e6 0x254607863b0eaa 0x3dfc20e8425093a 0x17c06180390bce) (w 0x156201cc60d07e6 0x1b2c040859711ee 0xb2c6ed88d103fe 0xfcc01c800f091a)) (q (w 0x43201cc60d0056 0x13f436584e7208e 0xac1f9803909ea 0x12fc15e40398c1a) (w 0x134401f405f802a 0x113c1f3842b09ea 0xcb430683e50892 0x8ea01fc3f30072))) (q (q (w 0xfcc01f805f0996 0xfe30680390802 0x229202fc07f10d9 0x19c03fc84d1f9a) (w 0x114401584a900be 0x150c6ed80ef0ed6 0x16ec11d84d50a6e 0x100422a86bf1bfe)) (q (w 0x13d4298832d0c1a 0xfc27283f30072 0x1784350825e80cf 0x8ec02c806500ce) (w 0xfc196840108aa 0x1661f9860d0072 0x17c0ad81ab0341 0x1a402a80530952)))))) (q (q (q (q (q (w 0x1dac01580590862 0x14c42a18ddb01de 0x135427284f50a6e 0x100401f84550476) (w 0xfcc3068039065a 0x16940d583d680a7 0x1a8434f805f00fe 0x29342e981ed0662)) (q (w 0x8ec25484d500a6 0x376c27a80ef0a86 0xfc3b584e508aa 0xfcc01c832d0802) (w 0x28201cc60d0056 0x1f4a01fc4e709ca 0x72436840538102 0x2a1c0e983be80b3))) (q (q (w 0x3ec2b181191b3a 0x19608c819680bf 0x168a033c0451241 0x56c08f845f1656) (w 0x158c10a81af1896 0x238c1fe8b2e80ff 0x251c4588351085a 0x14c1ac82e900f6)) (q (w 0xfcc08689070a7a 0x1dac25e895d0056 0x25601c837712ca 0x411c74785fd0839) (w 0x139c7af8095001e 0x76c36086cf0d96 0xfcc27a84fd0b56 0x1dac25e803b0356)))) (q (q (q (w 0x6b442c8039125a 0x39204ac02b10f2 0x31c17c8ddb1022 0x21469385a90066) (w 0x413c0d583f3001e 0x2a401c876b097a 0x216449680950d32 0x3e0158879035a)) (q (w 0x1ec37c8ae11b85 0x3d7c054800f019a 0x216404a85510d32 0x24b43b584bd035a) (w 0x6ac01588790072 0xce03d8108801f 0x3a04ac6571389 0x3e0158879035e))) (q (q (w 0x2a2a050c11902a1 0xac43c8069001e 0x9c47fa8520814b 0x25740078951120a) (w 0x21e407b80f10072 0x1a4007815b0056 0x19d2054c02b10f2 0x22c0f689070206)) (q (w 0x2a406f861300a6 0x258a029c3f3014a 0x1c1c28b84090482 0x326c15380dd123a) (w 0x3992054c053123a 0xb405486f90e0e 0xe4029891d1936 0x2a61ba834e80a7))))) (q (q (q (q (w 0x15402b80a111c6 0x3bc016810d0df2 0x1a4007802b10f2 0x24b401d891d0072) (w 0x18c45cb402d80a6 0x216416e8cd90bb2 0x109c4a388b1104a 0x1b2c53085fd0c26)) (q (w 0x35041498ddb12ca 0x25741f9802d07f2 0x1dac25e802b10f2 0xb6029892d0072) (w 0xfcc01680a50659 0x14e0a1868e805b 0x16a202ac5631db9 0x1dac25e82e9017a))) (q (q (w 0x28244b28055125a 0xd44a383f30152 0x2d4029891d01d2 0x257401683750622) (w 0xc4405a8f530072 0x28642548362806b 0x2a4c4a388590bfa 0x17f42d74053867e)) (q (w 0x30f403980a0814b 0xe5c3ea87d90ede 0x395c35b830b0c52 0x251c105834b0692) (w 0xfcc0298965014a 0x238c0078879120a 0x1f4c458802b006a 0x18c020810f005a)))) (q (q (q (w 0x14c09f891c80a7 0x1d9408186f880a7 0xf2031c0391936 0x17f4329403d871a) (w 0x1e8c01e89470b76 0x139c405810317b2 0x14c031891d028a 0x241401c83f3021e)) (q (w 0xd4471800f10f2 0xb43e988b10056 0x2f6423d860680a7 0xe4273880b0206) (w 0x1b246e382408143 0x2946308964814b 0x241c20984a714c2 0x17f43ee85d30142))) (q (q (w 0x238c43c83f30b76 0xe4016802b006a 0x28401e89468143 0x3c43c89050232) (w 0x22c4015803511c6 0x272a01ec02d0fa6 0xf448e80630e0e 0x10342d4403d80a6)) (q (w 0x12f421685530d32 0xb41f980390ed6 0x1d4c059896480a7 0x103400a85110e0a) (w 0x365c1de84db07ce 0x14f408c83fd00a6 0x12f4196891d085a 0xf4496876b0076))))))) (q (q (q (q (q (q (w 0x1f4c458803511c6 0x21e401c895d07e6 0x107201ac02d0056 0x16aa01ec447091a) (w 0xf401f849b134a 0xd40158d970aee 0x10d42fe842d0076 0xe4496876b097a)) (q (w 0x258a01ec3f3005a 0xf6496803d0aa6 0x19641ff8afd0a11 0x674458403f8ac2) (w 0xe8455d405390f2 0x2164195837b05f2 0x56c471801f00e2 0x21e402980fb089a))) (q (q (w 0x14e015800f006a 0x90420487ff03c1 0x14c48e8c9b054e 0xb401583f30036) (w 0x22c200dc963006a 0x12a426089470422 0x10c421685fd0c26 0x904402840912ca)) (q (w 0xe44ae83f3054e 0x2712016c963005a 0x158c04a40538ac6 0x25942b1818280e3) (w 0x46457588e31dce 0x40e204ac951120a 0x25403889651dce 0x257401e801b001e)))) (q (q (q (w 0xd43f189470072 0x2474015887912c6 0x1dec0c14095805a 0x25444828193042a) (w 0x257401e801b001e 0xd43f189470072 0x2474015887912c6 0x3e04a855b005a)) (q (w 0x1cb200dcaeb0305 0x1a2c202402d833e 0x13e0278e7c807b 0x195c18a8e5d12ad) (w 0x31d41558956812b 0xe4c1078a568143 0x295c025897e814b 0x1abc6a7871c8097))) (q (q (w 0x2f1c38c40b38de6 0x1e8c4cd864903e6 0x135c33782968187 0x2cf42a9802b211a) (w 0xa5a063c75f0386 0x3c1c8058d39167a 0x1c43c80a30d0e 0x1d7c2c880c710d6)) (q (w 0x164482440c78076 0x1d7c39386bd0dda 0x385458f40cd8aa6 0x1bfc01d80cd000e) (w 0x1e8c07583ef0e4e 0x1fc2066c75f0aa6 0x6fc2d940dd8ed6 0x154c3af866f097a))))) (q (q (q (q (w 0x1d7c17580dd015e 0x3342a980c7028e 0x31e0258e48815f 0x18cc066c77b19c1) (w 0x862e385c50042 0x37638c8c570e35 0x10b2016c3930059 0x39624a83f50b86)) (q (w 0x21dc41e8ba31d29 0x5dc40f886a81d7 0xb7474a40ed8dce 0x15b432b87131096) (w 0x37c07687a30872 0x179c48a8d2d1236 0x5dc43589110eb2 0x2352076c0af0dce))) (q (q (w 0x1d644da80ed07b2 0x48c001807681db 0x15fc2c6856e81ef 0x3e407a8161009a) (w 0xc1451f820b0692 0x1d1c474879511aa 0xf041bd80450d0e 0x3bc2bb404d9672)) (q (w 0x179432a88488213 0x3eb435b88d5041a 0x23a448b8327147e 0xf045dc82a906f6) (w 0x424115411f9672 0x13408f89810c62 0x1363a382391672 0x1d1c0158bf10c9d)))) (q (q (q (w 0x1344d08c9f08f6 0xf42084c0450d0e 0x21ac1d48d5d1586 0x1d1c4d085430212) (w 0x13402280af1222 0x13613080de808b 0x1e8c364847b193d 0x47e0f680de8213)) (q (w 0x241a095c1c9066d 0xf2a094c1290266 0x352099c66d0f46 0x1f406f40d5836e) (w 0x4bc242863680fb 0x4de2718bd10dae 0xe3c168837b04f5 0x37c74d81fb1ae6))) (q (q (w 0x35c4ce41438266 0x24c3608505036e 0xac49e814313fa 0x35e2f389490ec6) (w 0x15cc42d8baf1d29 0x3fa0a2c95f0cae 0xfd404484e5011a 0x4c43918e8d0a0a)) (q (w 0x279c06f8145024e 0x25243b180d711ca 0x28ac4b381790bce 0x24f206bc399026e) (w 0x252401589b50286 0x35c4fb88e50bce 0x3fe5ee871681af 0x141472180d50df1)))))) (q (q (q (q (q (w 0x35c6ab86c11a5a 0xac07f86f10852 0x355c35e86c11a5a 0x236206bc0d70eb2) (w 0x97406f40ff8056 0xdbc362870a824f 0x332474041378b0e 0x1c0c5d48af90a1a)) (q (w 0x19ac36d83a90e6e 0x12ea0a1c6010ea2 0x160c740414586ba 0x181432241518b12) (w 0x58620884e31c1e 0x24c20b1c02f1e85 0x1c46a41678076 0x16042c3829682ff))) (q (q (w 0xc0429984f8832f 0xf8c1f38007105e 0x2bc20d0c0df1036 0x6d60a383e3021a) (w 0x27fc06f89bb093d 0x1be43ae83e307d2 0x20743d180af1076 0x30c24f80de8383)) (q (w 0x6d40e0875d03e2 0x2bc41d83e30df2 0x30e40e8007105e 0x91c06180a311f9) (w 0x30e2248455089e 0xe3c0af8e7714ad 0xc9c1bd89ff07ae 0x68417d89db039e)))) (q (q (q (w 0x241c40e86f90eba 0x3bc099830501ae 0x18ec1e485d882bf 0xc0457880ef02be) (w 0x35c4838007105e 0x1be40618e350266 0x115422783e307d2 0x37a061c81d0892)) (q (w 0x134425e415f8c32 0x6d618d839a8343 0x1d2a0e0c747102d 0x15e40a841c3892a) (w 0x716311837882a3 0x282070c0e301c1 0x75400540a1855e 0x38e0e587968017))) (q (q (w 0x37a0e9c2f101bd 0x79406f41d583ce 0x78617280de83b7 0x37a0f2c2f901bd) (w 0x186c06f41e785f6 0x7c630780de83db 0x37a0f9c5ff01bd 0x180c06f41f58c26)) (q (w 0x7fe30480de83f7 0x37a048c09101bd 0x21c06f40938126 0x20604080de810f) (w 0x37a0f5c1eb01bd 0x87c06f420d843a 0x84611080de841f 0x37a109c22701bd))))) (q (q (q (q (w 0x7a406f421d844a 0x7be0f780de83d3 0x37a045c08b01bd 0x96406f421f8446) (w 0x88e12b80de8443 0x37a112c25f01bd 0x8e411840df84b6 0x8ae11c8234844f)) (q (w 0x15020fcc23903f1 0xdd41ab422d8222 0x8ce0d0842a8463 0x174c2eb829f03f1) (w 0x8de0f38224846b 0x2bc211cc0930861 0x199a11dc3e3194e 0x8ea048c15f0122))) (q (q (w 0x640d9843100d2 0x3a0411c88390122 0x1be41f1815f0466 0x113c22a844907ca) (w 0x2460cf8f6a8033 0x1be433583e50bdd 0xd3a0d9c82107d2 0x8e61d08233843a)) (q (w 0x1b6c37c81fb0365 0x2c7449e41b39042 0x55c00f83288477 0x7541d5423f81f6) (w 0x21c20eac1271c4e 0x2da2123c5e701ae 0x4c40614251843a 0x30a098cea102d2)))) (q (q (q (w 0x21ea098c13106ca 0x940f14169800e 0x33614380cc84af 0x1d1c4d0844b0d39) (w 0x966271837b125e 0x96e20982130be5 0x96451f8c9511ad 0x11e212cc86d01f2)) (q (w 0x184459083710d7e 0x7b4377425d87e6 0x986511863684bf 0x7520a6c14d03f1) (w 0x784100827f062e 0x874112812703a6 0x18342fc41d583fe 0x35fc0f641f987e2))) (q (q (w 0xc42e14201886a 0xd4c162822a8063 0x4ee18c813b09d2 0x892115c6d904bd) (w 0x9e61a7835509e2 0xc5c1a7820d04fd 0x24ba13dca09075a 0x24b4149c4ff078a)) (q (w 0x9c4ed42a381ae 0x1eec3c240278052 0xa9636f87328053 0x64a093c279024d) (w 0x31ac1e241938ac6 0x9140368cc084f3 0x128407a819914ca 0x35fc102837f06fa)))))))) (q (q (q (q (q (q (q (w 0xc1475c8d7303ae 0x9fc0ed804c80db 0x37720ccc20f00ae 0x8166d680f9021e) (w 0x4400b80150185 0x560cc82208023 0x5e27d857d0021 0x16c42d6854b0341)) (q (w 0x15ec2b880108333 0x16c2107c46f0332 0x17520d1c1a3002e 0x30a155c64903d2) (w 0x244203ec07d010e 0x149429340878546 0xad6635887a8547 0xcf4002824d02a9))) (q (q (w 0xae65c58680849b 0x2e2a15dc20301bd 0x1a6c3408677068e 0xe8c36f87470dfa) (w 0x554794815a857b 0xb160d782708583 0x36dc57c85850021 0x30c43c083a70ce6)) (q (w 0x21c43642cb8ea2 0x1b34219861c810f 0x87412883b30a76 0x212a167c7470746) (w 0x4dc00842dd83ca 0x4de33587510762 0x6ce040808b0365 0x19ac0fd8af9026d)))) (q (q (q (w 0x276a09bc1e70ea2 0x17f453741fb847a 0x122425c42e18b76 0x4c65a8813085cb) (w 0x38e021814b01c5 0xafa0a5c3b511c9 0x3bc23b8a3f06f6 0xafe2ab8def09ea)) (q (w 0x383c0cb81610a29 0x10b20cbc4e30dba 0x23450086f90102 0x138c3b284f5065a) (w 0x4214bc29707de 0x1d1c5b042e98a9e 0xbc60878dac85d7 0x1b4428f80e70639))) (q (q (w 0x29642de839d093a 0x1bf41878747191e 0xad2073c4e30dba 0x43c3c782591b5a) (w 0xec12cc6dd148e 0x1c0c2de8058856b 0x1d9414b80631402 0x65c6ff8515056a)) (q (w 0x138c36e803b100a 0xa5e36a894880b3 0x22c0fa81ef0099 0x166601805883df) (w 0xff41d88655052d 0xe431785150c8a 0x79c3a88a8302be 0x1643e684e30dba))))) (q (q (q (q (w 0xad66028a88852f 0x16602c8137052d 0xbaa09bc4ed031d 0x127c1c440e781ce) (w 0x37fc28a806302c2 0x16427186dd09fe 0x16f409b405984b2 0x18c3de87b90392)) (q (w 0x1d946ff85151402 0x4de27186dd1806 0x96409b805904f1 0x41c06140598076) (w 0x1662c58058826f 0x13da0c7ce0f10f5 0x10ac04584710ffe 0x138c2078dc10862))) (q (q (w 0x67c398425987de 0x8345dc42798726 0x17d420f8036852f 0x5843c940378dba) (w 0xbae7078da718fa 0x38600885bd01c1 0x4346de8e0f054e 0x4217cc4e30ffe)) (q (w 0x99427a42fb8b06 0x179c009813a85fb 0xfbc07040138dae 0x1ffc0868dbd054e) (w 0x138c6c78a071b4e 0x2b2070c6d70bce 0x40341a782ab041a 0x43641584f6815b)))) (q (q (q (w 0xaae75f8a1f1ae5 0xbe216bc2d70d29 0x281c27a8da7070a 0x407a17cc6e509c6) (w 0xbaa17fc305001e 0x397414442eb89c6 0x30a144c3930566 0xbac4b141b5836a)) (q (w 0x39e2c380e68567 0xdfc1be8f6d0b39 0x195c18280f9064e 0x2594007893b0b6e) (w 0x254427f833d01ce 0x39e241895d128e 0x2c540e1808b0505 0x1b943228dbd0a2a))) (q (q (w 0x15fc2ab80e711c6 0xacc43c84e30a9e 0x15fc271800881cf 0x264b182b301ce) (w 0x58460a8cf30f25 0x57c1758c7d0a9e 0xf3a073c9631c1e 0x220e1c34f052e)) (q (w 0x90401b400981ce 0x39458a4037832a 0x15fc3228dbd0a2a 0x238c37282f90a9e) (w 0x3e44b18e0f05fe 0x396271800910f2 0x238c6018105128d 0x3c49d8c7f18fa)))))) (q (q (q (q (q (w 0x21e434380091c1e 0x258c072803712ca 0x39614d80108013 0x39e5ad81bb0529) (w 0x1f2082c30307bd 0x4bc4ce83fb0202 0x95442c407d8012 0x3dbc32b80090ae6)) (q (w 0x4a44e189470ae6 0x138c0cb850512ca 0x24b403e800912ba 0x482094c03b12c6) (w 0x48618280f501fa 0x24ec155855d0481 0x238c09480090072 0x1f44a381290eba))) (q (q (w 0x4ec483419592c6 0x1b9409a8261018a 0x1f603e8009032a 0x7e47b180890299) (w 0x18d460540c58c1a 0x4bc14d89c3182a 0x4a403e88990dc2 0x3b6446d40098012)) (q (w 0x1b5c12f407d924a 0x33b42bf80e08253 0x22070c4e30dae 0x38c12241298252) (w 0x33542ad8b5c81c7 0x1b5c2f389490ba2 0x240b880e112ce 0xf644a441358252)))) (q (q (q (w 0x236209dc5e711b6 0x1ae20a6c93d07b2 0x23604684230a62 0xfd404681050401) (w 0x4c0618da70062 0x38447281850dde 0x53427185910dae 0x99457840139d62)) (q (w 0x3ac40a6801301de 0x68426240138276 0x265c1cc88d704fa 0x4d4009899713ee) (w 0x240e681290012 0x24696800901ae 0x113476e88e28013 0x2448e8563035e))) (q (q (w 0x25944b180af125a 0x409431f87f48027 0xc60d780f90a8e 0x258c3fe8013128d) (w 0x2574004891d10f2 0x2e4c0f782b68027 0x1a247aa839f03c2 0x1b8c10e81ff0b76)) (q (w 0x38608c8070811b 0x258a082c50702ad 0x2448e89470ffa 0x4d60d981d48253) (w 0x4ee39082510632 0x258c05790111259 0x83a0abc009123a 0x24b40c2c753134a))))) (q (q (q (q (w 0x55e0ab8878832b 0x216203bccd300ed 0x11fc34884b7098e 0x195416682c30c62) (w 0x3c54b8ffb125a 0x2bc42486811302 0x25744b189b30dfa 0x3e36f83a30e42)) (q (w 0x258c007869b0481 0x4a42ee815711c6 0x6fc107400f8026 0x7cc2f840138ea6) (w 0x1872094c5bb043a 0x40e443c415783d2 0x70a0cbc009123a 0x68a0d0c1e70eba))) (q (q (w 0x3c0d1c76709a2 0x65e0cb892d134a 0x68e49689a50345 0x3d4c106808b046d) (w 0x57c1d081a11772 0x79c1d083cf12c6 0x6843ae89628343 0x39a0cbc197001e)) (q (w 0x2162073c4d5154a 0x3c4b180e71942 0x1d7443c81af01f2 0x68c0cb800f12c6) (w 0x87455a400f801e 0x5ac0838f5881cf 0x9fa083c1b7133a 0x34f4483419783a6)))) (q (q (q (w 0x41c06a80891eb2 0x7845dc4107836e 0x3a0d0c3d107aa 0x40409b400f820e) (w 0x4c2083c16b0203 0xe840b28e41144e 0x32ec194412d825a 0x3d744734131864a)) (q (w 0xe2c4cd413781f2 0x21920b2c1a116b6 0x3b448f416b81ae 0x686007800901db) (w 0x4dc0d1c0d710f9 0x9d400d41378ac6 0x1d644db80f902aa 0x239400788dd000a))) (q (q (w 0x91c00741b3a022 0x172c1a18a2e8387 0x7b437889a700e2 0x21ca0e6c1c3001e) (w 0x17440d141e981ae 0x4dc00781c3039a 0x6cc007816b001e 0x5c40d0800f026e)) (q (w 0x6ce06b887a826f 0x70e0f687590de1 0x6cc0e185d102d5 0x91c0b881a30ac6) (w 0x3c0d08137035e 0x404444488e4826f 0x35c43741cd801e 0x1bf44d881ed167e))))))) (q (q (q (q (q (q (w 0x91c3a681b31f62 0xac49e40d78da6 0x35c00741ef90f6 0x4dc00781cd02d6) (w 0x151401840d78342 0x25542b1803f0b3e 0xf644b389091292 0x3c2f381710456)) (q (w 0x2bac3b8848a8063 0x45e13881170226 0x35fc09bc6b31615 0x75c09b832482d7) (w 0xdfc5fc8b1c826f 0x3d407e813706fa 0x195c2b181cb02d6 0x7a40d18b21029a))) (q (q (w 0x1b6419e824702e2 0xc600780310456 0xc60188a2b001d 0xc40d783d90365) (w 0xc60d0800f01ae 0xe644cb8cd502c9 0x213408c85e7124a 0x35e22681ab035a)) (q (w 0x244406b81b911ad 0x3c0048031010e 0xc60bb886a8013 0x3c2c880af0731) (w 0xcc00840098012 0x130400840339f6e 0x22c04080c2810f 0x4de2b1815281af)))) (q (q (q (w 0x220a6c039127d 0x21ba004c00f1a5a 0x17c559400f8072 0x1efc12582b480bf) (w 0x115a0a9c33d000a 0x14ac13b8f450c66 0x54c0b18279190e 0x2419e800506fa)) (q (w 0x67c14441538516 0xa3408d4165860a 0xc9c01280f31a3e 0xcf4002830514d2) (w 0x5ae142828e8237 0x16e435d8acd09c1 0x1caa0bbc1e30f4a 0x4a20d0c65d0aca))) (q (q (w 0x1f443f741298dc6 0x50411c41a385be 0x6ae1e089488283 0x2402c80070089) (w 0x6e6370875a8367 0xcaa0e6c0af123d 0x17920f4c6170772 0x7a20f9c5e3009e)) (q (w 0x65a0f4c65702d6 0x2bc43d419783c2 0x1adc0b181f283c3 0x24520f9c6570d66) (w 0x239a0fcc94b00b2 0x247a100c8d500b2 0x239211bc96700b2 0x13fc0d5805f01ce))))) (q (q (q (q (w 0x164498405f8012 0x1644ac40e79222 0x5fc4724239922e 0x82c0ae818682ff) (w 0x9063fb86ba82bb 0x91651f828b13b5 0x28fa123c55705d1 0x2362128ca6904ae)) (q (w 0x95646d88d50176 0xbb418282a30ed9 0xb7c34b8c0d1442 0x1f0c20a8cbd1c36) (w 0x1eec3e487c508b2 0x1fcc1b04257858a 0x8643d887b70ff6 0x157c6238a570096))) (q (q (w 0x62605383910312 0x167c0a7814900a1 0x32f410b84030546 0x1f9c2dc8c0d013e) (w 0x12dc25887910f5e 0x5dc3d287ab0f5a 0xdcc01280f303c6 0x6841838325064e)) (q (w 0x95c0c4837d0dee 0x10541728696804b 0x1c94582807880a3 0x14421d87f90d76) (w 0x416f824b14ae 0x9340f181ad0006 0x200c18280f913b6 0x1eec3e487c508b2)))) (q (q (q (w 0x24f2028c7bf0f52 0x344203cc923017a 0xb7c25789ef0dea 0x1f2420a86910d26) (w 0x1cc204fc7bb0faa 0x24920a4c3950ad6 0x1e40948949017a 0x10ec0a4407984aa)) (q (w 0x1e432a809f086e 0x1eec40a87d500a2 0x902028c0250f8a 0x8643d887b50ff6) (w 0xe446238a570096 0x12e37b8307014e 0x1e432a81451321 0x9402883070096))) (q (q (w 0x1a4c2588b48804b 0x321c0b286f50aca 0x12e32f802d04f2 0x7d40dc83a10159) (w 0x1460d589491266 0x954028812903a9 0x12dc07b40518012 0x1fd473187830f32)) (q (w 0x1a1c02886830906 0x56c0218069021e 0x6bc6d682c51896 0xaa4025872101f2) (w 0x115a025c0250cbe 0x594349827708c2 0x8fa028c65f190e 0x78c00180010246)))))) (q (q (q (q (q (w 0x203c40a87a70f3e 0x120c07c83290ad6 0x1cc402880790d06 0x58c01786b30dea) (w 0x94154865f0096 0x9600487210d0e 0x36b475c8291147d 0x295a025c30501f2)) (q (w 0xdf41934079818e 0x32f40c1409f860e 0xb1404f87c50f86 0x2a22056c0f9035e) (w 0x28fc0a981150a06 0xc1407c8eb913b6 0x1adc010846a817b 0xc0008cd303be))) (q (q (w 0x62c06c87708003 0x17ec0d6806b15ae 0x11a422e869705be 0x15ac32080f908ca) (w 0x1f1440a89ef18f2 0x27c3df87bb0f92 0x10c0ad400381f2 0xca2010c0f915ae)) (q (w 0xc842e340c78b82 0x1a5c0c880c70d6e 0x26e25c82df0136 0x2e418480c70d2d) (w 0x1ac0c58771016e 0xfb404d85fb035a 0x1cbc29485230a5a 0x4001843b0dea)))) (q (q (q (w 0x1f1440187e50f7e 0x1f243e187790f1a 0xbb407c809f0f76 0x2442000c0f9013e) (w 0x19740004003839a 0x26e0568025017a 0x1dc42a480d90315 0x6b403580b715ae)) (q (w 0x9dc75c82df0bf6 0x10dc39687310d66 0x20343e482ed087e 0x27c3e287bb0f7e) (w 0x2f404d80f90002 0x32fa000c025015a 0xe4c0528cd30a5e 0xb5a035c30504f2))) (q (q (w 0x1e1c03b409b896e 0xd347a184450d66 0x1e1c3cf80f680ef 0x1dc1568695181a) (w 0x36b4625815b0042 0x105c035809b035e 0x2de07c80778cbe 0x156c0018c0300f9)) (q (w 0x18cc673869080fb 0x1cc4028807c8173 0x2dc0b1802f0dea 0x2401280010cbe) (w 0x71424881828003 0x960d7809f0f8a 0x1a4c3e484b705bd 0x14620a87bb0d22))))) (q (q (q (q (w 0x24fa03ec2c5013e 0xb3c10e89210e8a 0x96012807c816f 0x1f2c16f8639199d) (w 0x12ac2588809104e 0x1e943d687a9096e 0xd9c1288a6902ee 0x3cc03c802906d2)) (q (w 0x804182802501f6 0x2411b81f9016e 0x24842748134804b 0x802014c2cf043a) (w 0x942df80290096 0x96004823703f2 0xc02c80af1261 0x19943bf4079846e))) (q (q (w 0x4440d7807d82b6 0x28fc04d83dd022a 0x2f61008305033e 0x9411b81f9016e) (w 0x2f205bc00900f2 0x7e405b85bf0052 0x2403c8025046e 0x244a000c00101f2)) (q (w 0x247a012c93f00b2 0x12cc03e40298076 0x12c010822d00d6 0xe4499834101f2) (w 0x5c44a4804711b6 0x8b44b9406b8012 0x12c04f80210cca 0x2de4ed8305035e)))) (q (q (q (w 0x5bc2a380990315 0x93403e87a1197e 0x29437a8c47035e 0x9ac01682790726) (w 0x2352016c0f9016e 0xbc46e0407d808e 0x24016807d0133 0x247a016c00100d6)) (q (w 0x4035802d0132 0x1ae1898924805b 0x2666018e0f02a1 0xc4c497406b80d6) (w 0x5c4016800300d6 0x91c086402d8002 0x79c06984e31b82 0x7e403387e1046e))) (q (q (w 0x40048171005a 0x8e45e6872a8003 0x189c3118941122e 0x23a2000c0090002) (w 0xb600288f50282 0x16242c182590021 0xb4000406b9806 0x22c09e82328003)) (q (w 0x1a1c04681d50742 0x1c840b6817f0646 0x6ac0ff805f0526 0x2016c00909fe) (w 0x55c717405f82da 0x4ec29d85bb0cf2 0x17c0bf814b043a 0x6ac016896703fe))))))))) (q (q (q (q (q (q (q (q (w 0x24000800709fe 0x236c16389488003 0x1aa02fc0f9048a 0x402f808b83fe) (w 0x4338824480bf 0x2402f81ab0ffa 0xc6406b81d4814b 0x1f41a88687011a)) (q (w 0x2354371821d0012 0x2363fe82810e42 0x235404682cf1241 0x6ac00087fd014a) (w 0x247a046c00900be 0x19e413f40a582da 0x8740ff813b054a 0xb44b380a502fe))) (q (q (w 0x17c0d5808d123e 0x600480010502 0x2bc0ad81af1249 0x3e44ed83a5047a) (w 0x2427f894103f2 0x262016c33d000a 0xb402fcdc105e2 0xb1c46d402d8002)) (q (w 0x35fc5a4402d805a 0x1a5461c84ab0612 0x9d416a865f1e8a 0x2b413880211896) (w 0x2360558dad035e 0x69a043c4cd010d 0x2ec16484a50b12 0xb602f802c8133)))) (q (q (q (w 0x86a02fc04711b1 0x90c129807300de 0x74413182db0492 0x43c6d6892e80df) (w 0xb44a48dc10076 0x244c0e78e2e805b 0x1ff43388b2913b6 0x2401681ab0002)) (q (w 0x19c4474808c80e7 0x23a403e806f0006 0xb400481ab0ffa 0x2482039c00100e6) (w 0x243fe8045808a 0xb40d5800100e6 0x400c02940738012 0x47408c8a870e72))) (q (q (w 0x2962b18215060a 0x36b40d7819d0035 0x247c4aa89090037 0x2abc15680be816f) (w 0x80c6bf8a65060e 0x180401c8ab5127a 0x255416980b712be 0x5fc07c891f0ac6)) (q (w 0x247c0d58001014a 0x2960398009005a 0x46454481fb1b91 0x173205bc91f01f2) (w 0x58c17640bd8bfa 0x24f46bf86b3155e 0x242d5855b017a 0x2f64cc809f12aa))))) (q (q (q (q (w 0x102c0de8e0b0279 0x6a405e85510022 0xe8403a885b09a6 0x5fc191806f1332) (w 0x2dc484891f0526 0x240d58073014a 0x1be07c8001005a 0x1cc0169011123d)) (q (w 0x6bc13a811680eb 0x242400080a59b5a 0xb4039891f12aa 0x42f6895e8003) (w 0xb40d5807502fe 0x1cc03789670012 0x1d4c4cc820e8003 0x247c000829300eb))) (q (q (w 0x1bc4b38009005a 0x5ac056400180e6 0x7f432b84750236 0x196c04d402d860a) (w 0x444332877f0f7e 0x27c122815b049a 0x3e46d681af0042 0x68a010c33d000a)) (q (w 0x9bc1dd8487096e 0x99c13686230c4a 0x1be34380210882 0x45408886651ce5) (w 0x36b40d7809f048a 0x7f419e800501f2 0x2440254073860a 0x14039814d0b6e)))) (q (q (q (w 0x71c243404b867a 0x336c67b81df07da 0x10f43118625126a 0xe402586210882) (w 0x2402c806f02e2 0x1dc7f78f448097 0x7a405680950142 0x3e40d782711896)) (q (w 0x402580ab00df 0x27bc231859e80ef 0x36412981dd0362 0x16dc66f81811872) (w 0x27c05582c711b2 0x3e40d7815b0086 0xaec58e40919b5a 0x2440e7866303ce))) (q (q (w 0x10c0c08c3904a6 0x6bc625815b00d2 0x16dc0af80f91b5a 0x240b8803900be) (w 0x10e000804b00ee 0x1de0028de5008d 0x10e00480010086 0xbe40878dbd048d)) (q (w 0x80437284e31b5a 0x402580430123 0x245c03940438012 0x12c01080668097) (w 0x1bc03e4021922e 0x8448b88e90012 0xaf2025c0430002 0x248403386870ce2)))))) (q (q (q (q (q (w 0x177401088d50096 0x2400380430002 0x163c5d3885c8043 0x91c16986450b12) (w 0x326c15380ef0a9e 0x57449080251c1e 0x33546588de3021e 0x232012c009000e)) (q (w 0x3794021c0f91dda 0x401081b3004a 0x3302025c009000e 0xb4c6bf80a1060e) (w 0xbd442980cd1b36 0x344c1298cdb08ce 0x37640eb8a710b6e 0x12c0b8803900be))) (q (q (w 0x840d980250156 0x24400480070002 0x6cc0128009000e 0x1f2025c0010042) (w 0x12c47489210086 0x400381b3004a 0x245a010c0210012 0xb9c56b402586d6)) (q (w 0xfd42168fb7010e 0x43c09c80d70032 0x5440b0818d0a2e 0xa00cc03b1c1e) (w 0x2400c804b800e 0x249c0c385748033 0xbc14e405f8076 0x12a017c663040e)))) (q (q (q (w 0x1dc004801900be 0x12c27f80790012 0x198420240198012 0x19e02c816680bf) (w 0x6600080210031 0x242401c806f02e1 0x49a010c4ff12aa 0x1a40af83fd19a2)) (q (w 0x43c0ad895f0a36 0x3e46d681af00de 0x1b9427f89551212 0x24f42db807311ca) (w 0x138c00089550042 0x10c0b840218032 0x10e27f89090072 0x3b3c171868b063d))) (q (q (w 0x2846bf86b3060e 0x336c23380cd10a6 0x75c5388d1304a6 0x840ae8043127a) (w 0x44aa890909fe 0x7a402740218032 0x3f4c1e186f70c52 0xb45858a2f011e)) (q (w 0x172c038803f0b26 0x64c4aa890902e2 0x1fa016c563042a 0x2424016868701f2) (w 0x8448f819312aa 0x1fa016c0010032 0xb42b180f90036 0x2424010891f0326))))) (q (q (q (q (w 0x6e000801912aa 0x6b400f80db0efd 0x3d746e4824f02f6 0x8607c89db147e) (w 0x12d40d682c10889 0xb440f2869510b6 0x7cc193837b079a 0x164c76e81e90ad2)) (q (w 0x239419183a10cae 0x24bc4aa89090042 0x266400480f9013e 0x86497803b123e) (w 0x5e0cc846f002d 0xca42f1823d0209 0x1cc435986af12ae 0x3bb404f82ed0e5a))) (q (q (w 0x2554191865701f2 0x24240ae88e5005e 0x24bc01d891f0042 0x6400d80010012) (w 0x7c08b87e08037 0xc0c0e98329079e 0x8141a9827b06f6 0x43c0ad88e50dbe)) (q (w 0x36b40d790630296 0x259c4aa890901f2 0x6400d8009046e 0x8603a892e803f) (w 0x6400d8967003e 0x24f41578a64803f 0x18fc01c823b0f7e 0x44c13a895f17f2)))) (q (q (q (w 0x36b40d780a5013e 0x3e44aa89091dda 0x6c11b8001003e 0x259c01080190012) (w 0xbea000c0190036 0x7d43c540198b12 0x5e0df80168037 0x1dc409081dd1e99)) (q (w 0x3d43888a6903fa 0x21c42db8a3f01fa 0x21cc0e5800f00d6 0x24435805910fa) (w 0x21dc182800102be 0x443d804710ca 0x17c5ce400f8012 0x35c06f8203163a))) (q (q (w 0x73c3f4877101a2 0x7f409887bb0f7e 0x21c42db87111d72 0x21f443981cb00d6) (w 0x57c004886b00b2 0xc14000886f03ce 0x21dc1f0837f06fa 0x3c023886506f6)) (q (w 0x3e004800110f6 0x162470f82730185 0x153c12383f50c8a 0x7e2718a0709f2) (w 0x63c16388651c12 0x86000886b10f6 0x120c76782470165 0x16dc05c831f07da))))))) (q (q (q (q (q (q (w 0x11b2016c6571d72 0x12c42a380270c62 0x1440f180230036 0x1f7c3f4802d10de) (w 0x7f43ba87bb0f4a 0x73c04588710cae 0x2194077830513b6 0x21cc0c782c7003e)) (q (w 0x24435805910fa 0x784436887b001e 0xdec1be837f0002 0x2400081690042) (w 0x6e4008b2c801f 0x86000803b10d9 0x4010816910d5 0x1b443240218012))) (q (q (w 0x3c43981cb058e 0x21ac437887b0002 0x443b80390002 0x8e000800902d2) (w 0x21ac00082c710f5 0x383c00f40278002 0x4435887b003f 0x21940078b2901de)) (q (w 0x262016c001004e 0x295c0dd813f071e 0x19ec10180eb044e 0x2ec3a282c90caa) (w 0x1a1c010802d10de 0x24011886b00b2 0x40138865001e 0x174440085e88043)))) (q (q (q (w 0x21c41058cd50cae 0x21f401388650042 0x8c000886b00b2 0x40b4800f0012) (w 0x35408340018012 0x3e00081b70126 0x86097855d01c9 0x446bf82bf03dd)) (q (w 0x169c35e858301de 0x3c0a38a17031a 0xc14000855d036e 0x32c449e402389c6) (w 0x40400f800f1292 0x8e000802b0046 0x145c11a84210c6d 0x4435f858307ee))) (q (q (w 0x3c062860d0042 0x6dc097800900b2 0x42010c0010aba 0x42ae8fb71c1e) (w 0x236c53883eb11ca 0x3c010802311b2 0x3fc2bf82fc8043 0x42ae800f09c6)) (q (w 0x8401188db11ca 0x86000812f1b82 0x157401085730259 0x86000812f036e) (w 0x29c53c800b0261 0x51c0e5811d0ac6 0x2401080250002 0x2e00782f3060a))))) (q (q (q (q (w 0x3d410480e31511 0x75c5948eb90262 0x51c0e5802b09d6 0x84004800f0002) (w 0xbcc005891f060a 0x240108025001e 0x3600681ee8017 0x940078147123e)) (q (w 0x84004817f0002 0x8c00380448047 0x840bf800f0016 0x51c006400b8012) (w 0xc0258001004a 0x2c004800f0042 0x26004802102fe 0x3fac61580890185))) (q (q (w 0x400481b71d3e 0x30a004c1330003 0x13402b817d0256 0x7c40f384010442) (w 0x285a005c001023e 0xfcc03181f51f0e 0x247c000811f09c6 0xa8400d85d0801b)) (q (w 0xb22007c95f0cae 0x252401d82a7181e 0x16411b8039001e 0x3332006c00d123e) (w 0x1b941888231016a 0x448f800d11ca 0x3427f801c801b 0x1e8c334400d8002)))) (q (q (q (w 0x3408f81f5149a 0x387c123400f8002 0x400682a700c6 0xa8409285d08037) (w 0x3aba010c33d000a 0x5641248c050b6a 0x3f940ba80108047 0x212c0dd802300d2)) (q (w 0x7dc4cd8be3013a 0x17f417087db039e 0x840d585bb1c5e 0x1e8c0d78271033a) (w 0xe448d88e9004a 0x1c00d886b001e 0x860008009001a 0x260c02e855b0a99))) (q (q (w 0x212c0aa810f0152 0x40c5f180c3035e 0xdd40e781f701de 0x3a40d586a90d4a) (w 0x21ac00780391236 0x2400680070036 0x840bf40238002 0x3aba010c01b0046)) (q (w 0x1a4c13f8c0506b6 0x6ac32a867d0196 0x3e942ad86db0e76 0x91c0d7819d0b3e) (w 0x3e8444086310a86 0x940e087470d92 0x3c01c891b11d2 0x84490800910d6)))))) (q (q (q (q (q (w 0x400d800d000e 0xdd43a382b8801f 0x5fc07483110dbe 0xe40108921001e) (w 0x400d800d000e 0x34003801b0006 0x347588962801b 0x40068034801f)) (q (w 0x3e0078d87001b 0x4006800b04b9 0x5f460785668017 0x243c27c84f507fa) (w 0x279423c88e50d96 0x5e41f9861106e2 0x3c076800910f6 0x2c00685e71292))) (q (q (w 0x130a005c0390002 0x2c00687a30eb2 0x402d400b8002 0x7240818336801b) (w 0x1246ce400f8002 0x6e1058ea30196 0x52010c00910f1 0x1bc43e383c70702)) (q (w 0x21aa00ac0010dde 0x9fa011c0010266 0x2140614027836a 0x4199402b80f6) (w 0xbe000833a805b 0x42a01ac0010205 0x40e440398002 0xfe00083108077)))) (q (q (q (w 0x1e02021c0010f45 0x428e40458002 0x126000867e808f 0x1ab2027c0010d51) (w 0x41af40518002 0x16e00086c880af 0x1cf202ec001093d 0x42d0405f8002)) (q (w 0x1ae000872680c7 0x1722036c0010ec9 0x4405406f8002 0x1ce000881280e3) (w 0xe2203ac0010161 0x400e40778002 0x1860008060803b 0x1baa03cc0010a71))) (q (q (w 0x40e0407b8002 0x1fe000822880fb 0x422042c0010a1d 0x40f540898002) (w 0x23600081da8117 0x258a000c0010595 0xb543e1408f8732 0x39c496409185b6)) (q (w 0x1b40c680c28127 0x25470f82f6812b 0x7c707803500ea 0xd400c809480eb) (w 0x30a00cc01f1c1e 0x30a00fc07100c6 0x193a031c0350072 0x10c035871d0eba))))) (q (q (q (q (w 0x234111406b8016 0x1d741e7409983a6 0xba04dc04303ce 0x1d403b402f8116) (w 0x12a416c40758012 0x16242c185a30022 0x35c50080950ab6 0x5cc619406d80da)) (q (w 0x6bc036803b006a 0xf201ac4e30032 0xee2db8c8519be 0xbe0618039005d) (w 0xba01ac03500e9 0x64497402f80e2 0x1d201ac0350033 0x6401a800b00ba))) (q (q (w 0x19547c582248033 0x2040ff825b0426 0x190c3ce802c806b 0x1d7404d899b011a) (w 0x844013402d8086 0x894046808b0426 0x6448f4027809a 0x9c25b82dc8073)) (q (w 0x245406b81ff006a 0x1040d782c50076 0xb4038802f1236 0x245c47480390086) (w 0x8c489891100ba 0xba00cc00b0032 0x9e106821f1772 0x258a01ac16910f1)))) (q (q (q (w 0x13fc0168039803a 0x1944a4402d8032 0x1c09b89468077 0x2401a81190076) (w 0xec30080968077 0x2401a85630232 0xf60bf88e28077 0x10c3ae807b1059)) (q (w 0xec01e806112c6 0x6427f8171005a 0x13ac49e402d8146 0x1aa01dc00b1276) (w 0x1ba422387010a86 0x89404c8e21032e 0x1c840ff808104b6 0x1a1c07089470426))) (q (q (w 0x1060038043005e 0x10401e80270a01 0xd401c8043005e 0x24016801909fe) (w 0x3840e18076804f 0x1d64024825e8083 0x1044a4804d8086 0x10600585e70d0e)) (q (w 0x2c026822b11c9 0x1a1c00c80270082 0x6840ec4027805a 0x137426f8053150e) (w 0xac41c886b10d6a 0x367471d850b0412 0xcf400284ff0076 0x2401a85630232)))))))) (q (q (q (q (q (w 0x1fb40488286806b 0x398410484071fc2 0x3674543850b014e 0x46419f856300a6) (w 0xb201dc1af0b2a 0xd600c8027006a 0x7c1178055128d 0xfc01c8043000e)) (q (w 0x6427f8035007a 0x1246ab4035805a 0x13602187590083 0x14e005868700ee) (w 0xcfc49989410075 0xd402985e7004e 0x9e0058019005a 0x158c4a48edd11c9))) (q (q (w 0xd4013804d0bce 0x2c01686870032 0xa4c051892c804f 0x102016c0270032) (w 0x1a1c4cb80358086 0xa4c497892d005a 0x6600580270032 0x13fc2c8804b0071)) (q (w 0xb6057808e804f 0xa2013c591004e 0x72014c019015e 0x642c884ff0096) (w 0x164401640298052 0x259200cc0290032 0x64018895d006e 0x442c2806e8053)))) (q (q (q (w 0x1d0c02883af048e 0x3c42904011883e 0x76003801c805b 0x6bc007806d099d) (w 0x64004887d0106 0x259a007c01912ca 0x3c00c8931015e 0x57c0008abe801f)) (q (w 0x5c400781e70ea2 0x304019884a8003 0x16c017854309e6 0xe4021807f0112) (w 0x2c00780590d0e 0x3c02c801d0002 0x31040248eac803b 0x3c4d989630086))) (q (q (w 0x1a1c00e80190016 0xa4c07340018002 0xa00ec0190002 0x4c00e4003804e) (w 0x40ca4013801e 0x18a000c013001e 0x20c12f8085002a 0x6400081ed04d2)) (q (w 0x64004887c8003 0x13fc02c80288013 0x4e008891a801f 0x3c00980110349) (w 0x1bb2007c00900ee 0x2400786d31546 0x463a78016801f 0x64000842f00b9))))) (q (q (q (q (w 0x28c4b240138016 0x4e00c800f0026 0x24c400c800d12c1 0x112006c0190026) (w 0x4e44581bb05de 0x6bc26a815900d2 0x174446811910b6 0x174003800b0002)) (q (w 0x2c000800f001a 0x3402c86e7007a 0x249478e801a802b 0x235c48881190286) (w 0x3c0068059002a 0x17200ac1710002 0x4a00bc0010016 0x56442c806909aa))) (q (q (w 0x1d240d78119111a 0x5c000800f001a 0x343a488e3001e 0x24aa007c01502e2) (w 0x54007892d0e92 0x66c02f400f801a 0x3c0b8804700ae 0x440b8400f801a)) (q (w 0x24a006c00f001a 0x2c00c800f80ba 0x1c03b40118002 0x8400480590046) (w 0xb147fa802c800f 0xa4c0d79063033a 0xf4002800d004a 0x4003801109fe)))) (q (q (q (w 0x12940248344800b 0xac06480cf0946 0x1e44468859010e 0x374712829f0532) (w 0x10c03e86fd1882 0x24b44d989630cde 0x13fc01e800512ca 0x1c00686870022)) (q (w 0x1600c80010016 0x2c00c800f000d 0x1cc00f40018002 0xe402780430106) (w 0x1401f800109fe 0x164400140018032 0x64000859100ce 0x25942c881848007))) (q (w 0x600c80030002 0x1a1c4d3803512cd 0x640058001001a 0xc51580008007) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h14 h28 h44 h52 h58 h59 h62 h64 h78 h79 h81 h92 h96 h100 h106 h108 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),Z1785,(R u100 Z2679 100)⟩,⟨⟨(R u100 Z177 100),Z3983,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1076,Z1957,Z2855⟩,⟨⟨(R u106 Z489 106),Z4095,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1231,Z2181,(R u121 Z3138 121)⟩,⟨(R u14 Z684 14),(R u96 Z1527 96),Z2420,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u100 Z1848 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4021,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2901⟩,⟨⟨(R Z534 u15 15),Z4132,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1293,Z2276,Z3211⟩,⟨(R u79 Z772 79),(R u96 (R u79 Z1585 79) 96),(R (R Z2459 u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z1001,(R u37 Z1880 37),Z2793⟩,⟨⟨(R Z378 u136 136),Z4042,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1158 85),(R u100 Z2044 100),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z557 79),Z4148,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1353,Z2325,Z3291⟩,⟨(R u96 Z820 96),(R u96 Z1641 96),Z2548,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R u37 Z1908 37),Z2823⟩,⟨⟨(R u65 Z440 65),Z4061,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1204 u32 32),(R Z2086 u42 42),(R u121 Z3039 121)⟩,⟨⟨(R Z612 u92 92),Z4164,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u21 Z1456 21),Z2387,Z3307⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),Z2613,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3704,(R u1 Z11 1),(R u1 Z11 1)⟩,Z944,(R u100 Z1796 100),(R u100 Z2683 100)⟩,⟨⟨(R u100 Z182 100),Z3997,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1080 21),(R u37 Z1961 37),Z2862⟩,⟨⟨(R u106 Z501 106),(R Z4099 u62 62),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3155⟩,⟨(R (R u14 Z692 14) u142 142),(R u96 Z1539 96),(R u79 Z2426 79),Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,(R u100 Z1860 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z335 79),Z4027,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1129,Z2011,Z2909⟩,⟨⟨Z542,Z4136,Z542,Z542⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3231⟩,⟨(R u79 Z776 79),(R u96 (R u79 Z1589 79) 96),(R Z2482 u108 108),Z3491⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3905,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2797⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,(R u85 Z1168 85),(R u100 Z2048 100),(R u121 Z2941 121)⟩,⟨⟨Z566,(R Z4152 u62 62),Z566,Z566⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2350 u42 42) u62 62),Z3295⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 Z1648 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3546⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,(R u21 Z1049 21),(R u37 Z1912 37),Z2832⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,(R u121 Z2102 121),(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1470 u157 157),Z2399,Z3311⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u100 Z1800 100),(R u100 Z2687 100)⟩,⟨⟨(R u100 Z186 100),Z4005,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1086 21),(R u37 Z1972 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,(R u121 Z1265 121),(R (R Z2196 u59 59) u171 171),Z3199⟩,⟨(R (R u14 Z696 14) u142 142),Z1566,Z2435,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z983 u81 81),(R (R u100 Z1868 100) u108 108),Z2753⟩,⟨⟨(R u79 Z346 79),Z4031,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1140 21),Z2025,(R u57 Z2924 57)⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,Z1331,(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z792 14),(R u79 Z1596 79),(R Z2486 u108 108),Z3500⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3911,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1027,(R u101 Z1895 101),Z2803⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1182,(R u100 Z2054 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4156,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R Z1389 u92 92),(R u106 Z2366 106),(R u96 Z3299 96)⟩,⟨Z894,(R u96 (R Z1655 u92 92) 96),Z2586,Z3551⟩⟩,⟨⟨⟨Z152,Z3933,Z152,Z152⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),Z2840⟩,⟨⟨(R u14 Z460 14),Z4087,(R u14 Z460 14),(R u14 Z460 14)⟩,(R u96 Z1219 96),(R u106 Z2152 106),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨(R u79 Z656 79),(R u85 Z1482 85),Z2411,Z3321⟩,⟨Z926,(R u100 Z1750 100),Z2642,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3767,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z959,Z1810,(R u100 Z2692 100)⟩,⟨⟨(R u14 Z262 14),Z4015,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2888⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,(R u121 Z1277 121),(R Z2219 u108 108),(R Z3206 u122 122)⟩,⟨(R u79 Z755 79),(R u96 Z1580 96),Z2450,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3867,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u37 Z1874 37),(R Z2778 u62 62)⟩,⟨⟨Z366,Z4036,Z366,Z366⟩,(R u21 Z1144 21),(R Z2033 u36 36),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z551 79),Z4144,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1339 u122 122),(R u101 Z2316 101),Z3260⟩,⟨(R u79 Z810 79),(R u96 Z1634 96),Z2511,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1194,Z2061,(R u121 Z3029 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4160,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1393,(R Z2379 u78 78),(R u96 Z3303 96)⟩,⟨Z899,Z1659,(R Z2592 u122 122),Z3611⟩⟩,⟨⟨⟨Z172,Z3937,Z172,Z172⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z2850⟩,⟨⟨(R u14 Z471 14),Z4091,(R u14 Z471 14),(R u14 Z471 14)⟩,(R u96 Z1225 96),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3124 57)⟩,⟨(R u14 Z672 14),Z1496,(R u79 Z2415 79),Z3326⟩,⟨(R Z930 u81 81),(R u106 Z1755 106),Z2646,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R Z1786 u36 36),Z2680⟩,⟨⟨Z178,Z3985,Z178,Z178⟩,(R u21 Z1077 21),Z1958,Z2856⟩,⟨⟨(R u106 Z495 106),Z4096,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1235,Z2183,(R u121 Z3143 121)⟩,⟨(R u14 Z687 14),(R u96 Z1530 96),(R u79 Z2421 79),Z3353⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,(R u100 Z1850 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z331 79),Z4024,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z2906⟩,⟨⟨(R Z538 u15 15),Z4133,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1305,(R u37 Z2278 37),Z3225⟩,⟨(R u79 Z773 79),(R u96 Z1586 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1885 37),Z2794⟩,⟨⟨Z399,Z4043,Z399,Z399⟩,(R u85 Z1159 85),Z2045,(R u121 Z2938 121)⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,Z1358,Z2329,Z3292⟩,⟨(R u96 Z822 96),(R u96 Z1642 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u37 Z1909 37),Z2824⟩,⟨⟨(R u65 Z441 65),Z4062,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1206 u32 32),(R u121 (R u106 Z2093 106) 121),(R u121 Z3040 121)⟩,⟨⟨(R Z613 u108 108),(R Z4165 u62 62),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u21 Z1458 21),Z2388,(R u96 Z3308 96)⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,(R u100 Z1797 100),Z2684⟩,⟨⟨(R u100 Z183 100),Z3999,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z2863⟩,⟨⟨(R u106 Z505 106),(R Z4100 u62 62),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3186⟩,⟨(R (R u14 Z693 14) u142 142),(R u96 Z1541 96),(R u79 Z2427 79),Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z336,Z4028,Z336,Z336⟩,(R u21 Z1130 21),Z2019,Z2910⟩,⟨⟨(R u79 Z543 79),Z4137,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u79 Z1591 79),(R Z2483 u108 108),Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R u101 Z1891 101),Z2798⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,(R u85 Z1170 85),(R u100 Z2049 100),(R u121 Z2942 121)⟩,⟨⟨Z567,Z4153,Z567,Z567⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3296⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 Z1652 96),Z2579,Z3547⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2837⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1216 96),(R u121 Z2106 121),(R (R Z3100 u92 92) u122 122)⟩,⟨(R (R Z617 u92 92) u108 108),(R u85 Z1475 85),(R Z2404 u15 15),Z3317⟩,⟨Z923,Z1712,Z2627,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u100 Z1801 100),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z187 100),Z4006,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z516,Z4125,Z516,Z516⟩,(R u121 Z1268 121),Z2213,Z3200⟩,⟨(R (R u14 Z697 14) u142 142),Z1571,Z2437,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z984 u81 81),(R (R u100 Z1869 100) u108 108),Z2765⟩,⟨⟨(R Z349 u69 69),(R Z4032 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),Z2026,(R u57 Z2925 57)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2307 101),Z3252⟩,⟨Z795,Z1597,(R Z2487 u108 108),Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3912,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1028,(R u101 Z1896 101),Z2804⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1188,(R u100 Z2055 100),(R u121 Z3026 121)⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4157,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,(R Z1390 u92 92),(R u106 Z2367 106),(R u96 Z3300 96)⟩,⟨Z896,(R u96 Z1656 96),(R Z2588 u122 122),Z3557⟩⟩,⟨⟨⟨Z155,Z3934,Z155,Z155⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2841⟩,⟨⟨Z462,Z4088,Z462,Z462⟩,Z1221,(R u106 Z2161 106),Z3105⟩,⟨(R u79 Z657 79),(R u85 Z1487 85),(R u79 Z2412 79),Z3322⟩,⟨Z927,(R u106 (R u100 Z1752 100) 106),Z2643,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,Z962,Z1811,(R u100 Z2693 100)⟩,⟨⟨(R Z270 u5 5),Z4017,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2889⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,(R u121 Z1280 121),(R Z2220 u108 108),(R Z3207 u122 122)⟩,⟨(R u79 Z757 79),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u37 Z1875 37),Z2790⟩,⟨⟨Z369,Z4037,Z369,Z369⟩,(R Z1154 u151 151),(R Z2034 u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2317 101),Z3261⟩,⟨(R u96 (R u79 Z811 79) 96),(R u96 Z1635 96),(R u121 Z2516 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3916 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z1905,Z2813⟩,⟨⟨(R Z429 u137 137),Z4058,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1195,Z2064,(R u121 Z3036 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4161,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1447,Z2382,Z3304⟩,⟨Z900,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3612⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z3938 u62 62),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1068 85),(R u101 Z1939 101),Z2851⟩,⟨⟨Z473,Z4092,Z473,Z473⟩,(R u96 Z1226 96),(R (R u106 Z2168 106) u122 122),(R Z3129 u62 62)⟩,⟨(R u14 Z674 14),Z1500,Z2416,Z3327⟩,⟨(R Z931 u81 81),(R u106 Z1758 106),Z2674,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R u1 Z7 1),(R u1 Z7 1)⟩,Z941,(R Z1787 u36 36),(R u100 Z2681 100)⟩,⟨⟨(R u100 Z180 100),Z3989,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1078 21),(R u37 Z1959 37),Z2858⟩,⟨⟨Z499,Z4097,Z499,Z499⟩,(R u57 Z1239 57),Z2185,(R u121 Z3144 121)⟩,⟨(R u14 Z689 14),Z1533,(R u79 Z2424 79),Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u100 Z1851 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z333,Z4025,Z333,Z333⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z2907⟩,⟨⟨(R u79 Z539 79),Z4134,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3226⟩,⟨(R u79 Z774 79),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R u85 Z1166 85),Z2046,(R u121 Z2939 121)⟩,⟨⟨Z562,Z4150,Z562,Z562⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u14 Z2333 14),Z3293⟩,⟨(R u96 Z823 96),(R u96 Z1646 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u37 Z1910 37),Z2827⟩,⟨⟨(R u65 Z443 65),(R Z4063 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1213 96),(R u121 (R u106 Z2096 106) 121),(R u121 Z3041 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4166,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u21 Z1461 21),Z2390,(R u96 Z3309 96)⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u100 Z1798 100),(R u100 Z2685 100)⟩,⟨⟨Z184,Z4001,Z184,Z184⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z2869⟩,⟨⟨(R Z506 u78 78),Z4101,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3187⟩,⟨(R (R u14 Z694 14) u142 142),Z1544,(R u79 Z2428 79),Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,Z981,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z343 79),Z4029,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1131 21),Z2020,Z2911⟩,⟨⟨(R u79 Z544 79),Z4138,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1319,(R u37 Z2291 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z788 14),Z1592,(R Z2484 u108 108),Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1018,(R u101 Z1892 101),Z2799⟩,⟨⟨Z404,(R Z4048 u62 62),Z404,Z404⟩,(R u85 Z1171 85),(R u100 Z2050 100),(R u121 Z2943 121)⟩,⟨⟨Z570,Z4154,Z570,Z570⟩,Z1384,Z2358,(R u96 Z3297 96)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 (R Z1653 u92 92) 96),Z2580,Z3548⟩⟩,⟨⟨⟨Z147,Z3931,Z147,Z147⟩,(R u21 Z1052 21),(R Z1931 u166 166),Z2838⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R u96 Z1217 96),(R u121 Z2109 121),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z618,(R u85 Z1478 85),(R Z2408 u15 15),Z3318⟩,⟨Z924,(R (R Z1734 u36 36) u42 42),Z2630,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,Z957,Z1808,(R u100 Z2690 100)⟩,⟨⟨Z188,Z4009,Z188,Z188⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z520,Z4126,Z520,Z520⟩,(R u121 Z1271 121),(R Z2217 u108 108),Z3204⟩,⟨(R u79 Z751 79),(R (R Z1574 u15 15) u32 32),Z2439,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R (R u100 Z1870 100) u108 108),Z2766⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,(R u21 Z1142 21),Z2027,(R u57 Z2926 57)⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2310 101),Z3258⟩,⟨(R u79 Z808 79),(R u79 Z1598 79),Z2488,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1031,(R u101 Z1898 101),Z2806⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1189,(R u100 Z2056 100),(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4158 u62 62),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R Z1391 u92 92),Z2369,Z3301⟩,⟨Z897,(R u96 (R Z1657 u92 92) 96),(R Z2589 u122 122),Z3608⟩⟩,⟨⟨⟨Z158,Z3935,Z158,Z158⟩,(R u85 Z1062 85),(R u101 Z1936 101),Z2842⟩,⟨⟨(R u14 Z465 14),Z4089,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u96 Z1222 96),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨(R u79 Z660 79),(R u85 Z1490 85),Z2413,Z3323⟩,⟨Z928,(R u106 (R u100 Z1753 100) 106),Z2644,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,Z1817,Z2695⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4018,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2898⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R Z1282 u81 81),(R Z2221 u108 108),(R Z3209 u122 122)⟩,⟨(R u79 Z769 79),(R u96 Z1583 96),(R (R Z2457 u44 44) u176 176),Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,(R u37 Z1876 37),Z2791⟩,⟨⟨Z373,Z4040,Z373,Z373⟩,(R u85 Z1156 85),(R u100 Z2042 100),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z555 79),(R Z4146 u62 62),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1341,(R u101 Z2320 101),Z3262⟩,⟨(R u79 Z812 79),(R u96 Z1636 96),(R Z2537 u81 81),Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R u37 Z1906 37),Z2814⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨⟨Z592,Z4162,Z592,Z592⟩,(R u21 Z1449 21),Z2383,(R u96 Z3305 96)⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2594,Z3613⟩⟩,⟨⟨⟨Z175,Z3939,Z175,Z175⟩,(R u85 Z1073 85),(R u101 Z1940 101),Z2852⟩,⟨⟨(R u14 Z476 14),Z4093,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1227,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3132 121)⟩,⟨(R u14 Z678 14),(R u14 Z1506 14),(R u79 Z2417 79),Z3328⟩,⟨(R Z932 u81 81),Z1765,(R u100 Z2676 100),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R Z1788 u36 36),Z2682⟩,⟨⟨Z181,Z3990,Z181,Z181⟩,(R u21 Z1079 21),(R u37 Z1960 37),Z2859⟩,⟨⟨(R u106 Z500 106),Z4098,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u57 Z1242 57),Z2188,(R u121 Z3150 121)⟩,⟨(R u14 Z690 14),(R u96 Z1537 96),Z2425,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u100 Z1854 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z334 79),Z4026,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1128,Z2009,Z2908⟩,⟨⟨Z541,Z4135,Z541,Z541⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3227⟩,⟨(R u79 Z775 79),(R u96 Z1588 96),Z2465,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3904,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2796⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,(R u85 Z1167 85),Z2047,(R u121 Z2940 121)⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2344 14),(R u96 Z3294 96)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1647 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,(R u21 Z1048 21),(R u37 Z1911 37),Z2829⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R u121 (R u106 Z2100 106) 121),Z3052⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4167 u62 62),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u21 Z1462 21),Z2394,(R u96 Z3310 96)⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,Z953,(R u100 Z1799 100),Z2686⟩,⟨⟨(R u100 Z185 100),Z4003,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1085 21),(R u37 Z1971 37),Z2875⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1256,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨(R (R u14 Z695 14) u142 142),Z1553,Z2429,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z344 79),Z4030,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1133 21),Z2021,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z545 79),(R Z4139 u62 62),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1322,(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z790 14),(R u79 Z1595 79),Z2485,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1022,(R u101 Z1894 101),Z2802⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,Z1180,Z2051,(R u121 Z2944 121)⟩,⟨⟨Z576,Z4155,Z576,Z576⟩,(R Z1388 u92 92),(R u106 Z2361 106),Z3298⟩,⟨Z883,(R u96 (R Z1654 u92 92) 96),Z2583,Z3550⟩⟩,⟨⟨⟨Z149,Z3932,Z149,Z149⟩,(R u21 Z1057 21),(R u101 Z1932 101),Z2839⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,Z1218,(R u106 Z2150 106),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1481 85),Z2409,Z3319⟩,⟨Z925,(R u106 (R u100 Z1749 100) 106),Z2641,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,Z958,Z1809,Z2691⟩,⟨⟨Z247,(R Z4013 u62 62),Z247,Z247⟩,(R u85 Z1105 85),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z521,Z4127,Z521,Z521⟩,(R u121 Z1274 121),(R Z2218 u108 108),(R Z3205 u122 122)⟩,⟨(R u79 Z753 79),(R (R Z1577 u15 15) u32 32),Z2444,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),(R u37 Z1873 37),(R Z2777 u62 62)⟩,⟨⟨Z365,Z4034,Z365,Z365⟩,(R u21 Z1143 21),Z2031,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z550 79),Z4143,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2311 101),Z3259⟩,⟨(R u96 (R u79 Z809 79) 96),(R u79 Z1599 79),(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R u101 Z1901 101),Z2811⟩,⟨⟨(R u1 Z415 1),Z4056,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1192,Z2057,(R u121 Z3028 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4159 u62 62),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1392 u92 92),(R u106 Z2372 106),Z3302⟩,⟨Z898,(R u96 (R Z1658 u92 92) 96),(R Z2591 u122 122),Z3610⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3936,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1064 85),(R u101 Z1937 101),Z2849⟩,⟨⟨(R u14 Z470 14),Z4090,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u96 Z1223 96),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u85 Z1493 85),Z2414,Z3325⟩,⟨Z929,(R u100 Z1754 100),Z2645,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u100 Z1847 100),Z2700⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4020,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2899⟩,⟨⟨(R Z533 u15 15),(R Z4131 u62 62),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1288,Z2222,(R Z3210 u122 122)⟩,⟨(R u79 Z771 79),(R u96 Z1584 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨Z87,Z3898,Z87,Z87⟩,Z995,(R u37 Z1879 37),Z2792⟩,⟨⟨(R Z375 u136 136),Z4041,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1157 85),(R u100 Z2043 100),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z556 79),Z4147,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1352,(R u101 Z2322 101),Z3263⟩,⟨(R u96 (R u79 Z813 79) 96),(R u96 Z1640 96),Z2541,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3920,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R u37 Z1907 37),Z2815⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1203 u32 32),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨⟨Z602,(R Z4163 u62 62),Z602,Z602⟩,(R u21 Z1452 21),Z2385,(R u96 Z3306 96)⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),Z2610,Z3632⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3981,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),Z2853⟩,⟨⟨Z488,Z4094,Z488,Z488⟩,(R u96 Z1228 96),Z2170,(R u121 Z3137 121)⟩,⟨(R u14 Z683 14),(R u14 Z1517 14),(R u79 Z2418 79),Z3351⟩,⟨(R Z933 u81 81),Z1782,Z2677,Z3690⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
