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
private def s2742138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214689846) (lf 57349) (lf 57349)) (lf 22542538801160) (lf 6241787981) (lf 140203907735727)) (node (lf 11342520453) (lf 1450033) (lf 14161584277) (lf 1007675)) (node (lf 100615582834835) (lf 1107989974220161174) (lf 15101321431) (lf 3260715)) (node (lf 15100813465) (lf 565315) (lf 9076843046387410583718) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 16107044931) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 6376005711) (lf 62129655382064)) (node (lf 927837190414786694) (lf 11879686289) (lf 118211661586583) (lf 69827176546398)) (node (lf 1253401) (lf 1548349) (lf 53332555735073) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 13758931077) (lf 15638241449) (lf 126454038577176))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 8781650092566125265038) (lf 67076786634802)) (node (lf 10403111059) (lf 12148170899) (lf 14832853147) (lf 17249018081)) (node (lf 14698111123) (lf 1432213954964701230) (lf 6913040483) (lf 3342667)) (node (lf 1026919682631049348) (lf 8486466157489704943750) (lf 7584194661) (lf 16107044899))) (node (node (lf 1122313) (lf 4228259887) (lf 132506252353741) (lf 17114783975)) (node (lf 99516071190661) (lf 99517749035156) (lf 1826911) (lf 3211543)) (node (lf 999903581619568790) (lf 17114325167) (lf 1044961022799544484) (lf 3342701)) (node (lf 127005875314855) (lf 647235) (lf 69826572574823) (lf 13087703092)))) (node (node (node (node (lf 286727) (lf 14362001475) (lf 286727) (lf 286727)) (lf 92919941079177) (lf 7315628109) (lf 9372026984762366017742)) (node (lf 11342651529) (lf 26941055115281) (lf 14094467220) (lf 17114816699)) (node (lf 14429659287) (lf 1531963) (lf 140202699612375) (lf 3309873)) (node (lf 417827) (lf 1614019) (lf 136904835916005) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 5302181903) (lf 9445818464107210014928)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 1108003719927611542) (lf 9445881521099734106334)) (node (lf 13745371906056) (lf 4094074925) (lf 53332622835744) (lf 3293509)) (node (lf 125905692598437) (lf 56630687883271) (lf 16712016041) (lf 139648178307096))) (node (node (node (lf 4765048839) (lf 131956697071716) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 53331750395921) (lf 2023603)) (node (lf 7748434236364146507923) (lf 837769598330101906) (lf 9224371956933029675162) (lf 3187075)) (node (lf 6241394709) (lf 17114325179) (lf 1876069) (lf 3293521)) (node (lf 30239321546759) (lf 15638077639) (lf 7584194605) (lf 11274838056))) (node (node (lf 22541666230281) (lf 7449468967) (lf 16174948497) (lf 16577781943)) (node (lf 810731505810817156) (lf 34638307680295) (lf 69825498701911) (lf 3178789)) (node (lf 1318945) (lf 12819243169) (lf 56631493189671) (lf 3285391)) (node (lf 127005875298439) (lf 1695949) (lf 69826572574767) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 14027432077) (lf 9372022478413690945710)) (node (lf 112161729912964) (lf 11216124826914795126800) (lf 52232641470535) (lf 8188166236)) (node (lf 12282159251) (lf 4228341811) (lf 14967038159) (lf 3277107)) (node (lf 24741763391493) (lf 1613893) (lf 16175145191) (lf 92369177608216))) (node (node (node (lf 10000375941) (lf 15772336214) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 14027448519) (lf 9445818464106941382832)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 720660063086346376) (lf 12685107381) (lf 141302345474257) (lf 3227975)) (node (lf 99517413499013) (lf 15503843527) (lf 909419) (lf 548899))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 15101206735) (lf 1859795)) (node (lf 3556941843) (lf 32988906012692) (lf 761947) (lf 3260675)) (node (lf 414348759649124364) (lf 1564847) (lf 59380406698020) (lf 3211615)) (node (lf 56628540137479) (lf 127557309087940) (lf 110016382146554406048989228) (lf 125355600674856))) (node (node (lf 9731907719) (lf 11879702695) (lf 12470404365078690807826) (lf 140754200477928)) (node (lf 30238247673863) (lf 34088551858198) (lf 12913153249393756520526) (lf 3326245)) (node (lf 53328528744465) (lf 17248428193) (lf 495452590436827174) (lf 3187075)) (node (lf 1035927981128999046) (lf 1695939) (lf 110621361578709332567834702) (lf 136351522422836)))) (node (node (node (node (lf 106662426886276) (lf 876611) (lf 106662426886276) (lf 106662426886276)) (lf 1044931881915957412) (lf 14832738445) (lf 62129722499121)) (node (lf 11745239183) (lf 11879702673) (lf 51682885648406) (lf 2089087)) (node (lf 14429642887) (lf 16845873339) (lf 1843297) (lf 3244351)) (node (lf 55528088969221) (lf 1876165) (lf 15638257833) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 14966972615) (lf 1007667)) (node (lf 1812127763) (lf 3691405331) (lf 4501428942933745877018) (lf 141304358904033)) (node (lf 87971199107208) (lf 69823216705591) (lf 9445746397716005126304) (lf 3195211)) (node (lf 810742502202318980) (lf 15503777927) (lf 1958123) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 17046683755) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 123709085573265) (lf 17114800375)) (node (lf 3556941829) (lf 99517816152213) (lf 761933) (lf 3178761)) (node (lf 10403111055) (lf 140200551866551) (lf 125909316706469) (lf 3309923)) (node (lf 100617059377319) (lf 127557309087880) (lf 130307497500845) (lf 131952670539816))) (node (node (lf 84122371432581) (lf 16040452263) (lf 14698602707) (lf 17181909224)) (node (lf 47832446984199) (lf 105015642742935) (lf 140202833862875) (lf 3326247)) (node (lf 1319057) (lf 1153025970829394080) (lf 128108608413863) (lf 92368640737296)) (node (lf 22542605918217) (lf 1925339) (lf 140203907735783) (lf 117659958689846))))) (node (node (node (node (node (lf 155653) (lf 15772074038) (lf 155653) (lf 155653)) (lf 26391030841352) (lf 7315529805) (lf 140203773452495)) (node (lf 92919001391241) (lf 26941189333009) (lf 14832672917) (lf 8523833435)) (node (lf 118207768879251) (lf 1107986125593821334) (lf 140202833862863) (lf 3309867)) (node (lf 15100813457) (lf 581699) (lf 9076870068535266164902) (lf 117657408552976))) (node (node (node (lf 2483200005) (lf 16107724912) (lf 2483200005) (lf 2483200005)) (lf 385059) (lf 7449747535) (lf 132507192107217)) (node (lf 1187857) (lf 16174686381) (lf 1108007568553951430) (lf 69827176546366)) (node (lf 18143619768341) (lf 4094124085) (lf 53332622934096) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 16712081641) (lf 10201423896))) (node (node (node (lf 4764803079) (lf 126459138850916) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 1712209) (lf 2056439)) (node (lf 12013723795) (lf 12550856883) (lf 16846151899) (lf 17248952545)) (node (lf 119859250946194) (lf 1432213954964668462) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 1368103) (lf 14027382981) (lf 62129722662989) (lf 17046683683))) (node (node (lf 22541129293831) (lf 7449485359) (lf 123709085556881) (lf 17114783959)) (node (lf 10268876933) (lf 846776247694688404) (lf 53332690034775) (lf 3277079)) (node (lf 999903581619568782) (lf 12819341489) (lf 1062975421309026468) (lf 3162479)) (node (lf 127004935774343) (lf 745551) (lf 62129856897103) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 14027432133) (lf 9372026984762366017710)) (node (lf 6198790635083801870468) (lf 62125695672361) (lf 120960373522580) (lf 1144052309766652090)) (node (lf 100615582834823) (lf 4228358203) (lf 14967070935) (lf 3326257)) (node (lf 811043) (lf 1630403) (lf 15638257893) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 7449862223) (lf 9445818464107210014896)) (node (lf 7674566190327676371080) (lf 16174686353) (lf 1108007568553853078) (lf 9445881521099734106302)) (node (lf 17593863946248) (lf 4094074925) (lf 53332488618016) (lf 3342661)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 9150666052579048063144) (lf 11274616867))) (node (node (node (lf 9597689991) (lf 139653278580836) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 62128917192721) (lf 2056419)) (node (lf 1220629) (lf 1482805) (lf 1810525) (lf 3195139)) (node (lf 6241624097) (lf 12819292335) (lf 59930162520101) (lf 3342673)) (node (lf 56628540153895) (lf 14027382921) (lf 7315693645) (lf 13087604776))) (node (node (lf 9739988966106397196292) (lf 4228243471) (lf 1728595) (lf 16577650871)) (node (lf 1237015) (lf 34638307680279) (lf 69825498701903) (lf 3195173)) (node (lf 2214797329) (lf 12685025441) (lf 61029808136231) (lf 3309935)) (node (lf 819750800968704134) (lf 1679555) (lf 62129856700463) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 14832738501) (lf 1974385)) (node (lf 1216014781417381894) (lf 11879702697) (lf 52232641470487) (lf 8188166204)) (node (lf 14429642899) (lf 8254906427) (lf 17114587351) (lf 3309875)) (node (lf 55528357437477) (lf 1459208065340948484) (lf 132506789404841) (lf 98966247473176))) (node (node (node (lf 11074117765) (lf 131955757547606) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 14966989007) (lf 9445818463007429755056)) (node (lf 1204243) (lf 3959857203) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 720660063086346376) (lf 12685058221) (lf 1153045214564942032) (lf 3293511)) (node (lf 125906229502117) (lf 13893165191) (lf 876643) (lf 1597475))) (node (node (node (lf 10134610055) (lf 16107044971) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 16174948559) (lf 1859763)) (node (lf 1677893637) (lf 29140413874196) (lf 6510321741) (lf 3293443)) (node (lf 414364153214615564) (lf 17114325167) (lf 55531914428452) (lf 3293535)) (node (lf 88858040197222780681601030) (lf 114362498449544) (lf 132507057823949) (lf 126455112319016))) (node (node (lf 92919001325703) (lf 16040468655) (lf 1761491) (lf 140754200477928)) (node (lf 47830433718279) (lf 30239925518358) (lf 12913288357932669026382) (lf 3211559)) (node (lf 10805780625) (lf 104466222547104) (lf 56631426072614) (lf 3219847)) (node (lf 1035927981531652230) (lf 1794255) (lf 110620845065368920025317422) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 1925187) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 62129789829200)) (node (lf 13892722831) (lf 16174686383) (lf 47834259308566) (lf 69827243663455)) (node (lf 14429905047) (lf 12550824091) (lf 53332690051153) (lf 3277119)) (node (lf 55528894341157) (lf 1613957) (lf 16175145189) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 15033262176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 16040714439) (lf 811091)) (node (lf 10134659219) (lf 92484965266054652776169490) (lf 14967087323) (lf 17249067249)) (node (lf 87971199090824) (lf 69823216672815) (lf 1153045214564843680) (lf 3244363)) (node (lf 1026919682631073957) (lf 127008023109831) (lf 1925347) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 17047576702) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 15101206733) (lf 16712130791)) (node (lf 99516071190675) (lf 103915996881045) (lf 15101305051) (lf 3195149)) (node (lf 14966546575) (lf 12819292335) (lf 128108474179749) (lf 3342691)) (node (lf 96218610196615) (lf 127557309071496) (lf 1080994218401956012) (lf 139649252048936))) (node (node (lf 9731907717) (lf 16040583343) (lf 14430134419) (lf 2056315)) (node (lf 10256632912558071889926) (lf 135801968320663) (lf 15101321435) (lf 3162411)) (node (lf 15100813457) (lf 140750240481440) (lf 9076870068535266394310) (lf 98965710602256)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 132507192058063) (lf 123157516910646))))) (node (node (node (node (node (lf 286725) (lf 131953610063926) (lf 286725) (lf 286725)) (lf 26391030824968) (lf 6241755205) (lf 140203773452463)) (node (lf 10268844169) (lf 62125695688745) (lf 14765670596) (lf 8523833403)) (node (lf 10268893319) (lf 1107989974220062870) (lf 15101321423) (lf 3326251)) (node (lf 303139) (lf 680003) (lf 9076870067985174806694) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 6375989319) (lf 141303419347153)) (node (lf 1771031555610981269512) (lf 11879653521) (lf 999917328870719638) (lf 69827176415294)) (node (lf 18143619751945) (lf 4094124085) (lf 53332622934048) (lf 3195205)) (node (lf 99517413531813) (lf 1630279) (lf 136905372803241) (lf 15771828248))) (node (node (node (lf 2617434119) (lf 15301697636) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 62128917192783) (lf 2023651)) (node (lf 14161207443) (lf 12282388627) (lf 14967070875) (lf 1157564758855909600)) (node (lf 4093911067) (lf 12819325111) (lf 15504023779) (lf 3211601)) (node (lf 30239724216359) (lf 15637995717) (lf 62129722662957) (lf 98967321215016))) (node (node (lf 22541666164743) (lf 4228243495) (lf 16175079633) (lf 17114783927)) (node (lf 12147957909) (lf 103366241058964) (lf 69825498701915) (lf 3326231)) (node (lf 999903581619536014) (lf 12819341473) (lf 1062977070777794724) (lf 3211631)) (node (lf 100617059360903) (lf 745539) (lf 62129856897071) (lf 123157382692916)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 97318121824393) (lf 14832771277) (lf 8855513644349823500462)) (node (lf 3020038157) (lf 62125695639569) (lf 14765555860) (lf 8255283261)) (node (lf 118207768879239) (lf 4094124083) (lf 17114587355) (lf 3195187)) (node (lf 1351717) (lf 1728707) (lf 128108608659625) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 7449731087) (lf 8892402629997261095088)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 17593863929864) (lf 499765) (lf 141302345490653) (lf 3162439)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 1925227) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 15772467302) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 12396644407632502292496) (lf 2056403)) (node (lf 1677893651) (lf 33538661720085) (lf 6510321755) (lf 3227907)) (node (lf 4093812749) (lf 1564855) (lf 59930162274341) (lf 3277139)) (node (lf 56627600613383) (lf 15637995657) (lf 7315693613) (lf 117659019165736))) (node (node (lf 9740061023700435124228) (lf 7449600047) (lf 6107619411) (lf 2039929)) (node (lf 30238247673875) (lf 34638307581975) (lf 69825364451415) (lf 3227941)) (node (lf 6509830169) (lf 17248526513) (lf 60480052543558) (lf 3342703)) (node (lf 1035927981531660455) (lf 1794253) (lf 69826438291535) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 15906480325) (lf 62129856946257)) (node (lf 1216014783430647814) (lf 97318524493969) (lf 52232641372183) (lf 8188035132)) (node (lf 118209782145171) (lf 12685107379) (lf 17114587343) (lf 3162431)) (node (lf 29139809902597) (lf 1679557) (lf 16712016103) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 128655344124076) (lf 16040730831) (lf 1007715)) (node (lf 1543675923) (lf 3557187603) (lf 6376087635) (lf 141304358969585)) (node (lf 87971199107220) (lf 103916332548268) (lf 1013431976714698912) (lf 3342663)) (node (lf 125905692565637) (lf 15503909063) (lf 1007723) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 16108052592) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14027448465) (lf 1728691)) (node (lf 3556974613) (lf 32988905898004) (lf 6510321741) (lf 3326211)) (node (lf 14966595735) (lf 2089151) (lf 59380406452260) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 1044949476048404616) (lf 132507057823917) (lf 11275165736))) (node (node (lf 10268778631) (lf 12819226791) (lf 1794259) (lf 17181909238)) (node (lf 47832447000599) (lf 34088551759894) (lf 12913288357382577635406) (lf 3227943)) (node (lf 1319065) (lf 140750240579760) (lf 60480052314150) (lf 83572547584016)) (node (lf 1384489) (lf 1925327) (lf 110621361578709332567638062) (lf 12214362166)))) (node (node (node (node (lf 1409359877) (lf 1597547) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 1695823) (lf 62129789829168)) (node (lf 11745222791) (lf 11879686313) (lf 51682885550102) (lf 69827243532351)) (node (lf 118209782145159) (lf 16845856923) (lf 53332690051105) (lf 3309887)) (node (lf 55528894275589) (lf 15369543813) (lf 132506789388457) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 14966972559) (lf 811059)) (node (lf 10403094675) (lf 12282405043) (lf 14832853203) (lf 17249067233)) (node (lf 1270064576834265106) (lf 1432179320012849198) (lf 1153045214430625952) (lf 3260747)) (node (lf 1026915284316102788) (lf 118211393151111) (lf 2056427) (lf 876579))) (node (node (node (lf 13356032135) (lf 139654083887216) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 16174948557) (lf 16712130775)) (node (lf 10268876947) (lf 103366241173668) (lf 15101305037) (lf 3162383)) (node (lf 855771900466610318) (lf 140200551833775) (lf 1062977070778040516) (lf 3178861)) (node (lf 127005338443943) (lf 647245) (lf 1067481769849749676) (lf 100067638165556))) (node (node (lf 92919001325701) (lf 16040452239) (lf 14698569875) (lf 1040507)) (node (lf 10256777044238822162438) (lf 855784546461073558) (lf 123710025162959) (lf 3195179)) (node (lf 1843361) (lf 140750106263712) (lf 9076870068535266394278) (lf 100065222246416)) (node (lf 26940786647049) (lf 1679437) (lf 132507192058031) (lf 125356540198966))))) (node (node (node (node (node (lf 548869) (lf 139650191573046) (lf 548869) (lf 548869)) (lf 97318121824421) (lf 7315497029) (lf 140203773255855)) (node (lf 11342585993) (lf 62125695688721) (lf 14765670548) (lf 17114816731)) (node (lf 12282175639) (lf 9076653868811560468630) (lf 17114603743) (lf 3178801)) (node (lf 319523) (lf 811075) (lf 132506789404901) (lf 125353990062096))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 7449731143) (lf 132507057660081)) (node (lf 2951695242168969052168) (lf 16174686377) (lf 1108007568553951382) (lf 140204578824383)) (node (lf 17593863946260) (lf 499771) (lf 436900847076114464) (lf 3227973)) (node (lf 95119098552453) (lf 56630687948871) (lf 16175145129) (lf 131951596797976))) (node (node (node (lf 4764917767) (lf 15772450916) (lf 4764917767) (lf 4764917767)) (lf 3984766962290204639244) (lf 62128917192781) (lf 2023635)) (node (lf 14161240211) (lf 12550824083) (lf 14698569883) (lf 3162371)) (node (lf 4093911061) (lf 1564859) (lf 1053968771944571074) (lf 3244369)) (node (lf 56628003282983) (lf 13356277897) (lf 7584194637) (lf 100066832859176))) (node (node (lf 22541666164741) (lf 3154436111) (lf 15101206673) (lf 16577781975)) (node (lf 12147925125) (lf 1499191) (lf 53332690001999) (lf 3244315)) (node (lf 999903581216882830) (lf 17248542909) (lf 1892455) (lf 3244399)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 69826572574799) (lf 125356405981236)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 15906513101) (lf 9372026984762365821102)) (node (lf 9887797121270329483268) (lf 11216124826914795126824) (lf 1761367) (lf 7315628093)) (node (lf 118209782161559) (lf 8254890043) (lf 140202699579599) (lf 3227955)) (node (lf 29140078370853) (lf 1859779) (lf 136905372803303) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 4058707078566841466894) (lf 9445818464107209818288)) (node (lf 7674638256168252850312) (lf 1466419) (lf 1794139) (lf 9445881521099197104318)) (node (lf 88520954929289) (lf 499757) (lf 123710025212065) (lf 3211591)) (node (lf 125905424130181) (lf 14430101703) (lf 893035) (lf 12214255651))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 12396716465226540220432) (lf 2056371)) (node (lf 29138736029715) (lf 32988906012708) (lf 6510321755) (lf 3252619)) (node (lf 6241624085) (lf 17114325175) (lf 59380406698052) (lf 3162463)) (node (lf 56628540203047) (lf 15638077637) (lf 7315497005) (lf 123156577386536))) (node (node (lf 84122371432583) (lf 4058562945784431820814) (lf 5839151123) (lf 141303956300009)) (node (lf 47830433718291) (lf 34088551858214) (lf 69825364418639) (lf 3309861)) (node (lf 6509830161) (lf 17248526497) (lf 60480052543526) (lf 3252619)) (node (lf 1035923583082487942) (lf 1925325) (lf 69826438291503) (lf 131953475846196)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 15906611405) (lf 62129856946225)) (node (lf 9731956871) (lf 132503030849705) (lf 51682885648454) (lf 7248511036)) (node (lf 12282159239) (lf 12685107355) (lf 9371954918371161194702) (lf 3211583)) (node (lf 55528894308389) (lf 15369609413) (lf 136904835915945) (lf 10201096216))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 14027448463) (lf 1007699)) (node (lf 5570207763) (lf 3959873587) (lf 6376087579) (lf 17249067257)) (node (lf 84122707067016) (lf 1564735) (lf 1153045214564941984) (lf 3162443)) (node (lf 125906229436549) (lf 14430036103) (lf 1941739) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 16644923512) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 132506252353743) (lf 1126035161941164210)) (node (lf 29138736029701) (lf 103915996995749) (lf 794717) (lf 3350935)) (node (lf 12819112079) (lf 12819325111) (lf 128108474425509) (lf 3228003)) (node (lf 88859811120685952352403462) (lf 127556637982856) (lf 132507057627309) (lf 15771959336))) (node (node (lf 11342520455) (lf 11745419407) (lf 1728659) (lf 16712122600)) (node (lf 47832446984211) (lf 105015642841239) (lf 123710025195735) (lf 3309863)) (node (lf 15100813465) (lf 140750240579744) (lf 131407277777063) (lf 9663963152)) (node (lf 26940786663461) (lf 1794243) (lf 110621361574202983892762670) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 1925315) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957384) (lf 5436465223) (lf 62129789599792)) (node (lf 13892706439) (lf 132503030833321) (lf 423386199232135190) (lf 69826438225983)) (node (lf 7896026202252887867526) (lf 9224227824150620029082) (lf 53332689952801) (lf 3326271)) (node (lf 88253503491431971867082756) (lf 15369609413) (lf 16712016101) (lf 125354526933016))) (node (node (node (lf 1543577607) (lf 131956428636256) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 16040714383) (lf 679987)) (node (lf 12013707411) (lf 12550840499) (lf 16846135515) (lf 17249018097)) (node (lf 12550627475) (lf 1432213954964701238) (lf 1859683) (lf 3293515)) (node (lf 1026919682362613892) (lf 127008023044231) (lf 1941613) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 139654620758136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 14027432081) (lf 16712130743)) (node (lf 12147925139) (lf 103366241173652) (lf 123160135155916) (lf 3211535)) (node (lf 999887088542466190) (lf 17114325175) (lf 1062977070778040484) (lf 3309933)) (node (lf 100616656707719) (lf 745549) (lf 1957999) (lf 12080144436))) (node (node (lf 10268778629) (lf 8781505959783715618958) (lf 14832787605) (lf 1007707)) (node (lf 10268893331) (lf 1107989974220161190) (lf 140202833862871) (lf 3244331)) (node (lf 10805780625) (lf 1597507) (lf 8781695141208057757862) (lf 9664225296)) (node (lf 26391030841380) (lf 5436448837) (lf 140203907735759) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21861d384e7092d 0xbf617e86490609 0x1a92182c2bd0601 0xd4c11a48638cfa) (w 0x1af429e43498692 0x198c28784a290cb 0x15cc31e82f290cf 0x21ae0e282ee90d3)) (q (w 0x1bfc0d082270676 0x1b3436486cf0dd2 0x15f2436c00b0d8e 0x1a8a437c6490ca6) (w 0x18e417848718bc2 0xfea43ac6a510e7 0x126243bc50509f6 0xac417848798c7e))) (q (q (w 0x21f633184a690f7 0x41400c487f8212 0x191c255488181fe 0x13f41d784a5894a) (w 0x22161cd84889107 0x2226326888781ce 0x4e2445c0d505a1 0xd4411a488d82ee)) (q (w 0x5d409c4347868e 0x22462a0856c911f 0x2172449c0e5090d 0x19d433c86590b46) (w 0x225e300827e912b 0x14da44cc7730e71 0x5f4283889b8d7a 0x227e1aa86ac913b)))) (q (q (q (w 0xbf20b3c35502cd 0x16a433c48a186be 0x22961af815c9147 0x229e332835f0601) (w 0xc02454c5a10ab9 0xed425448ab8cd6 0x22be28084a6915b 0x125c458c6370d41)) (q (w 0x22d61ca84849167 0x198c28983b70955 0x6b442382348957 0xedc25248b7834a) (w 0x3ee37080fa9173 0x8d245dc64905bd 0x99c17748bd853a 0xe54246426784d6))) (q (q (w 0x22fe153837c84d7 0xb4a460c4650a79 0x197441a48c38562 0x1f12462c6750cb2) (w 0x197c33b48c781ca 0x232e0e182ee9193 0x1fba466c0e50fe5 0x1d5439f48cf81ca)) (q (w 0x234611383e70e06 0x19d2469c65d0ce9 0xb0416f48d58cbe 0x37c00c48d781be) (w 0x10a421688b291b3 0x22ce2d48676885b 0x6246dc2a706e9 0xd541bd48dd876e))))) (q (q (q (q (w 0x1b5c38248df82ea 0x11cc2434705844e 0x238e332830091c3 0x23961a681df05f9) (w 0x154a473c35502c9 0x144c43f48e98c7a 0xf5c20583d890ff 0x1b9636b86e491d7)) (q (w 0xbf2476c3b70951 0xd6411a48ef83b2 0x23c60c087e486b3 0x20a246ec38b11b9) (w 0x1a0c35248f38302 0x191c32a830291eb 0x23e605e815c91ef 0x89a47dc1750261))) (q (q (w 0x196433a47038e06 0x5dc283853a91fb 0x2406260853691ff 0x240e2cc81e3043d) (w 0x239a482c43b0c21 0x2202473c17d0a0e 0x87a440c1091016 0xbca483c5a7054e)) (q (w 0xcb434a4909855e 0x2362486c4d71217 0x170434b48d981ce 0x244615882d0921f) (w 0x4ca489c4bf0cad 0x5bc2934915810a 0x110c03083da8a4f 0x24660428138922f)))) (q (q (q (w 0x122248dc4cb0d29 0x11cc253491d8746 0x248633e8694923f 0xb3a491c67b0d29) (w 0xe642b04925832e 0x24a619682ce924f 0xbba495c6390d29 0x13a424b492d866e)) (q (w 0xf9c44c8764925f 0xbba499c5f31263 0x1dbc36649358562 0x24e600586ff126f) (w 0x15742b082550bb5 0x24f60cb81fe9277 0xf9c00589370e75 0x24fe32786b2926f))) (q (q (w 0x5a44a0c4d70a55 0x25160e182f29287 0x18824a3c1b105c1 0xac416749498b82) (w 0x25363b7873a9297 0x1a4a4a7c6350aa1 0xaf417049518642 0x25560cb855292a7)) (q (w 0x32236ac6d70da9 0xb0c32b46d78582 0x2566060811e92af 0xb4a4adc2c30469) (w 0x1704402495d831a 0x175c1fd495f8ffa 0xe2c318862b0862 0x18c4127862892c3)))))) (q (q (q (q (q (w 0x8d24b1c6290bba 0x3d424e49658d12 0x25a615882f292cf 0x1a4a4b3c4e912cd) (w 0x1b34005496b8b92 0xc8434a46cd8d9e 0x25b6034812a8d9f 0x1a424b7c7050ed9)) (q (w 0x256c1804971880e 0xaf416e497383ce 0x25de0ee823492eb 0x195a49cc939044d) (w 0x89a163c689058e 0x18f417746ff8dfe 0x25ee31a854e92f3 0x8d239dc73b07cd))) (q (q (w 0x1384359497d8662 0x260601a82de92ff 0xb8a4c1c25105bd 0x1b1c0054985855e) (w 0xc841b946c78d92 0x14924c3c2810d93 0x3d424d498982da 0x26361a786aa9317)) (q (w 0x25fa4b2c5bd12c9 0x1384292497f8cf6 0x26460348782931f 0xdca4c9c0f10255) (w 0x32c093499582f2 0x4b24ccc0eb132f 0x132c243499b81ae 0x2f40a1499d8196)))) (q (q (q (w 0x268607a82f2933f 0x268e24d863f05e5 0xe8c2b049a581ea 0x26a626f848a934f) (w 0x1aca4d5c4d70d21 0x24ac16849ad86be 0x26c619682d0935f 0x26d615889b381aa)) (q (w 0x49a4dbc4e90a45 0x19f448649b981aa 0x1f3427487da9377 0x11dc1628656937b) (w 0x58c4ac8164937f 0x270632d867692b3 0x18e416849c38af2 0x271e2e08690938b))) (q (q (w 0xc6e18e831b0cad 0xc762e4832b0d25 0x1d424e4c0eb0935 0x13d444cc3e71132) (w 0x273613b80a09397 0x125a4e7c0890275 0x24fc45349d18c6e 0x25f249fc10706be)) (q (w 0x79c16f89d38666 0x275e32d867093ab 0xf6a4ecc3910919 0x11cc24449db805a) (w 0x277e083830093bb 0x2786169863d0aa1 0x278e318840f0c55 0x251e16f894712f9))))) (q (q (q (q (w 0x126c4bec63b0ad9 0xddc14c89d293cb 0xa841a449e786f6 0x1a824f4c37706fa) (w 0x11942d549eb8bc2 0x19d24f6c3d307ae 0x181411a49ef8d82 0x9cc12582ac93e3)) (q (w 0x128a4f9c37b06ee 0x26044ba49f589fa 0x13dc2514981857a 0x11ec25449f788f2) (w 0x27ee335811513f3 0xb924fec4730951 0x1ab24ffc37d0492 0x15042b74a018a0e))) (q (q (w 0x1c963b987249407 0x167c33b4a058e8a 0xafc0de82dc940f 0x1741814a098456) (w 0x6341724a0b80b6 0x283e21d860e941b 0x28462f685ef11a1 0x2362509c63b0ae5)) (q (w 0x15142be48d98716 0x285e13a81ee942b 0x286632a88f70602 0x4e250dc1cb0ae9) (w 0x282c50b4a1d809e 0x43c25483030602 0x287e2f08a02942f 0xb82510c5e10add)))) (q (q (q (w 0x288e070813b005a 0x15b2512c29b06f5 0x3941704a278c6a 0x28ae22d853c9453) (w 0x1a82516c5a310a9 0x1fb443b4a2f8cfa 0xa8c1a348778fc2 0x14ea518c37706fa)) (q (w 0x13f429d4a338a02 0x42c0f74a3588ae 0x28de17f830104e2 0x161251cc5c10d25) (w 0xbfa51dc5df074a 0x28f61a786ab0aee 0x28fe0e180eb0605 0x290609c802b0269))) (q (q (w 0x38c09d802f0911 0x2916265848c9487 0x19da523c02f0919 0x19e2524c65b0b12) (w 0x39416f4a4b8b1e 0x293e138837a949b 0x294619989d3068e 0xddc1be82a1068d)) (q (w 0x295604c827e94a7 0x274c52883470532 0xdf2528ca530666 0xd4c1a489d30542) (w 0x8d252bc18313ce 0xdf41a2834b0546 0xe942c04a5986ee 0x79c17f4a5b8386))))))) (q (q (q (q (q (q (w 0x284e509849a94bb 0x297e332834f05fd 0xb92530c3910aa5 0x4d2531c02b005a) (w 0x1640f54a658302 0x1602533c27505f2 0x3942444a6980a2 0x29b62f08a2e94d7)) (q (w 0x29aa537c65305c1 0x1b540054a7188e6 0x1514330857c8dab 0x29d627b84a494e7) (w 0x160253bc67d0d21 0xa6c4e94a798cce 0xd2c52782fe94f7 0x29fe0f4830294fb))) (q (q (w 0xdf41bd834b13a5 0x2a0e04b80ae9503 0xb821acc35d06b1 0x9e417f4a85836e) (w 0xc1413a8302950f 0x19a452e4a89857a 0x2a3633483049517 0x21f24c1c98305c1)) (q (w 0x178430e4a8f89fe 0x28361908a0c9523 0x592549c5df0d65 0x2a561ad82fd04ee) (w 0x1e9a54bc5410ae5 0xc1254cc775051a 0x110254dc34f0cca 0x25943554a9d8136)))) (q (q (q (w 0x2a861cc81bc953f 0xf62551c2e10912 0xdea552c4650b22 0xbfa553c17d068e) (w 0x193c3554aa980b2 0x2ab62a2857a9557 0xbf2521c6471485 0x19f43514aaf869a)) (q (w 0x2ace1d283d29563 0x1ac4356860112c9 0xbc419b86ac956b 0x1c9a55bc6390cf6) (w 0x229a4a6c3e7129a 0x296255cc2bd020e 0xdf252cca8114f6 0x1ac253dc3330546))) (q (q (w 0x6f2357c6af0c86 0x2732358c03304a6 0x16f434549cd80aa 0x18462dc86108d17) (w 0xf02304c5b90c11 0x16e430643c18716 0x182e2dc860a8c1b 0x183a2a3c38f0a8d)) (q (w 0x16dc2ed460f8b72 0x17762db85dc8bb7 0xc12482c5b91209 0x197433b4abb8cbe) (w 0x283e2dc8a0e957b 0x74a2e8c5af0ba1 0x61c0eb41d3830e 0x7560c381d483af))))) (q (q (q (q (w 0x11c215dc1890575 0xe0c1d54471870a 0xeb61c183ac8757 0x17d20cfc185033d) (w 0xe041c945f58b62 0x17de2d885f68727 0x17ca2f8c5b10be1 0x16cc2a145f38b62)) (q (w 0x6860c281a08a87 0x23920d1c1850345 0x46425548e5822e 0x240e03b89028957) (w 0x25ca4efc65f13bd 0x8b44b049738cd2 0x295e35e8a5692c3 0x2862529c17914a5))) (q (q (w 0x13bc2164a198c8e 0x28f63328a3c885b 0x2942508c5b11421 0x6144364a5182f2) (w 0x1b4e369800a90db 0x2a365c6cb0015 0x1bec113400b8da2 0x1bee37e82268da3)) (q (w 0xaea113c701044d 0x1c4415d46fd8e1e 0x1c3638682ba8e03 0xf9a15dc7130575) (w 0x1ce41f3470f8e6e 0x1c4e39e83e68e23 0xf9a39bc73f07cd 0x1d3423843e78e82)))) (q (q (q (w 0x1ce63ab854288e3 0x150a39ec75b0a85 0x1dc438a45438eb2 0x1b763b886dc8e2b) (w 0x1d3a396c7710e59 0x1dc43b1473f8ee2 0x1b463b886d08e83 0x1b6a387c7710e1d)) (q (w 0x1dcc37546db8ee6 0x1b2e3b986ca8dd7 0x1c3237dc7730df5 0x1dcc388470d8ee6) (w 0x1bb63b786ec8e23 0x1c9a37ac76f0de9 0x1dbc39847278ede 0x1bf63b786fc8e63))) (q (q (w 0x2a39cc76f0e71 0x1da4113400b8ed2 0x1c4e3b48712844f 0x1cca394c7550e51) (w 0x1d543a447338eaa 0x1d363aa87528e93 0x1cda369c7550da5 0x1c8438f47378eaa)) (q (w 0x1bc639086f08e3f 0x1c2a37cc7210df1 0x207c00c470b8e42 0xfc61f880188e43) (w 0x621c6c38d0031 0x1ecc00c43898712 0x1d4e40e80188e9f 0x621bfc37f0031)))))) (q (q (q (q (q (w 0xe3c00c438b8716 0xfae1f58018871f 0x621fbc3f70031 0x204c00c47558f96) (w 0x1d6641380188eaf 0x623adc8230031 0x1fdc00c47639016 0x1dbe40b80188ed3)) (q (w 0x623b8c7990031 0x1f8400c4773901e 0x663c080188f33 0xfea00bc01707f5) (w 0x541fd40118022 0xfee0c5873c802b 0x1ce22a1c18b0a85 0x25cc17e47398316))) (q (q (w 0x1e063358a168e7b 0x158a3d9c19713c1 0x132c32886970b7e 0x15523e5c48d0912) (w 0x23a416747e1832e 0xacc49c47f7832e 0xb440ca880b856a 0xe641ed480f85aa)) (q (w 0x6f2409c4650b36 0x205e1708983005a 0x207608581010711 0x78440fc6690b01) (w 0x87412481c09047 0x209e0f185991206 0x23a60d682c105c1 0x1d524b9c35911c5)))) (q (q (q (w 0x1fa24f0c0dd01c6 0xf5a50bc7ef0bc2 0x404085881d0716 0x2afe0d582e0903b) (w 0x2b0608581010ea9 0x812561c1e10af9 0x2492562c28d00d2 0xbc2563ca390c72)) (q (w 0xd416e4ac9855e 0x282650482bf1597 0x1c3c0cc87230725 0x1a42566c5510a9e) (w 0x154a567c5510c6a 0x73449c4ad1831a 0x70c0ff4ad3838e 0x25d417f8ad5831a))) (q (q (w 0x282416f4ad7857a 0xa6411a4a09857e 0x18405842a18542 0x7d40c686b1040a) (w 0x2b6e07686cc95b3 0x15ba56ec33706e5 0x2b7e2a085e10396 0x23d2570c3b50b09)) (q (w 0x111c1f348f589ca 0x1a0c25c4ae3888a 0x2b9e069812c95cb 0x80a574c1cb1405) (w 0x1872575c12b05da 0x7fa576c5af0b62 0x322577c187030a 0x2bce23d8af18226))))) (q (q (q (q (w 0x2e07e800b0dc5 0x24da56bc66b15ad 0x1b5249bc1990b86 0x179c1f34af581e2) (w 0x3b415c82f095ef 0x1ff41a68ad695f3 0x2bee1a6830095af 0x2bf633582bd0236)) (q (w 0x149257fc1c50dfd 0x28fc0934b0189ca 0x8941a14a3f83fe 0xd54403433f867e) (w 0x18fc1784343869a 0x32c0c682e29607 0x2c1e1508372960b 0xe22580c4cf1601))) (q (q (w 0x192416084a70232 0x2b6412481bc9613 0x14942708b0905c6 0x121c24484cb0736) (w 0x1e3256cc47303ea 0x6641c94b0982f2 0x128a585c54f0aa2 0x32c51f4b0d876a)) (q (w 0xaf44ba82df031a 0x3340a84a3f8cd6 0x3b4066812682a3 0x2c460e58572961f) (w 0x39c1bf4b138a82 0xd543574b1581be 0x2c661d983d2962f 0x12a427080eb10e9)))) (q (q (q (w 0x21d633383b50946 0x121a433c3af10cd 0x3343694b1b81ce 0x2c7e2f0856c963b) (w 0x7241794b218a82 0x4400a87589647 0x1c45414b2590b6 0x2c9e1aa83789507)) (q (w 0xdca594cafd0ff9 0x16c430d4b2b869a 0x15443dc4b2d8b5e 0x2b6a597c1850316) (w 0xa041b94adb81e2 0x6344ba4b31866e 0xe1c40887f50aa6 0x46445c4b338702))) (q (q (w 0x4ac0698af4966b 0x153a57ac12d161e 0xe1c4088b378b82 0x19f451c4b398702) (w 0xc3c3828ae29677 0x1a5c348852b0cfe 0x2cf633f8ae2861f 0xc2c1a082270e35)) (q (w 0x18d433f8acc8e37 0x2cfe2da8690959b 0x5b426b830f861e 0xa1459c85c1165e) (w 0x19fc4e54b418516 0x1a8a5a1c9210d2a 0x1cdc4e587030616 0xc3c30c852a968b)))))))) (q (q (q (q (q (q (q (w 0x1ee45a3c16d09ae 0x2ce4142828b1682 0x23b608c88ec9683 0x8142aa80670725) (w 0x111c56689aa9693 0x2bb42e08621088a 0x2d2e15b8640959b 0x545a6c5110949)) (q (w 0x212a5a7c119076e 0x39c27287570956 0x1a3456c8b4501be 0x2bbc0bc8b430642) (w 0x2b6629584430a4a 0xc9c5a8c6810d29 0x11145768ad896a7 0x17242258787088e))) (q (q (w 0x1bba56cc52b0c2a 0x19c03281a30da6 0x2c3c0e281ff0406 0xe6c1ed4b5595de) (w 0x4ac3ab85ab00c2 0x3ac08a811d076a 0x11cc33584a70946 0x5b456c830e96af)) (q (w 0x1aca187cacd15de 0x212c1a48ad98cc6 0x1a442ef867b0cfa 0x211c11b85c90c3a) (w 0x2d645aa830e96b3 0x13842218b570ffa 0x184c0fa85250a56 0x2ce45a08acd02da)))) (q (q (q (w 0x2d1a187c4d70596 0x2b343da82850516 0xc3e59c830f1056 0x1222566c3550d65) (w 0x12ec26f4b418196 0x17940e3856e968f 0x98413186a296ab 0x2d662ef862e96af)) (q (w 0x8025adc0cb0259 0x2d76032812b008a 0x2c9a5afc11b0951 0x1b443834b278d76) (w 0x942aa47078522 0x2d8e387874296c3 0x214c4108b65889e 0x1c441c38b0a96cf))) (q (q (w 0x2c2e22787450e4a 0x1caa586c6671619 0xe0401283930daa 0x2dae15e82de96d3) (w 0x247a52ac35b14a9 0x2dbe3358b6d8236 0x2dc609581fb05e5 0x2616320818d1309)) (q (w 0x1bfa5b9c5b30aa1 0x2ad237ec3110dfa 0x1aec1a783750666 0xa4438583e696eb) (w 0x2d5c11d85af0b96 0x248427284eb0d22 0x97c17a470b8cfa 0xc343204b7784c2))))) (q (q (q (q (w 0x1ec440c83870e0e 0x1c2c5ab823b070a 0xbba385c67d1242 0x16bc59f4b7984c2) (w 0x2419388d0967f 0x2d438986e301fa 0x1a4096812b1666 0x14ac2108b3f0e16)) (q (w 0x8ec1908b5709ca 0x19f434885cb1242 0x17cc2a086408dc7 0x1dac4688b45056e) (w 0x6141004b338e6e 0x11c45994b45830e 0x26142a94b338e26 0x2da45998385070e))) (q (q (w 0x32c05a80f1168a 0x1c2c034812d0256 0xc8411d85cb0dc6 0x2484272869116ae) (w 0x108459f830f0cfa 0x8ec34b46e38a56 0x172c227470b8b9a 0x1c2434087490d22)) (q (w 0x1c2c59f82910e0e 0x19024c2c52b0842 0x152c22787450e1a 0x4b40958201016a) (w 0x23c0a8470d8596 0x113c3a286db0d96 0x113a047c06700ca 0x66407886cd0e8e)))) (q (q (q (w 0x4ac100870d01da 0x12d425b8691011e 0x108459f89cb0cfe 0x1b6e0bc8b2682a3) (w 0x20843bf882513a6 0x18ba0a8c1511036 0x1aec40a85bf0bf2 0x208441285710a9e)) (q (w 0x15c61c18381070e 0x1a420a8c1510a55 0x1c362e583ff12f6 0x974112825f02a1) (w 0x1c343858281130a 0x1c220a8c16d0a56 0x154c14883930e52 0x140c2818b0446))) (q (q (w 0x14ac386870b02a2 0x2814227415182da 0xa462a58640844b 0x152e4288667123d) (w 0x152c4c2c663123d 0xe1425a89ca8a97 0xc342a585410c82 0x138459f86810d2a)) (q (w 0x1c04148454b81d6 0x34c36680f116ba 0xf9433f84b50d22 0x89c37f874d09ea) (w 0x2cfc165854b0e06 0x4b40958b45016a 0x1c340a880690506 0x5b429584210dc6)))))) (q (q (q (q (q (w 0x5464c4870b061e 0x280a113c0470ae5 0x1542148c26304be 0x10ac2b6454b8a82) (w 0x1141134701884a 0x1d361ff8392844f 0x21442c883b514f1 0x17e43184a0590ba)) (q (w 0x2cce2a0854e94f3 0x113a5b0c19916c1 0xdd21efc3e307be 0x10242aa4b7b869e) (w 0x3343664b7d880a 0x1c941c94b7f8e76 0x1c96392874c9703 0x2e0e2da85b10d41))) (q (q (w 0x23825c2c5f90d5d 0x15ea5c3c1270196 0x17e42c88b89876a 0x2e362a082269717) (w 0xf525c7c5130d65 0x108c3504b9188d2 0x2dca5c9c4eb0a52 0x8ec3494b738b5e)) (q (w 0x25ec3494b958b9a 0x2e6601c8388972f 0x2e562e6894f1729 0x1d5a0a8c4d702a1) (w 0x221c24383b701be 0x2bd25cdc4730952 0x2c140964b9d80ce 0x264a582c06516ba)))) (q (q (q (w 0x221c3ab499380ca 0x2d76239811d022a 0x20443dc8b9d0da9 0xbba5cec0ed1326) (w 0x15cc2ba863d0d3e 0x212c42181cb0756 0x1cd448f86630cce 0x13844c980eb173a)) (q (w 0xf7c09e4b9d8842 0x8ec373874702a6 0x1a438386cd047a 0x4ac15b82b900ce) (w 0x14ac5ce8b7716e2 0x1ee442289930a4a 0x1d5a09ecb291022 0x54e0088017002a))) (q (q (w 0xc3c26b816d0279 0x19c102413d82a2 0x144c5b741518332 0x1b9e3358304847b) (w 0x2ca633185f90b05 0x12925b8c4e110c5 0x2e860758b9f89c2 0x2d0c101832f15fd)) (q (w 0x1b343a3844f00d2 0x14942108993161e 0x129a57fcb530a56 0x1aec3564ba38caa) (w 0x3ac1d28b9e974b 0x25604a80a4973f 0x2963c682ab10b9 0x8963a683ff0449))))) (q (q (q (q (w 0x248434a867f09e9 0x16441da8b28974f 0x20143ff86a3140a 0x9a40e2868d0a7e) (w 0x154c0e18265038e 0x13d2502c1ff159e 0x2bbc57f833b07ca 0x2cfc29585250842)) (q (w 0x1fd4580871087cb 0x2d4c37d83e5067e 0x2e9c1978b3f15de 0xcfe292852b0842) (w 0x1fd440a847310e9 0x9bc2f88b010e1e 0x28140fc8a97067e 0x28fc5a9832f0df6))) (q (q (w 0x24c1d58ba70642 0x1b74396873f0e82 0x113c3a287430e2a 0x2bbc0328069044a) (w 0x2cfc292842102a2 0x2e92049c52b0e1a 0x19ec410866306aa 0x248434a8b43104a)) (q (w 0x1fd219fcb3f09c2 0xf9636586fb038a 0x3f422781c50129 0xf9436f86e10e8a) (w 0xcfc190814d147e 0x11405a819316a6 0x4ac09682050406 0x10840a88aef0126)))) (q (q (q (w 0x14ac3868b3f0a4a 0x7e45ac85708127 0x20942a982ab0d76 0x16fc38883870efe) (w 0x113c5858b670e8a 0x2562218069044a 0x24a0a6c6850d45 0x24e26b813d061e)) (q (w 0x896244841309bd 0x2e6a049c16d0125 0xe2a19fcb8701d6 0x198c19f43e5802e) (w 0x128c1e28488867f 0x1e1c2df82ab0c66 0x2adc06580690d22 0x1aec5ce81270256))) (q (q (w 0x1494270852b0886 0x2a6a27ac66308e6 0x132c27a87fd16ba 0xc8456b433f867e) (w 0x14ac2928921173a 0x174227acb8709ae 0x100c2b8c7370ebe 0x248434884e5048a)) (q (w 0x13d4265852b0a4a 0x2044422867d1726 0xcfe424833f1096 0xcfa27ac76d0be5) (w 0xc3c09e809302da 0x17f40f3857c8127 0x25425b808e827b 0x1c34210806700d2))))))) (q (q (q (q (q (q (w 0x1bfc14183de812b 0x264c57a86cd0e96 0x34c54d89cb0ff2 0x4ac09680eb016a) (w 0x20243da8b53012a 0x14942108699105e 0x135c385852b0e1a 0xa8c55a40959056)) (q (w 0x1aec332834f16ea 0x20243da8afe867f 0x544295870d105e 0x1494270833f0ff2) (w 0x20ac04a883309ae 0x4400a8762812b 0x23a25bc831002e 0x4b409380b900d2))) (q (q (w 0x2dac58280cb0d9a 0xc8440487b5057a 0x264c58786cc811f 0x23c3fc40b982a2) (w 0x173439d81510172 0x1a4427286e30e1a 0x135c292852b1242 0x20243da867d1726)) (q (w 0xc3c04a8835105e 0x23e0b680931056 0x17e425686510af5 0x1a42049c591076a) (w 0x192c35940958b96 0x2ca4049857b14ce 0x24e1da86670bf2 0xb0406f89831545)))) (q (q (q (w 0x47425440b9910e 0xf4a187c66b076e 0xd2455a45f1872a 0xd2454f46dd8d76) (w 0x1b7e35d82a30536 0x24a370c5410aa5 0x100c34840938b22 0xaac0bc83788dc7)) (q (w 0x2ba421385728e17 0x278a38ac1cb0a82 0x17e436f85910bf2 0x11cc586473f8d76) (w 0x16441da83d88e83 0x264e1f984de90eb 0x133e26784d516c9 0x160a502c11d03dd))) (q (q (w 0x545cc45fd8bfa 0x299e26b8524947f 0x2a7e27584e50e6d 0x2a8e27584e50e75) (w 0x2ad642d80171649 0x274a55bc5131049 0x294c52889e704f6 0x11242954a5182f2)) (q (w 0xa8c14d823495af 0x16f4354885a95eb 0x193c1704aff8b72 0x2c2e2658a76960b) (w 0x1e2a586c2eb0c81 0xf92587c85514a2 0x1d6a1f2c3af076e 0x2c9642a8017002a))))) (q (q (q (q (w 0x221a594c3ff0a9d 0x19fc3484b4388e6 0x2d7628884a296b3 0x12a4262839507c9) (w 0x44c0648489123e 0x2d0c23982c101be 0x2dd4476876896eb 0x2dd640184731686)) (q (w 0x16042bd827903d5 0x151e2dd8546970f 0x2e6e1ec802f07a1 0xb7a5cec0df0911) (w 0x72c0ff4acb9596 0xf145ce838a974f 0x2ea65a18473076e 0xf4a5d5c27b0c19))) (q (q (w 0x23b43ad4bad809a 0x2ec625f868a975f 0x154450181f70c39 0x2dd657e8b749767) (w 0x2ed61db811d0949 0x2dd25dbc47b0719 0x1d625bac08f0cba 0x2e42548bb98232)) (q (w 0x2d0c23981f51752 0x7d405c8bae9777 0x1dba5d7cb4308e6 0x12a4089875715be) (w 0x2eec5d788ed1752 0x1adc35f84731686 0x197433b85950cea 0x29725bac08f16ea)))) (q (q (q (w 0x1ad43384a5d86b6 0x19e404746b58cb2 0x2ebe4c7833e9753 0xdd4199898f0db9) (w 0x1afc2d18ba8931f 0x17044d54ba9811e 0x2eca5dec67d1777 0x20d25d9c5410bc2)) (q (w 0x2ea441986b7177a 0x2efe0478b751056 0x20ac5d48bbd1065 0x10d43074ba996ea) (w 0x2efc5d488c49783 0x25bc2fa48c5811e 0x1c04294496f839e 0x2ea602483aa8e03))) (q (q (w 0x2b6c5dfc1d105e5 0x2f0e38186ff0da6 0x2f16211841f0ad9 0xe1c2a747018e02) (w 0x76417f4bc78702 0x2f2e121819e9793 0x1a525c5c6631715 0x1d742e84bcd8c6e)) (q (w 0x2f3e0b68a668ebb 0x168c5e8c6bf0cf1 0x2bc014809097a7 0x114429d4029815a) (w 0x4d25ebc50517ab 0x2b043aa8bd981ba 0xc420c809097b7 0xc605580af049a)))))) (q (q (q (q (q (w 0x1872048c4390781 0x38409d40ab8b82 0xccc4ff424d80fe 0x125a20cc6bd0692) (w 0x19a453f49ff89c2 0x2f7632a8a6a94ff 0x2e5a5efca23005e 0x17e436f4be18b82)) (q (w 0xc5c0a146df8cc2 0x2f96190891a97c7 0x29a2457c109115d 0x1adc47e4a69809e) (w 0x2f9e027813691fb 0x43c2534be98606 0x2fb603c813a97d7 0x23de08788f70951))) (q (q (w 0xe325f7c44b0c41 0x112c2954bf180ea 0x41403c875497e7 0x1e609a813b01fe) (w 0x5cc5fac1050271 0x138459a4bf780de 0x29ec1a4837697f3 0xe42ad81bc97f7)) (q (w 0x4d4026813a97fb 0x2a861cd8aa097ff 0xb84600c9830379 0x9dc33481ee9807) (w 0x301e43782fe980b 0x29da604c3211241 0x270c2be4c0b8b82 0x15142af49c38af6)))) (q (q (q (w 0x2a1e13d8a86981b 0x303e08881170ea9 0x1d52608caa10919 0x2aea609c0e701be) (w 0x2aa615e865f1552 0x79c3028aab14bd 0x305602c81ee9557 0x196c2c485451385)) (q (w 0x30662f386a0982f 0x2cda216c42d085d 0x165433b442f8a82 0x30761c884849837) (w 0x7ba60fc4730909 0x260c5fe4c218aee 0x2c1e0bc8b069847 0x297a612c6b70d59))) (q (q (w 0x1abc3278a871842 0x197c35b86730d5a 0x309e57e89bc9843 0xb82614c3990909) (w 0x110c30f4c119822 0x30b613881ee9857 0xc0a617c11d13f9 0x138c2924c31822e)) (q (w 0x2eb44414c33899a 0x120c26e801508a2 0x14ea5d6c3b709b6 0x6241774c3588ca) (w 0xe0c4c54c37830e 0x19f44124c39870a 0x14dc61ec6bd1877 0x31063608536987f))))) (q (q (q (q (w 0x310e2428037090d 0x2e62622c16d0a55 0x311e17282df0582 0x2022624c16d1371) (w 0x2f41bf4c4b9872 0xe141588640989b 0x18043574c4f870e 0x31360718c4c98a3)) (q (w 0x121a629c92f1049 0x315626084c7189a 0x177c2fc856d1029 0x190433e88250d52) (w 0xe141c18b391042 0xdc0744c57870e 0x131c2438485017a 0x198c44f4c598982))) (q (q (w 0x31541658c58913f 0x19f444f882498ab 0x131c58a8486913f 0x315662a87df0982) (w 0x19025e3c5c1178d 0x2143bf4c598cfa 0xe141c189c898b7 0x317e1d8857a98bb)) (q (w 0x1aa2630c5531021 0x24ba631c6610bf2 0x21fa632c3850706 0x110c29a487f88e6) (w 0x31a63338b8898cf 0x31ae1c283830935 0x1aba636c2070af9 0x31c62ff8c6f8a06)))) (q (q (q (w 0x31ce00b801106fd 0x1ae447f4c7588ae 0x31de0ba813491ff 0x317409a4c798182) (w 0x290263dcc4d02ea 0x5d463d88090212 0x31366268c7906fe 0x255263cc6670951)) (q (w 0x122263dc3870702 0x9540dc4c7d8732 0x32061cc87ca98ff 0x4ea641c2a711bd) (w 0x22409b4c8582ea 0x5d403f813a990f 0x22b633388ac9913 0x322e1c383831621))) (q (q (w 0x31d261fc4ff187d 0x2a842444c7588c2 0x6b41bf80c7191b 0x63463081b70366) (w 0xb92630c3870702 0x169c10c4c8f97c6 0x20843e481c3054e 0xe0c59c8c8b152e)) (q (w 0x22b440a4c919022 0x2a5c40a4c919922 0x3046488c4a9927 0xb8a060cc8f018e) (w 0x31f432a847b17c6 0x1fd462a8c610182 0x1aba060cc4d0f2e 0x30462540c78a0e))))))))) (q (q (q (q (q (q (q (q (w 0x2c543fa8c4d0f2e 0x17fc28a86ae8183 0x315619689108a2b 0x1fd462689b50f2d) (w 0x2022060c0c10fbe 0xac44454c4d9316 0x31862a289269117 0x129a647c3990ac9)) (q (w 0x20c0984c918cba 0x16544eb4c9582e6 0x3266632880c992f 0x104e24384130911) (w 0x1f22112c225090d 0x327640a8c9b9916 0x31d264fc5df0ad9 0x1b0433c4c759036))) (q (q (w 0x163e2c786709943 0x20224ebc58913ad 0x13742464ca3876a 0x329e59c8820994b) (w 0x128a0bdc17b0a75 0x16c2534ca988e6 0x19744764cab8946 0x1292656c0c108e6)) (q (w 0x1a342a743bd877a 0x32be02c84a88d1b 0x20844e085891671 0x203235ac5950d6a) (w 0x325c4128c650d82 0x1ad665688090d6a 0x27063548bab0d59 0x20825d5c5a31941)))) (q (q (q (w 0xe1c1c18bab163e 0x2eae07a82f0963f 0x1ad440a8b1f1019 0x167c2d18ca6963f) (w 0x2c7c41286590ce2 0x1572338c80d0d82 0xaa43184b1f8732 0x314c32c88b28553)) (q (w 0x1f2a629c3850706 0xb3c168818d0196 0x19c46298c9a8f97 0x32b440486b5102a) (w 0x3ac44746718fea 0x1e5c03a8c6b0d6b 0x314e3fa80c11872 0x121c2658bf90a49))) (q (q (w 0x12ac3624c9b88e6 0x2052656c5190c26 0x46417488ad0ae6 0x2094239867d0c82) (w 0xe0c65688210d76 0x218a656c387070a 0x12ac4124cb197f2 0x20240608cad1962)) (q (w 0x12ae33887f518a6 0x1f7a338c0e518ed 0x4cc06580e518aa 0x1d40ba8c53820a) (w 0x131c2608486995b 0x132c0b48524898f 0x1fd465680c09963 0x32ce40d8a50995b))))) (q (q (q (q (w 0x169c483805d07b1 0x14a4221844b1042 0x1dc659877f02e2 0x32d661c88c49967) (w 0x132c61c8c1f1011 0x32d41cc816d0a4a 0x1222659ccb30f92 0x144459a4cb581d2)) (q (w 0x3a42638b4e996f 0x11cc40d8cb5072a 0x1e5c6598c391012 0x12925a7c013001a) (w 0x5b41db8c9b1332 0x1e5c5a78c4b09c2 0x326e1578656969f 0x1fd42558cad169d))) (q (q (w 0x27fc29b44ab8182 0x31f25a7c3850706 0x140459a4cad8196 0x32d663588089967) (w 0x314a262c4c51201 0x312a480c0750302 0x116c29a4c4b9966 0x2404625879698a7)) (q (w 0x1fd406084ab101a 0x11dc028838c8183 0x30a4493802d07a2 0x12ae23288130732) (w 0x31d2480c6c30a79 0xe642464c4b802a 0x30a265cc0e518eb 0x3272255c4ab0ca2)))) (q (q (q (w 0x12ac65dc5870b3a 0x5dc48044ab8fea 0xb0423d80c8997b 0x1e5a65fc10301b6) (w 0xe141c1898b02ee 0x8d2660c4651202 0xa7c14b86d10612 0x9a40cf862d0dd2)) (q (w 0x15cc2df82430bbe 0x169c2a9854f0ada 0x21d440a8c8b0f92 0x206c1c18cc11012) (w 0xe0400388190f62 0x1e23282cb070e 0xdfc58a8477090d 0x1c017807710eb))) (q (q (w 0x33063fa84ab1022 0x2024661c4731159 0x1e5c095898b01d6 0x1f246458cbd102a) (w 0xe0c00380611982 0x5a42558811070a 0x1e3fa84651202 0xf443cb898b1945)) (q (w 0x322c40a859102ee 0x11941c283830f92 0x1dc04088748957 0x1c25585a707b6) (w 0x1e3fa84651202 0x312a255c01518e5 0x21d620684571036 0x125c4048a350955)))))) (q (q (q (q (q (w 0x137443a853b09c2 0xe0c0be86c309b6 0x1e00383851036 0x14ea255c81b0955) (w 0x168464e48758a0a 0x114458c49018b16 0x136c26e83990956 0x176a51ac0751972)) (q (w 0x6dc01d856304b6 0x29ac3288477071a 0x32e426e839901ca 0x31f258cc007146a) (w 0xdfc06d8c4b88ee 0x28d651a8b1900fe 0x121258cc5450ac1 0x2c546268473175a))) (q (q (w 0x2eb61c2881b0706 0x137432889011275 0xe645d6848d18fa 0x1fd440d8a350f2e) (w 0x141429a4a35800e 0x1c51a8ca6975b 0x13e434384c8800f 0x10cc21a86ae946b)) (q (w 0x28d623a8a34886b 0x6045a78c3f1011 0xcb416880d50f2e 0x30f46278c3b0562) (w 0x1fd400387df189e 0x20846408b38969f 0x5dc228853b0d72 0x3540c685030f2e)))) (q (q (q (w 0xb4416788250196 0x1374255832d0cfa 0xac46278b4f09b6 0x1e00387df0fea) (w 0x12ae1c3838518b1 0x14ea205c40b0a79 0xe0c2b64b4f8302 0x141c0bd4c3b870e)) (q (w 0x30f612c85da82f7 0x19da61fc0dd06fd 0x178461d45978b2e 0x30fe0718c3e9877) (w 0x205a2d4c5a91579 0x114c31848178112 0x19ec270889e989b 0x135c0b686950a4a))) (q (q (w 0x1c4068c391012 0x1a1c112489f8fea 0x31ce1aa86ad18b3 0x135c29284e108e6) (w 0x2024412866302da 0x1fd4003880d1872 0x12b402b81669917 0x32c58a812701d6)) (q (w 0x14943ef84e11916 0x227c26b832d02da 0x209433184730182 0x1c4068c391012) (w 0x299c40641678fea 0x2034270816d000e 0x5b44064c8b800e 0xc8416f4c9d800e))))) (q (q (q (q (w 0xe1432082af113e 0x19f462787df070e 0x1f2244fc7f502ce 0x18a41538cbb16ea) (w 0x177c22185bf0c5e 0x135c558852b0d22 0x227c065812705d6 0x313c32087df193a)) (q (w 0xe1c1c281670cfa 0x1c4068c391012 0x2d0c1bf41678fea 0xabc59a8b1515e2) (w 0x322c62786410fbe 0x59c35d88250cfa 0xe1461c880908e6 0x59e3fa80c1070e))) (q (q (w 0x14aa175c0cb1221 0x227e0b6812d122e 0x31f424280cb0996 0x2404404839908e6) (w 0x1c40687f51872 0x59e0b388211672 0x245e086810306fd 0x2a5c2b6819b12dd)) (q (w 0x12ac32085530d02 0x1ec41c283e10706 0x2f1c1c383811032 0x315a1f0c7f50562) (w 0x19ec15884e10d76 0xf8440a86610a92 0x19f44128bc71042 0x20221f0c7f5189e)))) (q (q (q (w 0xf84255c49710fe 0x59c3cb83850706 0x1fd4627867d104a 0xe141c184aa9033) (w 0x2472255c1670f2e 0x198c253891701c6 0x13845d2491d88e6 0x191c65682d092df)) (q (w 0x12ac1aa896f065a 0x19f4412867b0562 0x206440887f5189e 0x14ac225877e8957) (w 0xd540b0816902e6 0x24744048c6b01d6 0x1c40680c109c2 0x19f441281670f2e))) (q (q (w 0xf6a3bfc7f5189e 0x148c221844b18b6 0x208448083990efe 0x203440c88110956) (w 0x132c0b38797000e 0x39463e44ab8fea 0x1e5c08481328eff 0x1d41bf481982ce)) (q (w 0x29c440c802f1203 0x14944048169197e 0x3041c28383092e 0x1e5c0728007101a) (w 0x22e41bf402f82ce 0x11cc65f8887122e 0x13840b387970182 0x5d43cb4819805e))))))) (q (q (q (q (q (q (w 0xd540b0416782ce 0x31ac41280eb02ce 0xe0c40c8809125e 0x1c40680c1070a) (w 0x1f7c017c02f09c2 0xba060c4cb0956 0x1e003880d09ae 0xbe23980c1090d)) (q (w 0x1f7c0b3c0cb18a9 0x125a255c7f5000e 0x2044017880907c2 0x12341c283830732) (w 0x1c3ef84ab0182 0xbe07288e0800f 0x129a060c399183d 0x38c09b43e188f2))) (q (q (w 0xcb44908ab68957 0x129c3ef84850996 0x43c335847314e2 0xb41bf47f5800e) (w 0x194c162804f0ac2 0x2066003830105fa 0x19442b08c7f0ab9 0x245e23283da9173)) (q (w 0x158448ec0cb12b9 0x20641578653026e 0x2094332835f114e 0xe0c24d892f01d6) (w 0x1fd44048007070a 0x13a455c88249033 0x1f7c24b895d800e 0x20241c283831032)))) (q (q (q (w 0x223240cc80d0fea 0x20643fa880918ba 0x290406e890092df 0x25bc40c8181026a) (w 0x40403f837e9033 0x1c4b78819009a 0x24060f0821c9033 0x4e24b7c0dd1895)) (q (w 0x2bc60858ab780ea 0x209258ac10b17d1 0x70c2f082fd069e 0xe1c1c185730ada) (w 0xe0c4e48815000e 0x162c3fa8809070a 0x206640c859b1042 0x2726075810f1969))) (q (q (w 0x17d25bac66b060d 0x7846494ba584d2 0x31ec45087c90386 0x20944ae80eb0fbe) (w 0xe0c49784970936 0x20644088007070a 0x20942fc893e92bb 0x1c33484e109d2)) (q (w 0xe141c18815092e 0x70c450493f9042 0x126c54b882501d6 0x1c1c28383125e) (w 0x31ec3e44385927e 0x25744ee8808927f 0x4e46588484978f 0x13845e38c3f00a2))))) (q (q (q (q (w 0x19ac23984a70952 0x25744048007021e 0x2044044893e92bb 0x1954180493f9032) (w 0x203449f888c978f 0x1fd44048c5d12ba 0x24fe0f083028feb 0x1f7c15e8ad11451)) (q (w 0xe0440c88110fea 0x23da3fac007070e 0x2066335804f00a2 0x2ce43fac3990fe9) (w 0x2576335891e91ef 0xe14292880909c2 0x135c0b488f7000e 0x30fa1c2c181101a))) (q (q (w 0xe1409a813900ea 0xe143fa8810870b 0xb821c2c0071392 0x4e23fac1ad01b6) (w 0x205c09b48f78112 0x272627f86a8902f 0x26b2129c2530371 0x6b44a94ad18cca)) (q (w 0x307e0bc80b097d3 0x30fe2cc80810439 0xbca62bc07b07a5 0xefc5db4c5b90f2) (w 0x2ede33384a5094e 0x31760d682bf05b9 0x87a45ec2931179 0xbfa14bc1dd052e)))) (q (q (q (w 0x1441e04c7f8cd2 0x322e1e883db0876 0xf9a649c6610af5 0x255a64ec4090962) (w 0x19842c149578cd2 0xcec4684ca38bf2 0xe40dc4ca78672 0x32c62a28822995b)) (q (w 0x1dc254ec4551539 0x1e940088015002e 0x11dc06f86d6996b 0x114422d80149977) (w 0x3d443c82f0997b 0x21540088b24997f 0x8c36a8c9c964b 0xb3c34a82d10d26))) (q (q (w 0x331608382fc9983 0x202c16849cd939a 0x331e19586949017 0x158a664c0e11305) (w 0x16346584ccb8bb2 0x22d626e88b49963 0x1bb407c8b230341 0x333638186ff0da6)) (q (w 0x1832667c2430d2d 0xb3a13ec27d087e 0x29f221fc32b199e 0x12424d4a7d8c9e) (w 0xeb2667c0f905e6 0xb043a74cd1883e 0x33562e0855099a7 0x1efc15e89d505fd)))))) (q (q (q (q (q (w 0x168c33b49d58cd2 0x335e0c38a1f0f82 0x1d3a66cc3a50939 0x260466dc2df0176) (w 0x337e08b874e99bb 0x260415e82df0176 0x338e06f874e99c3 0x339605d80e70e9d)) (q (w 0x1e3a673c1110e9d 0x5545404ce9820e 0x335c3e186b71842 0x16417c865f0f72) (w 0x274c0f387bb04e2 0x6dc6734a818f7e 0x254c02c81f51502 0x16466e805919ca))) (q (q (w 0xd3417f4953857a 0x254e32f82bd12a6 0x274c540c34b1791 0x1efc4a987ab19c2) (w 0x2aea4a9c65f057a 0x2cba4a9c953069a 0x12a255dc7b90b82 0x28843dd4bc9821e)) (q (w 0x166c2c587c11443 0x2482610c18b030e 0x33762458cd78996 0x17b4387846d0755) (w 0x1cb43dd856f0ae6 0xe4c3e087230b22 0x2cbc2a985cb0b82 0x61c61086410f72)))) (q (q (q (w 0x61400480050312 0x19f43de87b10316 0x30860738abe8e5b 0x260c105835905fd) (w 0x199415e87bf05c2 0x1d3c0ef8c3099cb 0x199415e8ce501be 0x30c2673c72d0f86)) (q (w 0x1644534c318cca 0x195a618c2bd1862 0x122c2ab84cb1246 0x260c1908bfd037a) (w 0x37c23b82df05c2 0x199415e8c310e9e 0x155e673872d0f86 0x2a1c2d586bb0d55))) (q (q (w 0x19944a9894713aa 0x260c1ac8a8519ca 0x22243df82bd01ce 0x155e2ab872d0f86) (w 0x336a396c6bb131d 0x25343a648899596 0x248e1468aee8e9b 0x29724a3c0e50f1d)) (q (w 0x4043a7494d8cd2 0xaf440b49538216 0x2afa40bc0e517d2 0xaf440b895301c2) (w 0x254e610874e902f 0xaf418181df01be 0x6ac015821c931f 0x155c17c89d599be))))) (q (q (q (q (w 0x170456742f98176 0xbfc02c895294bb 0xaf44c780bb05f2 0x2ec17d89d485f3) (w 0x14a217dc2f90aae 0x1edc274898f82e2 0x110c23484650eee 0x17843e082a70c5a)) (q (w 0x2cbc2b785bf0bbe 0x155c0d6818b030e 0x19943e188170f1e 0x19a43dd866b0f6a) (w 0xd2c47742f985f2 0xbe416e89d3102f 0xbe617d82bd0f7e 0x122a17dc35b05f9))) (q (q (w 0x1904265846b14c2 0x6140c4867d1242 0xaf416f83210316 0xbe617c8be90f72) (w 0x229c088811712a5 0xbe615e82f90f86 0x122a4a9c2bd1841 0x275649084cb1542)) (q (w 0x29862ef8a550eed 0x275619082f913a9 0xb8416f86470452 0x2afe33287c3057a) (w 0x336e35984e10931 0x2a2655f8ce91511 0x1f0250ac1e71429 0x5b434b872d0c2e)))) (q (q (q (w 0x1efc52b87b709ae 0x11ac320472d8502 0x1cb43e1867d13aa 0x62416f82e10642) (w 0x1ddc57782bd0452 0x15bc0c2820100d2 0x2a2417c87ab0316 0x1cb613a8187157e)) (q (w 0x1eea4eaca8714a9 0x1ddc4ea81e70e5a 0x2bbc100828100d2 0x1eac15e8185030e) (w 0x1cb655f8a8905f2 0x29824eac2bd1299 0x2bbc2b780690502 0x62c0c380eb0252))) (q (q (w 0x27543dd872d0196 0x251c17d82f90f56 0x39c67149478e5a 0x1cb6396894703ca) (w 0x1efc4e980e516d5 0x274c67049478e5a 0x12624eac72d0f7e 0x154c3dc48b19162)) (q (w 0x6141ed83910732 0x133a52ac4670316 0x1c04294852513d6 0xdcc33481690f76) (w 0x62c3528337060a 0x2bbc14087bd0f62 0x8044a3878f00d2 0xbe43d58185030e)))))))) (q (q (q (q (q (q (q (w 0x1f0c39687bf13a6 0x1edc274867d1536 0x275454d87c314aa 0x1a43bb80610aae) (w 0x61c10089470f1e 0x133e17c87ab030a 0x22224eaca0505fd 0x8d41a28305023a)) (q (w 0x1efc4e989750366 0x1cb6335872d057a 0x1edc1c8846707b5 0x1cb43dc88c50aa6) (w 0x1a43bb84cf0f6a 0x80403089470f1e 0x155c0c58185030e 0x4b217cc2f90f56))) (q (q (w 0x168c3e044cf80d2 0x62c0c3856f0bc2 0x19e432d87c30f76 0x1cb632a82e08aaf) (w 0x251e0c4818705e5 0x4400a80170e9d 0x295619b8c36940b 0x1ebc0c481871341)) (q (w 0x11cc63e49a185f2 0x29862a28b8894af 0x1aba544c1a50431 0x2e262ef8abf89c2) (w 0x129a66fccd50f71 0x1adc4694ce18c9a 0x142c2888a0499c7 0x16245104a058f7e)))) (q (q (q (w 0x1f0c0c581871576 0x1afc3e0867719c6 0x155a2c4c65d0cea 0x155e36086750cb2) (w 0x168c2cf8cdf0f81 0x802510c18b030a 0x13a44f54cdf80c2 0x1f0c3dd8ce38cfa)) (q (w 0x1a82672c6590cb6 0x19ca673c67d09d2 0x339c339c7c30d6e 0x155c3db8ce51442) (w 0x19ca674c5890f6a 0x1edc6728a210bc2 0x33a42c487b50aae 0x1eec60b8aba8aaf))) (q (q (w 0x155e67485df0aae 0x28842ab8bd10f81 0x162628989848aaf 0x3940178413168d) (w 0x199c1da84a30a32 0x11cc33388af0f6e 0xb745318cd28ce7 0x8840f181dd13a6)) (q (w 0x17f2457c7bf0432 0x30dc3d745fd83ba 0x3ac256498585f2 0x138432082f308d6) (w 0x5f43db84d70a4a 0x261419b837302d2 0x61c2fc87c30cfa 0x1ebc333818b0312))))) (q (q (q (q (w 0x330a3e1c3b505f2 0x1f0c2bd86531112 0xa9c48185fd13a6 0x16641da86670f7e) (w 0xe5c14e85da8bfb 0x6b42af8561115e 0x17f43e08abb0a8a 0x144c5e045fd8b32)) (q (w 0x1ddc0bc80af02ca 0x2bbc49183370502 0x1645348055186e 0x16042bd8b8704f2) (w 0x1f0455d85450b16 0xed417c87af0cce 0x330a3e0c5fd0f56 0x199c2c08b8700b2))) (q (q (w 0x16442fe83b505f2 0x1845a247c38f82 0x151404787b7154a 0x17f43d587c10f86) (w 0x123c339878f076a 0x3944e7408f8aae 0x19c43c745578302 0x61c17980eb01ea)) (q (w 0x1ed417c87af0312 0x11dc05c408f811e 0x17f61988c5c8173 0x23a2338c16b0259) (w 0x1dc040874f01be 0x22f40d685a10442 0x1dda339c7bf0bfa 0xa04034837302f2)))) (q (q (q (w 0x28123a7caef168a 0x59405480af0822 0x1a43bb81790132 0x2bbc5a2828100c2) (w 0x251c3a780eb13a6 0x1ebc4d087b50f7e 0x104633987ab05f2 0x3ac3a7c0e511f5)) (q (w 0x1ebc4a38b4500c2 0x19ce33987ab05f2 0x19cc3c78a550821 0x1cba17cc2f90f5e) (w 0x172c21383ab1702 0x2cbc2a9856f0ae6 0x6140048005030e 0xbe43dc89a10316))) (q (q (w 0x2892002c08f0f76 0x2fec53d89d30692 0x19fc49885f48013 0x1ef43d882230cfa) (w 0x109c59785c10b96 0x1ee40c585730ade 0x61c04787bb05f2 0x19042358a6a811f)) (q (w 0x1e3c2a98391011e 0x62417c87b9000a 0x24a2002c18b030a 0x62400287ad030a) (w 0x23e0b88524800b 0x122a0c2c1230939 0x17fc62641878732 0x62e207855c8313)))))) (q (q (q (q (q (w 0xbfa111c0f518b5 0x32c4ec42f98586 0x107c31b892e8823 0x19a450a45ff9726) (w 0x127451d88b08ce7 0xbf417f80eb0ca6 0x4ea3bbc4e90cd2 0x132c621478f80fa)) (q (w 0xe161c287968f57 0x1ce22a1c3870a85 0xe1c1fd4739870e 0xfee61c8384870f) (w 0x1b6a3cbc4731921 0x196c4e146db8556 0x1ebe32c8c248f5b 0xa5a3d8c66b185d))) (q (q (w 0x16bc64e42978b26 0x1ede00688268f6b 0x25239fc6610e7d 0x1aec00440958802) (w 0x1ee63348aaa8013 0x264a3ddc2391729 0x260c60847bd87d2 0x15fc32285828f7f)) (q (w 0x160e16087f48aff 0x1cfa3dbc0770f6d 0xd743dc473f87de 0x1c36200870c86bb) (w 0x230a3dcc0bb13f1 0x15044aa47c1832e 0x140698b1c8f87 0x209e00b8a3e8feb)))) (q (q (q (w 0xc2c05a82271271 0x7fc16982cf04c2 0x72c158893505e6 0x8ec1674889800a) (w 0x72c158888903fe 0x222400e82d29113 0x80417380070562 0x65c2a081cb115f)) (q (w 0xe4a474cae90b62 0x248e39d89038e4e 0xb4a497c3870c81 0x1941004939833a) (w 0x72c1794947839a 0x26163a4875e92ab 0x19245358c231451 0x264e07286750c8e))) (q (q (w 0x126a4d0c4670a79 0x2f0a4e1c46f01de 0xbcc17881cf0616 0x1b5457b49d9800a) (w 0x18dc236846f0d42 0xc3417749f9800a 0x25e42b74a058616 0x98e131826112f3)) (q (w 0x54a50ac0f50251 0x199432b4153908e 0x4ac05a8b689443 0x1262512c005025a) (w 0x77c10e4a3b81de 0x1b0c4204a3f80e6 0x1c443a884f294ab 0x1d4646c848689e7))))) (q (q (q (q (w 0x2a9607b82b905e5 0x2fb2555c2390345 0x36c09a4abb81c2 0x30045144aef8206) (w 0x60409d4af781ca 0x2cbe0b7852a963b 0x2d166108655110d 0xfac1fb83891351)) (q (w 0x2d1e26b86969353 0x85a5c0c5c10a95 0x253c51c4b8783b6 0x5d44e7494f8b82) (w 0x85610a8c84972b 0x8461b582110275 0x3941088089043d 0x22f45c382348423))) (q (q (w 0x8944d483f900e6 0xccc19886550582 0x2d1407282e505c2 0x3941048c849353) (w 0x5d45ff42099352 0xb042448389170f 0x2d1407282df0caa 0x2d1410a8210968b)) (q (w 0x82607289a90412 0x27c2108cbcd0931 0x85633085850b72 0x5400880170031) (w 0x9a430f49a98f12 0x18dc60c49f184be 0x28061aa8a00968b 0x2f0602c805d0949)))) (q (q (q (w 0x2f4602680510949 0x3c2808113176d 0x101c2e288d097db 0x2fee00285530aa2) (w 0x27de33383b513ed 0x1a82600c39b18ad 0x1a8a341c68309da 0x1cd41d64c1190e6)) (q (w 0x13b427788d0982f 0x19442454c23800a 0x14a42008524984b 0x28460028a10985f) (w 0x2b4a407c005101d 0x1449b4ad3800a 0x1b1e00286c6926f 0x1b52365c0050d95))) (q (q (w 0x1436646d5800a 0x1b4e00286d28d9b 0x1c12381c0050e05 0x1437f4705800a) (w 0x1b4600286d08dff 0x2a37dc0050df5 0x14468400b800a 0x1bf600286fc91a3)) (q (w 0x2da2383c0050e0d 0x145bf4b69800a 0x1c6e002871a96ff 0x2f0a56dc00515b5) (w 0x146534bc3800a 0x202e002880a986f 0x333261cc0051981 0x1bdc0ea4005800a))))))) (q (q (q (q (q (q (w 0x31844164c4d8da6 0x162c5304c579056 0x3176366876694c3 0x15140f0858d0af9) (w 0x8a41cc81c098c3 0x954124862c990b 0x1b6636386d89923 0x1b4c377406d80da)) (q (w 0x74a653c1a1193b 0x2142660c6ff0dea 0x1dca666c6590cb6 0x20f400b8011002a) (w 0x339636a83e699a7 0xb7453182c10ee1 0xbcc31e856e94c7 0x33ae2d3862a99d3))) (q (q (w 0x33b60e7833b1269 0x11ec3358115094d 0x33c60cb82d299df 0x1a0433f85cb11a1) (w 0xc02679c6950d2e 0x33d632a8647021e 0xb3c1688023194d 0x19f416887f2994f)) (q (w 0x186a67bc6950c72 0x33e62f386a10842 0x160207dc6cb01f5 0x33ee33381e3077e) (w 0x33f627384e30e75 0xc044adc1d912b5 0x25ca67fc65f05fa 0x2a124adc2fd12b6)))) (q (q (q (w 0x19a449f4d0181c2 0xe6c071848c927f 0x123401583d29a07 0x19f44384d058736) (w 0x341e1588baa90e3 0x16dc2dc84650c51 0x31863348c609a13 0x16ec2db858b163d)) (q (w 0x343627488629a17 0x343e19b835510b6 0x34463c482ab10a9 0xac417880eb1985) (w 0x343c25b834d1006 0xfbc1fa8cd3066e 0x59c09a4d0f87f2 0x341c17887a501d6))) (q (q (w 0xcdc1a688030562 0x8cc5f682c89a27 0x216c5b884a69a2b 0x195c68a834f05ee) (w 0x344c25b866708e6 0xfe41fa83ef0b7a 0x343c16583370b76 0x19a456142f786d2)) (q (w 0xabc5d588029587 0x157a5b8c2dd12ea 0x311c5ee4bab8b1a 0x343e0728bff05be) (w 0x16ec2dc821318d9 0x15f402e857a8427 0x2e641098bfd18db 0x192432a82c10912))))) (q (q (q (q (w 0x16e411682e505be 0x16e46364b998b76 0xcdc4654c6d8b76 0xefc5b888309197) (w 0x2dc4465858496e3 0x16e432482af05b2 0x6f216cc3370b76 0x8b41098c6d0b16)) (q (w 0x1e2415281bc8427 0x3d4093816b1a16 0xb7410986671062 0x343c65a822d05b2) (w 0xfbc1fa83f906d2 0x37c07387210196 0xbdc3f683631732 0x7a450585848427))) (q (q (w 0x84c40182bd0cd2 0x2e6407380df0e42 0x1fb41b185bb0b72 0x1cc41d6421385ee) (w 0x192456542d98e76 0x232e0e582ee85ef 0xd8e1b183691a1d 0x54a465c2b11195)) (q (w 0xd344014a0b832e 0x200a5b8c3371196 0x3ac0858d1390f6 0x2dc43eb80730272) (w 0x84c4268369066e 0x26c25b8c3630fda 0xbc407581350196 0x4045ec49b18562)))) (q (q (q (w 0xcdc4d8880317b3 0x1c841b187ed06d2 0x2ec09d49b196e2 0x4143904b718272) (w 0x40408587209a2b 0x3ac1a68d129a2f 0xda419b89b11482 0x282a1b1c3630fda)) (q (w 0xfbc15782d30abe 0x16ec2db83f907ea 0x26c62af884686d3 0x3442505ca110d45) (w 0x2ac410185e100d2 0xd54401885b0396 0x32d419b8281069a 0xfbc1fa83f906c6))) (q (q (w 0xa9c3eb8213109a 0x213419b887110aa 0x84e1aa885b0426 0xd8e2dd85b7163d) (w 0x1572688c1cb0405 0x16ec2db8d138b36 0xbfc4014d198732 0x1c8268dc1c30396)) (q (w 0x34765b88139021a 0x63468fc3990ac5 0x16ec2db81ff1a43 0x1c82692c7d71a47) (w 0x6e45b580bb022e 0x72c40182fd045a 0x1132693c1c30fae 0x13bc2018b6396c6)))))) (q (q (q (q (q (w 0x22c430f868309d2 0x206c2d685e11522 0x297c15789289a53 0xbf40758d2910b6) (w 0x6dc3f6811b1062 0x200c17e80a31a4e 0x158c0e187d70396 0x16ec2db81f90732)) (q (w 0x812494c7d710aa 0xa0469289291a42 0xab410985bb0b6e 0x211c68c8231045a) (w 0x281a494c36d0fae 0x5e41bb4d218cba 0x347a692c9210642 0x200a68fc5bb0b6e))) (q (q (w 0x1aac3328ba7974e 0x3492693c5b90b7a 0x1784350861f0a36 0x110c29d4d258cfa) (w 0x60c350861f09c2 0x334a695c67d10aa 0x216c2f08d2b1a4a 0xa0468f818d1a4e)) (q (w 0x84c1fc83f507de 0x2154118822d055a 0x24a43eb88471a32 0x34662e488d09253) (w 0x19e2692c1cb12d1 0x19643554d278b3e 0x28a43f64d2b8d6e 0xa040ff818d032e)))) (q (q (q (w 0x34be06e87209a5b 0x72c1118d2d0f49 0x199427088311006 0x1aac35786490cc6) (w 0x16f42dc82130fae 0xb743f64d319252 0x72c0ff818d032e 0x34ce32486651006)) (q (w 0xbfa69ac1cb0445 0xaf469bc11703de 0x32d469a88031536 0x13842b3823101ca) (w 0xfbc1fa8d330d66 0x1fb4172828107f2 0x152c0c6836d032e 0x16e410985c10fae))) (q (q (w 0x1aec42a89290b7a 0xaf44ea4d399a62 0xe941ec49d59536 0x72c101857300c2) (w 0x34e425b89d51006 0x18840cb84430fda 0x16ac2a082310a96 0x21542e085490ace)) (q (w 0xfbc1fa8d330d76 0x34ac698836d07f2 0x24a42de85b90426 0x7ba4eac2810fae) (w 0x344440182fd1032 0x1f5c2b3823100c2 0x4241098281111e 0x34ae0678b689033))))) (q (q (q (q (w 0xaac68d85ab06d2 0x1a440187890cd6 0x8140ff8889080e 0x65c0a889470aa2) (w 0x23143f681bb0f86 0x8b41408819196a 0x159c109881b0b5a 0x12dc3eb85410a92)) (q (w 0x19b41f783f507f2 0xe9459041bb9252 0x119c42a85ab07b2 0x18403487890556) (w 0x24a42a487d70ace 0x346a1b4c9d510b6 0x200a40cc66b057a 0x65c3f688191a22))) (q (q (w 0xda2444c2050406 0x1f043f643698cda 0x43c06580e11006 0x60409c813b1a3a) (w 0x1f5c03083690f4a 0x6ec41e88891252 0x12dc3eb82130502 0x24a41f783f507f2)) (q (w 0xda60e5893c8377 0x222617f8c150601 0x72c401811b05f9 0xa040cb81ff0386) (w 0x12dc3eb89290426 0x30561f783f507f2 0x20660e588191005 0x234c35f8a1f10a9)))) (q (q (q (w 0xfd41fc84b71032 0x30543f6481987de 0x24a43eb82131032 0x6ec42b89d510b6) (w 0x20664c986788377 0x72c42bc0690405 0xaf469b83049327 0x346e17b81bc982b)) (q (w 0x3452698c69f05e9 0x5d409c8b71049a 0x264c3d28d1100c2 0x2b7c42a82ab1352) (w 0xfe41fa83ef0502 0x200c4ea885b1252 0x221c57b49938fae 0x1eae3d5892095bf))) (q (q (w 0x345632382f70642 0x135c42a88c11079 0x19f44908a390996 0xb74190836d06d6) (w 0xaf460a8d15037a 0x84c118822d1326 0x216c49485490ace 0x34a442a499393aa)) (q (w 0xa0403487890556 0x6ec4ea885b0fae 0x6ec08387a48377 0x8140e182fd01d6) (w 0x65c109828103fe 0x264c3f687d71252 0x1fc0718b1c8377 0x65c0dd8ba693ab)))))))))) (q (q (q (q (w 0x24a414089930fda 0x1af406341bb8fae 0x1704310844b107a 0x32c4e749298b72) (w 0xa0449449939222 0xfe41fa82a51352 0x6ec153885507de 0x16841b149298426)) (q (w 0x2e3a5d3c8471353 0x16e42de8b8f8cc6 0x24a45d381ba9a2b 0x2a442e08ba69253) (w 0x11cc33586569a53 0x34ce15e85bb0b7a 0x216a2abc5570411 0xa9c42a89291a52))) (q (q (w 0x14ea0ddc2810376 0xbc40be869f1856 0x262c24e863f09c2 0x1984355492981ea) (w 0xa9405089589857 0x84c1fa823103d6 0x15402c81649a53 0x316c270817d1a52)) (q (w 0x24a41d2857f0386 0x20c4140880301ea 0x30ac42d85bb18d2 0x16e410981bb109a) (w 0x32d468488550b7a 0x34de1f783f507f2 0x342c1c88b3702a5 0x80c31d806107b6)))) (q (w 0x60c29d84e1092e 0xe943eb82ad08ce 0x15f42bd81c303c2 0x342442a8d370cd2) (w 0x20c4118822d0502 0x21342dc85bb18d2 0xfbc1fa83f90376 0x1a13))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,1148550411835580576),(5,25994340335139282386731012),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(20,62871669684270893737582734),(23,120960708944025),(24,66800826099900788803485832),(54,19948751844240868136501252),(60,6198826668829361446952),(71,436900847075663889),(72,1035950524204638342),(73,9408924972110560551080),(74,67076987953229),(82,1144011620587798544),(85,62129789771824),(92,12148080787),(96,15369732311),(99,1153061708313141438),(125,19949268380100378662846468),(158,74357830281905344559374511),(166,69826370846779),(168,454889953395154949),(169,1026940575633997924),(179,9999671349),(189,1153061707440586897),(194,3468379737510098706453),(195,125908847050900),(196,9445881516150992003248),(197,8560320698774741164228),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(221,15772033127),(233,10846928735012546469894),(234,10847144907794660253702),(235,10847144912193109417990),(260,123157450399897),(264,423388948346667030),(265,15772147889),(266,77077544414117043620905126),(273,423386197419933721),(274,123159933763732),(275,56631425687559),(286,17114521783),(294,99516540985477),(297,810740302977540228),(305,463901001477644326),(307,30239925592079),(309,14765629588),(318,131957436235919),(328,56631627227183),(331,1085494515534733448),(336,128655344148625),(340,77380144857964063808102545),(349,14905230450026009223186),(355,9408947487359112798355),(364,262474119257666047147430658054),(373,81917643251765),(379,135802303979653),(380,1107989974488637606),(381,100617059352726),(382,104465886920854),(386,1107989974220185750),(391,118211594346631),(397,1108009767241474203),(398,67077793030189),(415,1148550411030290613),(417,12818825270),(419,15705039020),(420,140203437580460),(428,1148546560659218604),(430,1153061707843035311),(433,15772483813),(436,3800484172986658979881),(447,80273342496835),(450,548888),(451,224307217989731),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(457,178125984538628),(469,1468220762757849094),(470,1468229558850871302),(478,999917328668999815),(480,1035945575865442438),(495,1513271053555212304),(496,1108007568822427798),(498,8634058129426028748932),(499,15053020595190753755202),(501,112709740839044),(504,113809252466820),(507,120406322233476),(509,5839020087),(517,9445746396615486775456),(520,14764515349),(521,14094540948),(524,77077655090074037624504468),(534,38387453479846891496267846),(535,62129320009796),(538,1153061706366836926),(543,50581092057133),(568,1801489334743490578),(594,122060220711062),(597,84122706968709),(603,981902380337037398),(610,1153045214363123867),(611,14698111124),(615,184665178586120209),(633,311992929976338370547801489474),(634,15053047628335000698926),(650,1153061708514320574),(659,436900847076114449),(673,222108194734179),(675,15436906723),(677,59380540940324),(683,12148088985),(696,2271899778577775274351287710793772),(703,1071984270166769830),(705,1031423831812808851),(708,17114521750),(711,1153058410315260135),(715,136905708331177),(724,16711868585),(744,13429734148748914294828),(749,131957301805228),(750,130307430383788),(760,114362968227976),(761,13503521126143398363182),(762,13503584177088541343790),(763,13503584176538181550126),(766,125906632220841),(767,4685909891720273322016),(772,1144046262788341966),(773,1144046262788341934),(774,1080995317645164718),(775,1144046262788145326),(776,1144045712428351662),(824,13745237663752),(825,8781695141208258961583),(833,69826371084375),(837,139654822838458),(838,553998286080999485),(855,1153061708313116862),(856,125355601207437),(858,10268770327),(867,1751936540138848260),(868,104465417109565),(869,1769950938648330244),(870,1787965337157812228),(871,12684574812),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(876,1193490186344906756),(877,140203907317905),(878,9408947495607060906156),(879,1148550411835990193),(880,56631627382820),(881,67076383973453),(882,3350807),(883,968378385771700374),(885,3219749),(886,3252517),(888,3350821),(890,3252519),(892,3350823),(893,1769972931565568044),(894,262462330902642123870004674578),(895,1783483730447679532),(896,463924644199129120),(897,1819512527466643500),(898,1842030525603495980),(899,33853833920188962826453008),(901,1153054008510218385),(902,6778658893),(903,14352044320389790793794),(904,14499618272979467206722),(905,14794766178158820032578),(906,463926292258414633),(909,4649056922774018572332),(911,3350847),(912,129202415255684),(914,216059471241220),(915,3252549),(916,3318085),(918,116010624778388),(920,3252551),(921,3318087),(923,14942340130748496445506),(924,218259904036963),(925,14610298737421724516418),(926,8634116662475879710870),(927,140203907670221),(928,15503966423),(932,3318097),(934,262470492148165809933000392708),(935,99516071198856),(936,990907380098572422),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,1143994578694602878),(941,1080944183911415920),(942,14315177864286972772396),(945,963850593599782998),(948,819735405523927094),(951,1035908187637710950),(952,684627416702812184),(953,1008886589873487968),(955,69822476669742844266422359),(959,125908175724697),(960,69521167673649411661299865),(967,761196308224704645),(971,136904097587350),(972,810728206269186100),(981,115457647435836),(982,1121527164670107874),(983,1148555360644874430),(984,118210789040263),(985,486444288650321940),(986,15053034108739421585474),(987,1040456870329131143),(988,1108003719121903763),(989,6778396717),(990,15034196175),(991,990891435770577044),(992,454893802491289620),(993,463926291520200745),(997,1031432070834331698),(1008,486444289657053225),(1018,1823994134646661126),(1019,454900949786730537),(1029,2150098844208105591415719610859524),(1031,2150098844208105591415721020260358),(1033,132506520920200),(1035,100617059377302),(1036,1153058405952585881),(1038,8560113493055814828164),(1039,8560329705973257527462),(1041,8560329705973257527465),(1043,8634058124478226407589),(1067,216195324652494865),(1072,463924093772251215),(1073,8523595838),(1074,1148541614803255456),(1075,140202162667727),(1076,463909248217432086),(1077,279253416822562857),(1078,1416241616446957777358985134688689933623803908),(1079,1071984270166614182),(1080,69826572509246),(1081,67624126308374),(1082,1153045213625311392),(1083,1013432525396541492),(1084,51682885394454),(1085,34088551882774),(1086,1148539965200285846),(1087,17114521753),(1088,84122774044758),(1089,123709488226454),(1090,14094073989),(1091,14094344325),(1092,74357424264358147099312296),(1093,32989040255001),(1094,123705327009928),(1095,10268885128),(1096,60480052568134),(1097,120960373399705),(1098,140754199494768),(1099,77077913186856835860447374),(1100,12950091770787864870978),(1101,1148541614937571488),(1102,17114603740),(1103,8560172009060684734484),(1104,140200014823574),(1105,17181909161),(1106,9408663724294946341006),(1107,140200014921878),(1108,1062975421309026473),(1109,968378385771675798),(1110,127008023134358),(1111,262474421784165260546250424356),(1112,572017632124526614),(1113,16712122537),(1114,15101214925),(1115,6863004042621361627236),(1116,70126147096801536703266948),(1117,135802303979668),(1118,128655344148649),(1119,1153054008375845024),(1120,1153054010859290784),(1121,30240126828564),(1122,8412530502476195242009),(1123,756688860037414952),(1124,16712007863),(1125,463904850171043881),(1126,1143998427991883828),(1127,1080948033208582196),(1128,262470492037476332793191841836),(1129,17181909207),(1130,17181909175),(1131,12617949331),(1132,109413554888838),(1133,1153054008510218409),(1134,118210855846020),(1135,140754602557593),(1136,14765711508),(1137,1148522370866495638),(1138,12282306695),(1139,140202833264782),(1140,463926290647785513),(1141,127557107761288),(1142,135254360342663),(1143,855784546259771542),(1144,810736453881167924),(1145,963858841211764822),(1146,69825498669118),(1147,92919471218838),(1148,7010483406423381401742),(1149,84122707067016),(1150,2089209),(1151,1148550411231821977),(1152,8560329682331811217544),(1153,218258158952452),(1154,1144045712428294318),(1155,132502493905032),(1156,98409981984790),(1157,8188035125),(1158,8188076085),(1159,62129185718332),(1160,32989040254996),(1161,9076816019291618558130),(1162,720660063086346385),(1163,1085495068646211720),(1164,87971199107217),(1165,14832058428),(1166,90719708946482),(1167,135254830145686),(1168,8523579452),(1169,32039854985043497856811012),(1170,454896551270432809),(1171,127558718603428),(1172,5192853969940070178430989770293273),(1173,6174507059),(1174,105007051849766),(1175,15053092659383337893938),(1176,13540387581146570522690),(1177,2271904730338006202848682145497134),(1178,34088551882790),(1179,153825742729892264042935279349066809622534),(1180,454892702778163205),(1181,72544183298065269352136900),(1182,454892702644117542),(1183,1040432131183288470),(1184,6510215200),(1185,10805321808),(1186,91812912316438),(1187,463893304023654407),(1188,62129185620016),(1189,32989040255012),(1190,127005875388591),(1191,62129185456164),(1192,12684574828),(1193,100617462030469),(1194,463901001544704022),(1195,9224412492627606724791),(1196,549710061984640715829000913030),(1197,77077654932443652016119958),(1198,122060220588182),(1199,1080989267109191734),(1200,633898146676441616215547707565),(1201,633898146676450631113330262220),(1202,140204578291884),(1203,4685909891719534927897),(1204,30240126844950),(1205,67077793087533),(1206,184665178586136593),(1207,15369183379),(1208,67076383940677),(1209,9408893420521936748694),(1210,103366375415972),(1211,8634116660276118233255),(1212,495452588020785190),(1213,67627213692996),(1214,60480052420678),(1215,9408947493954839863391),(1216,103366375415941),(1217,99517749108884),(1218,2990417),(1219,104464342556721),(1220,53332622934041),(1221,391858252256043033),(1222,9445881521099734106295),(1223,436900846270357521),(1224,7895855029175781105673),(1225,6235720156970874232885),(1226,104466222547089),(1227,81915763957782),(1228,83023127379993),(1229,238708374114467845),(1230,14093623317),(1231,119859250946197),(1232,1153045214430232721),(1233,391851654179504150),(1234,391851654179504153),(1235,1044961022799282309),(1236,15772459177),(1237,8188166241),(1238,9408965512754617893047),(1239,50581561843732),(1240,8707921676261857198180),(1241,3557179417),(1242,3691421721),(1243,572010485164728400),(1244,29139205824534),(1245,8523620405),(1246,9371909852130196578344),(1247,1126035161940942995),(1248,633902378359595187678180262094),(1249,47833453633555),(1250,67623992074260),(1251,67077793423452),(1252,77380661420849021799112919),(1253,311992929939422362203222278210),(1254,7600914342913118437519),(1255,92919471218836),(1256,67626274054214),(1257,128655545508014),(1258,15100747909),(1259,140754200355045),(1260,144296838723713718450712426721678192689156),(1261,1044949475913932933),(1262,14430011540),(1263,1121500773102272665),(1264,756688860038086696),(1265,9445818464106941358256),(1266,495452589698629654),(1267,9445786912517847777425),(1268,9445881512299748130961),(1269,572024230469492830),(1270,614087781132905173920030982280),(1271,16712122593),(1272,62127776063527),(1273,77380107968956423587758224),(1274,9076811512392852299974),(1275,127008694296791),(1276,21103786607842453416474714565970542596),(1277,118210789040275),(1278,135254360244374),(1279,122601385640006),(1280,1153061709118619873),(1281,60480052568102),(1282,33539064520742),(1283,16712122597),(1284,1026924081684324520),(1285,2576168108166508387948204992708652),(1286,99515734925349),(1287,1144046262788087982),(1288,314470321470415540720478142508),(1289,463918595072901142),(1290,391843405828882440),(1291,8855473082259450224692),(1292,8486452634044358377606),(1293,495452588557656105),(1294,752189108969980039),(1295,572019281996062758),(1296,9408965501757622247602),(1297,815249399827603589),(1298,2804215865172004241414),(1299,67627347927110),(1300,99517749035161),(1301,1153045214430601376),(1302,136904970150000),(1303,8523726942),(1304,1153054011463008416),(1305,1153045214095081632),(1306,1148541614803345562),(1307,609136019573621941037767655577),(1308,67077793423420),(1309,423386199231766547),(1310,77380661420841874503426226),(1311,8560113501852780404871),(1312,87971199107205),(1313,135800424702085),(1314,13154549853),(1315,120956212289669),(1316,16711999717),(1317,140754200436967),(1318,103366241173657),(1319,1153025969956905120),(1320,140753193312401),(1321,140753193369745),(1322,1157564758385213536),(1323,15369691284),(1324,9445818461904629571744),(1325,9076843046387409543207),(1326,62129185718308),(1327,140200014921894),(1328,1108016365720871127),(1329,56826191981916165036359704),(1330,123705327009940),(1331,6510329888),(1332,9076843046387410083975),(1333,115461875736729),(1334,69826572509278),(1335,124806717800596),(1336,118210654806169),(1337,9408911461862038347942),(1338,1013430327111630998),(1339,8523710556),(1340,77380661380308928101482672),(1341,1153054007906115744),(1342,9445863504497972994208),(1343,1040432131183132807),(1344,1107986125593895081),(1345,936845490254913671),(1346,1031423832416747653),(1347,1108016912255041711),(1348,8560104498502420471974),(1349,1040435979809603759),(1350,1040435979809628310),(1351,1148541614467727510),(1352,572019282331623472),(1353,9408965512753543889007),(1354,999899734335553686),(1355,56631627399206),(1356,8855121781692070961176),(1357,140200014946454),(1358,1071978770998018193),(1359,122408425186410819356295234),(1360,108313439436965),(1361,119688342092277903713206338),(1362,47832447107091),(1363,1153050162568233132),(1364,1121500773102297223),(1365,10773348927599706152964),(1366,9076870068535266418886),(1367,12282282134),(1368,8523726910),(1369,114362363740231),(1370,1144034165945630846),(1371,87971199107207),(1372,140200014946457),(1373,815239503753126021),(1374,16712007895),(1375,1153061708312854623),(1376,6752265019837868179496),(1377,8781695141208057634985),(1378,508929300297359377),(1379,508962287257034793),(1380,98410451886102),(1381,103366241173637),(1382,1148555360443678942),(1383,59380406648868),(1384,1148555359906676919),(1385,2150190453584585897409895756611588),(1386,91820294275113),(1387,436899746557460497),(1388,9408965508355497582782),(1389,14647012062339038109700),(1390,103365905481791),(1391,8412661153051052408985),(1392,9076870067985174945958),(1393,123314603042287727034376258),(1394,4685896383670841393178),(1395,17593863831557),(1396,495452590638030889),(1397,19042611016973841802141704),(1398,7584178224),(1399,968373436425642131),(1400,100616052613255),(1401,968371786755506323),(1402,132506856145073),(1403,8412530547011920011396),(1404,34088551653395),(1405,135252212596886),(1406,14429905077),(1407,1153056760309465214),(1408,69825498669088),(1409,45633893752854),(1410,138000857333908),(1411,1053946779027325073),(1412,139648782286864),(1413,14832099436),(1414,4501446951832817950743),(1415,1153053458149802000),(1416,463924642386993193),(1417,463926291654434857),(1418,9076622340863711936647),(1419,140754603065566),(1420,1044962122512498852),(1421,120960373399685),(1422,123705326993544),(1423,129757943210210),(1424,572019281996062790),(1425,247725470047715335),(1426,1080983771162443888),(1427,1148550408748531872),(1428,486444291670548557),(1429,103366375375008),(1430,7584178256),(1431,53332488618001),(1432,103364830945329),(1433,59380540940356),(1434,14899929223),(1435,62129185767492),(1436,15301746755),(1437,69826572492860),(1438,123314972008699346889089090),(1439,876636),(1440,14094467093),(1441,14429888645),(1442,572019281391935567),(1443,7248551996),(1444,802217790180640615974389973017),(1445,549493036112371767),(1446,118211393142934),(1447,1153045214564843673),(1448,6174507067),(1449,753723),(1450,508963389318750249),(1451,69827176046639),(1452,7248511067),(1453,81915763957768),(1454,1108003719927685318),(1455,1108003719927611575),(1456,486444287844851717),(1457,262472305868950137102397882384),(1458,277330608654923736974124138512),(1459,72539681652918763341316112),(1460,342311506240749574),(1461,103366375415956),(1462,135254830145719),(1463,14899929271),(1464,87971199082632),(1465,7181475876),(1466,7932955736241568268438),(1467,30239858483222),(1468,247725470584791078),(1469,1153061704957354160),(1470,55531578957860),(1471,2150158270771006118223683948429316),(1472,62129320009764),(1473,8523702366),(1474,9445881516150925017278),(1475,10268868743),(1476,1153061705090981983),(1477,1148550411634622679),(1478,56631627014151),(1479,1148555359906619582),(1480,8892375587506359509128),(1481,572024229395554336),(1482,11342651540),(1483,59380406452284),(1484,8671010149523653009556),(1485,127557309087877),(1486,115461875736723),(1487,118203875909655),(1488,118210788319255),(1489,1108007568553697430),(1490,13503584177088541343783),(1491,15771967588),(1492,1468220762757849127),(1493,8707903660214080315556),(1494,1013430876397756576),(1495,77077913155334382012825632),(1496,139654822863034),(1497,4685981960860659916841),(1498,122060220588167),(1499,1040453574142902404),(1500,9371914346387263750270),(1501,67077793423457),(1502,69826572492897),(1503,463901001544548359),(1504,122060220457095),(1505,144296838723706290810476723457673614475268),(1506,56631426162767),(1507,1108001519562055830),(1508,9076766473646994022553),(1509,10773389459995748507652),(1510,6174695484),(1511,6510329881),(1512,122060220211335),(1513,2040049),(1514,1153045214564835488),(1515,140752589545632),(1516,100616052613267),(1517,55314555074038113164623912),(1518,107764287692953),(1519,815239503753060485),(1520,62129185521724),(1521,119859452272786),(1522,14832607354),(1523,752185260477939847),(1524,1031424932129874068),(1525,9076798001593969991833),(1526,127008694263955),(1527,508966138030718993),(1528,950343643813716100),(1529,508960090381090833),(1530,87971198992519),(1531,10268844167),(1532,14429511775),(1533,18777495625973433720823837405930176548),(1534,1049447026616762533),(1535,87971199090823),(1536,114362498031749),(1537,8412530547011919970436),(1538,9113515823514512384134),(1539,74357719601440899886145702),(1540,12684615772),(1541,69826572492892),(1542,1062977070912282788),(1543,824251100920053800),(1544,572017629976780822),(1545,815243901531111464),(1546,74357424264358147300638888),(1547,1837524728295251974),(1548,572024230469419087),(1549,16712122599),(1550,14765670469),(1551,936845489248239752),(1552,99517749076101),(1553,2576128491667288936085707345477676),(1554,124809335308436),(1555,76773541869103828330864680),(1556,15369732306),(1557,9445881521099197178046),(1558,1035925232349929606),(1559,53332622811168),(1560,140200014946439),(1561,53332421566496),(1562,1153054010859307168),(1563,2576128490155799620174094440783916),(1564,20272877106370138091793196425368715270),(1565,69826572509251),(1566,131957301805245),(1567,1040424433796546693),(1568,1121520017173348512),(1569,14765670533),(1570,53332488618009),(1571,887312492832915590),(1572,53329870921750),(1573,15369142419),(1574,252559716987521837668862312452),(1575,67074706038837),(1576,9445881516150320775343),(1577,1013431976714674336),(1578,3691421716),(1579,8560253110688288637014),(1580,1148555908722868372),(1581,423386197419933718),(1582,1652857348336697348),(1583,9076870068535266394319),(1584,1071983720276615337),(1585,9445881521099398504670),(1586,69825498636355),(1587,1013431976714305617),(1588,1071984270166999255),(1589,5839020054),(1590,1108014716520554631),(1591,9445881514501254799550),(1592,9445881516150522241214),(1593,77380661402822527587860628),(1594,15369732244),(1595,10268885140),(1596,1040449725517054102),(1597,55529833930793),(1598,15369650324),(1599,1040435979809603750),(1600,125905088446524),(1601,1153061708514009241),(1602,887308094383890564),(1603,92919001432212),(1604,10268868741),(1605,8818588628804915822788),(1606,945850491023433876),(1607,129757943210148),(1608,8892402627796626940069),(1609,9408911461862038323398),(1610,761192459732680849),(1611,17181909223),(1612,123153825849411),(1613,1126035161941164083),(1614,1319590975911280644),(1615,131398552535110),(1616,16712007905),(1617,9408924972660920205478),(1618,123708817047700),(1619,2028404386586195586886435954900998),(1620,135254830145734),(1621,1108007568553951367),(1622,887308094182588581),(1623,9076766473646993891463),(1624,1040457421293019305),(1625,15101255815),(1626,981897982155882520),(1627,14430101639),(1628,125908846813337),(1629,99516138307731),(1630,1053966022494265479),(1631,423386197889835033),(1632,262460819745340580137078677510),(1633,15503909014),(1634,104465886920857),(1635,67076383744045),(1636,815249400700018821),(1637,8449626711987856973988),(1638,136905774579814),(1639,391858251249369095),(1640,1468229559052197894),(1641,1008926177124515936),(1642,62129185767460),(1643,14832099388),(1644,109407715909654),(1645,631424986976139899957829845014),(1646,945863683820478524),(1647,75319298277412),(1648,1130538761300140182),(1649,572019281996030039),(1650,262470492037476332790507159556),(1651,69826371133527),(1652,495452587550883862),(1653,9445818464107209556137),(1654,572013781216305199),(1655,122060220588179),(1656,454892702778335252),(1657,262473817099998114286678687788),(1658,968389931113570457),(1659,1144013267573112852),(1660,572024230469533775),(1661,8560329705974398263431),(1662,119687567288493311217205314),(1663,75264266203021708254060694),(1664,1031423832416788613),(1665,14765203589),(1666,120960239321221),(1667,391847256133115929),(1668,9445791439210172260504),(1669,15772475621),(1670,69825498636350),(1671,103366241026201),(1672,463901001410486280),(1673,1085497267938148548),(1674,140203504885950),(1675,1058446528014901380),(1676,2292182188181057955849465059819566),(1677,74659581923277210385711269),(1678,8670938076534572908676),(1679,15772459172),(1680,16711983319),(1681,1058471809735008294),(1682,463901001746030614),(1683,17181909221),(1684,4766915966919832019924104391098502),(1685,2804215876716876439558),(1686,71030959740470958076796966),(1687,1058430035071910020),(1688,4685972946511357853718),(1689,129207046168757),(1690,3800452665381587591193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742138,get4 s2742138 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742138 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342c3f6893d02a5 0x1f5c24e80eb060a 0x15ec0e181e1074a 0xfbc14086690afa) (w 0x216c27483f907ea 0x20c42de82131856 0x21342dc85bb18d2 0xe942bf4d378376)) (q (w 0x316c24e81c31a73 0x13a469b880301ea 0x31a44188d0919a6 0xfd41fc8cb50b76) (w 0x2134615885b07de 0x16f42dc82130376 0x16642c882ac9a13 0x34ee46287ec9a6f))) (q (q (w 0x54c270893d0446 0x1e240bc858b02ca 0x80c02c805500d2 0x70c10787d703d6) (w 0xfd41f782310502 0x6ec426821307f2 0x1b5460b4d3d9006 0x2c2c49b8bfa982f)) (q (w 0x18ec236846f168a 0x126402481c50672 0x3d44948223197e 0x14f427085011062) (w 0x54c0c184670a76 0x162c69b87d710aa 0x8b414085990b22 0xfe41fa83ef0462)))) (q (q (q (w 0x30ac42d881b0b5a 0x16e410981bb109a 0x32d468488030b7a 0x24a61f783f507f2) (w 0x16e449bc66715c1 0x2b860dd884d0b76 0x54c39781510d95 0x16642c583ad0fae)) (q (w 0x22c42378049084e 0x13a424c849d18b6 0x34f4570883101ea 0xa04401892919a6) (w 0x2134615885b1036 0x16f42dc82130376 0xfbc1fa83f9196a 0xc8459d49299a12))) (q (q (w 0x24f40c687ed12ea 0x70c3bb4b4583fe 0x30ac42d8281168a 0x16e410981bb109a) (w 0x1f5c42a81530b7a 0xfbc2cc85910b16 0x6ec42683f907ea 0x34de49e87ec8eef)) (q (w 0x1f5c2c58153118a 0x12dc57081c3041e 0xfd41f782810eee 0x1dde0dd884d07f2) (w 0x162c42a8b4502a5 0x70c10787d70b22 0xfe41fa83ef0502 0x6ec4268c2b10b6))))) (q (q (q (q (w 0x2b862de85b90426 0x3cc4fc85c31615 0x544270849d092e 0x20c40a9853b0a7a) (w 0xfbc1da858b0792 0x206c2d683f907ea 0x21541568183074a 0x20f4118822d0502)) (q (w 0x16ec57085850eee 0x2134615885b0cd2 0x16f42dc82130376 0x6ec42685910fae) (w 0xfbc1fa83f9196a 0x34242cc89291a12 0x21323bbc1bb109a 0xb4a494c1bb0b32))) (q (q (w 0xf140a981971682 0x1fb449487d70b16 0x31fc1578655057a 0x84c2dd85b90b0a) (w 0x19a41f783f507f2 0x1fb21e2c1bb109a 0x54c49e892992ea 0x1f5c0ff818d0b16)) (q (w 0xa041e281c3041e 0x1ddc0dd884d06da 0xf161f783f507f2 0x161402c805502b9) (w 0x39c39081430772 0xb9416e8649017e 0x16e40c681970fda 0xfe40a985bb0466)))) (q (q (q (w 0x16124fcc3f507de 0x6f41dc82dd0c92 0x8b406f80e70e42 0x162c5cc85bb0b72) (w 0x2d1606a87c095c3 0x54c3eb8ae10fda 0xfd41f783f90b16 0x162c4fc81ff0386)) (q (w 0x21341b8836d0502 0xfe465a82130376 0xf1440183ef07ea 0x21342cc87770fae) (w 0x2ac42a43c58376 0x20f417886c30d3e 0x127424d84e90c7e 0x216c07a836302a6))) (q (q (w 0x19a433083a51006 0x1ddc140857d0afe 0x16ec1e28c691062 0x32d40dd884d0b72) (w 0xd8e1f783f507f2 0x54c0de82dd1a6d 0xfd41fc822d0502 0x70c3bb836d07de)) (q (w 0x19a40f5800d0c92 0xd8c11881bb109a 0x6ec4268d0b0fae 0x6340cb892893f3) (w 0x7ac685815303fe 0xd8c0e189f918da 0xdb411882810fae 0x6ec42683c50eee)))))) (q (q (q (q (q (w 0xd8e1f783f507f2 0x24a6179863f1315 0x7841d289a51005 0x20c42be857b0386) (w 0x27e62dc85bb18d2 0x78c62d84e11a51 0x200c07a83710386 0x32d41b189f90cd2)) (q (w 0x1ddc1f783f507f2 0x16ec1e28c691062 0x2b860dd884d0b72 0x127405084e112b1) (w 0x2b842bf83a50772 0x3d415283710462 0xd8c4fc86691006 0x31a441887770426))) (q (q (w 0x21342dc85bb078a 0xfd41fc8cb50376 0x342c423436387de 0x6340cb89b0878b) (w 0x16ec2db82050eef 0x157c656855c92b3 0x16ec2db822d1363 0x32c09d836295c3)) (q (w 0xa9c3eb81f91186 0x2b840a98d2d00c2 0x21bc334880302ea 0xd8c4ac82cb0afa) (w 0xfbc1fa83f90b76 0x213415387d70b72 0x7fa437c2810376 0x21bc3bbc1c30eee)))) (q (q (q (w 0xa9c3eb85b70502 0x342c426486f8b76 0x2e52634c1bb1733 0x8b410e81c1006a) (w 0x4c2636c0890596 0x3ac0ba815d133e 0x78440182b105e6 0x1edc0508c6d0386)) (q (w 0x8c41528c690112 0x21341b182130466 0xb2c1fa83f90376 0x1f5c2db8776933f) (w 0x18409d47778b76 0x54c3e080cb18d3 0x15f43348ae11006 0xab40bf89590eee))) (q (q (w 0xa04437899f0fae 0xfbc11885b9045a 0x21342dd83f907ea 0xfbe16583630376) (w 0x211a1fac46f0c81 0x164442647778b16 0x24f43bb486f8376 0x4ea570c84d133f)) (q (w 0x1840fc88c30196 0x8b4156817f15c2 0xd8c1f7886f0462 0x21be3eb82810376) (w 0x8140cb87771099 0x21bc0dd828107de 0x331440147778fae 0x1dde1b182130eee))))) (q (q (q (q (w 0x267a437c3a30ac5 0xa043eb87770386 0x1dde1f781bb109a 0x1dda4cfc0f70931) (w 0x6ec42683ef0b32 0x19a4083830487df 0xd8c0dd884d0426 0x1c82109c3ef0fda)) (q (w 0x4d23bbc0db01c2 0x9341c580db01fe 0x1fb2570c36302ea 0x1fb2570cae107de) (w 0x1441b183ef0e9e 0x2f9a3a7cae100b6 0x15ec10781eb00b2 0x16ec11885b90b0a))) (q (q (w 0x84c3a781bb109a 0xd8c1f787ed01ca 0x1a54265889283d7 0xb7c42d83210cfa) (w 0x7ac32386490cc2 0xd8c1f787ed01ca 0x28720ddc1bb109a 0x13844d641eb80b2)) (q (w 0xe2a107c5b90b7a 0x28a201bc037017a 0xaf457b4213857a 0x16ec2dc8ac286c7) (w 0x3d4581898a87df 0x26b60718d2e8e9f 0x16e42de84ff0d65 0x2b0e28386b2943b)))) (q (q (q (w 0x67a570c2bd05fd 0x9142a84af78046 0x198c4e44b038482 0x18824e4c5b90b7a) (w 0x1b640354be78a36 0xea407c8a1280d7 0x284e37686fe8db3 0x1c943a24c6d833e)) (q (w 0x4242524725889a 0x331632482dc995b 0x211a684c1cb05e9 0x8340f74d0b8b36) (w 0x1743d8420d809e 0x32ba0f6c1ef03da 0x1c143b64caf80ba 0x34b62f288d09a53))) (q (q (w 0x152a55ecabd1061 0x34de2e08d2f832e 0x216a69ec67d0d25 0x1eb442686b719c6) (w 0x1afc42a85bb0b72 0x2af433c86c1107a 0x2af60b6812c8f5b 0x2aec390806f1a39)) (q (w 0xba037c17f15de 0x28b43d6402f8996 0x347633e89aa945b 0x216c35f8bbd10a9) (w 0x20f25dec6750d6e 0x1f5a5decbbd13de 0x28b450f81cb1146 0x197c42d884d1006))))))) (q (q (q (q (q (q (w 0x2ef432c865b0cde 0x167c42346598f5a 0x234232cc7ad0cb2 0x30aa2e2c5c50b86) (w 0x16e435d85bd06aa 0x16f4332898c8cdf 0x16e467547ad8b72 0x263635d81bb0b6e)) (q (w 0x4ac0cb80f51a75 0x1e2403481710402 0x18bc2cd8469108e 0x16dc2dc81bb0c56) (w 0x200c4c687d70396 0x19bc42686bb0f5a 0x19bc232883c8cdf 0x16dc2dc86bb0c5e))) (q (q (w 0x33c5e1466f8376 0x1294418498d81ae 0x14a407584e109d2 0x1e2403481710256) (w 0x169c1e484690fae 0x16e431784430c56 0x216c41e81bb0b6e 0x158a50fc8550cde)) (q (w 0x2b6c37f4a2d831a 0x18bc2328a1e977b 0x21540dd85b70b72 0x5c44a04a1f8f4a) (w 0x33ae22184690f12 0x1cec69dc4cd0a45 0x34fe40d85ad1546 0x16e40dd8ceb0c59)))) (q (q (q (w 0x2154361883d0b6e 0x154c5e5854e99d7 0x2cc04b87209797 0xc8426b8920812f) (w 0xc941958ad29a83 0xb4c167801b019e 0x8b40c681b90402 0x1fb43eb881b0b5a)) (q (w 0x351615982ce9a87 0x351e27585ed0d41 0x352616980d70725 0x5440b88b570e0d) (w 0xad436680671336 0x16b43938d490566 0x2154337885b1036 0x1334047499b832e))) (q (q (w 0x34fc551873b089e 0x172c2e6899b0e8e 0x65c3e1854b128e 0x19f46a3881b0b5a) (w 0x23e42a866f10b6 0xcdc60a8d1b1989 0x13a469a88631006 0x23c3f68d41118a)) (q (w 0x164442387d7109a 0x20f4675859b0b4e 0x19bc42d8a1f0d86 0x21543d28231045a) (w 0x19be2808534811f 0x19405780970da9 0x6ec40d806100ce 0x7341d48a96812f))))) (q (q (q (q (w 0x1f0e1348704839b 0x1a444cdc14b1471 0x287e04785c10cfa 0x33ae50181f70a95) (w 0x346e4268a1f0789 0x2c43a58033012d 0x1840348789089a 0x108468f818d040a)) (q (w 0x27ac30f85c70886 0x6ec68d85e11522 0x1e943eb808f0cfa 0x25e50f884702d2) (w 0x20c4058c66714c1 0x211a530c5b909de 0xb6c3df4b999732 0x1efe3f68b2b057a))) (q (q (w 0x30dc0a48803101e 0x16b449084cb0962 0x5a43eb81bb1036 0x72c1d585749a37) (w 0x1bec39a8717067a 0x346c18587051846 0x6344a3881b0b5a 0xb6c59549478fae)) (q (w 0x72c63e8d431006 0x15d4239863d03f6 0x13bc21288310ada 0x186c2e38d1f128e) (w 0x2e642f089eb10e2 0x5a43d2867d0376 0xa2c1428a1f108e 0x251e04787d7012e)))) (q (q (q (w 0x287e348814b0d25 0x19f404b89470c32 0x1a42264097811e 0x10842f3861e928f) (w 0x23c2e083c49733 0x16b426888d0878b 0xc2c200832f1036 0xf1434886930c42)) (q (w 0x1a8442685e90bce 0x23c33e886313d6 0xf161e2884c9a37 0x68a69fc08f0bc2) (w 0x4b4102802301aa 0x1c443788745128e 0x206c2d684b10f6a 0xcf44a38aea9a87))) (q (q (w 0x1c1437d874b0e2e 0x994691474b8b5a 0x350c490830b0e96 0x211c69f8ab10c3e) (w 0x2e642e085c90b8e 0x1f5c3d280971a36 0xcbc468474b811e 0x12c42f48401064e)) (q (w 0x1a44349861d0c42 0x16b468d8b990e96 0x1d2e047867d1036 0x347c0c682cf0f7d) (w 0x234461b83111006 0x16b449084cb0962 0xa2c14281bb1036 0x171c14687890306)))))) (q (q (q (q (q (w 0x1a8455885c1108e 0x20f433e874b0c2e 0x6ec364808f0fae 0xcdc14687890306) (w 0x20f43a586171562 0x2d6a3dfc7d7011e 0x11cc2ba8c7d03f6 0x10945308831109a)) (q (w 0x211c35087bf09de 0x23c33e85c10c2e 0x1f5c04b874b0f4a 0x6ec56e8862812f) (w 0xc8414687890306 0x1f5c047867d0d26 0x251e23385348f7f 0x25c58587bf09c2))) (q (q (w 0x1d2c14687890306 0x25e41e808f0fae 0x1b323a5c2650405 0x3023dfc6ff0392) (w 0x2dbc4014a618996 0x23c4f583c495d7 0x30dc57543c58cfa 0x206c2d68d3f1562)) (q (w 0x138404785c70b92 0x13a441884eb09ca 0x25c33e89ab078a 0xf161af8ac2812f) (w 0x21324d5c6631439 0x316c19b81cb1856 0x20c440180f5197e 0x16f435e89c90f5a)))) (q (q (q (w 0x216c3d287d70b72 0x72c4264a1d812e 0x287441e4ac385ea 0x2bae35e86ae943b) (w 0x25c42d85b9066e 0x2e6641e8a1d09c2 0x346e33f84b10d21 0x200c33080f51585)) (q (w 0x1eb435488311587 0x16f45cc86bd1392 0x138404b885b0b72 0x20f43eb87a5143a) (w 0x27263d2816d0f5b 0x149429484cd15c5 0x2e661aa8374943b 0x348e07780f30da9))) (q (q (w 0x27263d689c914cd 0x188413682430e05 0x18f415b8ae30ade 0x2a9417986d30daa) (w 0x72c033806503fe 0x213427180f51a22 0x199433088311006 0x16f419b86b30cc6)) (q (w 0x216c40d85ad0b72 0x1eb43eb87a5012e 0x34fe4e484e1011e 0xd5435986651585) (w 0x2b0e27085b90b7a 0x350e41886631599 0x27242708d3f1586 0x25c42d85b90b7a))))) (q (q (q (q (w 0x1a4a69fc7d70f4a 0x23426a4c681064a 0x18e415b869509a6 0x213407a81cb05e6) (w 0x1acc33286611006 0x138c561871b066e 0x16b42dc85bd09ce 0x350c270885b1036)) (q (w 0xa1414589c909c2 0x25c42d87ad1a7e 0x1e942dc85bd0fae 0x140448f4097811e) (w 0x23423d6c66b0236 0x16f41e249c98476 0xfba1e2c6650b72 0xf1442d43ef8b32))) (q (q (w 0x25c1f7884d14da 0x15fa1f7c08f107a 0x16e44f5884d0b32 0x18dc0e18097011e) (w 0x8ec01389d89587 0x28e459b85510c3a 0x26a42b588470b82 0x2b0c42d8215109a)) (q (w 0xe9431b863b08de 0x127424c88790386 0xfbc40180f518b6 0x16ec2d68233045a) (w 0x1e9404780971036 0x1c8436487aa93b3 0x6ec2398bed1956 0x199c280817d066e)))) (q (q (q (w 0x20f433e89eb109a 0x216c04789d91062 0x20c441e83371356 0x16644fc46c993b2) (w 0x3ac64d82f08f57 0x16ec2de8473123e 0x2b0e33184ff13f3 0x2b0c42d4bed9006)) (q (w 0x2764418883d10c6 0xfbe36483ef1006 0x1e9404b86690f55 0x111400e8b7e8d93) (w 0x30bc093812b08da 0x127424c80490a52 0x206c2d68c5b02da 0x1e9407a83ef011e))) (q (q (w 0x213433387aa93b3 0x1e940b683ee8f57 0x1c04266874c9587 0x2b0c2928529185e) (w 0x15042a58b37004e 0x21344d488470b82 0x25c40d85ad0d92 0x200a1f7c08f07de)) (q (w 0x25aa1f7c3ef13b2 0x29b43d546c98642 0x20c404787a5012e 0x2e3c42d470187de) (w 0x16e42de83370e02 0x3452380c3ef1062 0x1c04431885b06aa 0x83a1f7c3ef1062)))))))) (q (q (q (q (q (q (q (w 0x83e274885b0cca 0x3d402180411251 0x1d3607a89b88e03 0xfbc4d4c4e116dd) (w 0x211c0c6894e9373 0x2dac5f482e10642 0x27660478097057a 0xcdc61b86c906e5)) (q (w 0x23c0dd881b0b5a 0x1240ea46c98cfa 0x21c455882f50bd2 0xf9c37c86c90e9e) (w 0x25c0fa881b0b5a 0x13b427787a5011e 0xcdc56446c987de 0x1c8237cc37305be))) (q (q (w 0x276461080df11ca 0x287a4ecc097057a 0x23c33e86c90b8e 0x287e3d280f502d2) (w 0x287c42d86bd162d 0x13842dc89d91006 0x1a4a50fc83d07de 0x1be436483210b8e)) (q (w 0x23c0dd867d02fa 0x22da364c7a501ea 0x21cc37cc3211472 0x192419b82df05c2) (w 0x216c35e8aff0d5e 0x3d409380cb0d92 0x1fb450f89d91006 0x25c11982310b72)))) (q (q (q (w 0x20c441e83ef09c2 0xdca364c08f0f4a 0x27661a688b7866a 0x171c34884010c35) (w 0x100418e8c368803 0x19f427784ed0d3e 0x23c1f7881b0b5a 0x216a50fc7a51a0e)) (q (w 0x341c19b8a1f15d6 0x5f44ec4a1f9006 0x20f40dd8233045a 0x1b2450f86c90596) (w 0x13843d285b91062 0x2132364c83d07de 0x287e43889f90cce 0xdcc1908a39174d))) (q (q (w 0x23c0dd833702fa 0x200c50f80970cfa 0x23c1f784e11a66 0x1b2250fc6c9107a) (w 0x27e44014ac39a66 0x198c4d583371586 0xfbc2708a1f10b6 0xb424fcc6c9107a)) (q (w 0xac41968695133a 0x19f423989b91006 0x26764fc87ed0d92 0x26ac19b83c517d9) (w 0x20f4364899d10b6 0xcdc6a08374878b 0x146434c86c50376 0x196604786130cb2))))) (q (q (q (q (w 0x20c432c88710f55 0xf141f7809709d2 0xdca32cc08f0f4a 0x1b260b4851d0d9e) (w 0x32c16f86f905c1 0x8cc11886c9024e 0x1acc32487a50376 0x138432c885b0b7a)) (q (w 0xf1404785b907de 0x171c30d4097812e 0x1c5c38f871115c6 0x262c132856b0682) (w 0x18e431b868105e6 0x1acc330884d012e 0x16b42dc85bd066e 0x216c04784e11036))) (q (q (w 0x3d427184e70cb2 0xfbc1e2820f1006 0xd5404b46c98f4a 0x200c07a86c910e6) (w 0x1e941e283ef041e 0x216c6a1865910b6 0x13842dc85bd0cb2 0x33c61c409787de)) (q (w 0x16b418e871b1222 0x74413284e71036 0x20c407a82b105e6 0x213433288030cc6) (w 0x138419b86b30cc2 0x216c2dc85bd07de 0x1e9404b87ed1376 0x10fa047c3c5011e)))) (q (q (q (w 0x1c5c38886fb09a6 0x99404786810682 0x3d427384e305e6 0x198c40188310562) (w 0x26ec42d86b30cca 0x16b42dc85bd066e 0xf141f784e11036 0x23e04b87ed0f4a)) (q (w 0x83e2dc85bd15a1 0x83c4018d071a85 0x1fb4047865910b6 0x1e942dc85bd012e) (w 0x4d2047c3ef09c2 0x25e0478af10eee 0x80c07c801f0d99 0x25a107caa503fe))) (q (q (w 0x211a04bc08f0302 0x345c42a8a391a02 0xdcc04b86c30642 0x19f40dd834d06f6) (w 0x25e15e808f0302 0x172461b8c231831 0x1a5434984d10b8e 0xdcc361832110aa)) (q (w 0xcdc19c833b06f6 0x19f40dd881b0b5a 0x23a1e2c08f0302 0x299404743ef81ca) (w 0x283451c465987de 0x1b2640d85ad17f6 0x215436184650c5d 0x9a454288470d92)))))) (q (q (q (q (q (w 0x1c84157863d056e 0x3fc08282f105ea 0x13b41f7865901d6 0xf1443186a30856) (w 0x19f40dd85b70b72 0x25e04b8803011e 0x4e45208bd10e41 0x2bbc2808109011e)) (q (w 0x23c0c080971062 0x8cc11689d8812f 0x23c04b81810376 0x65c63a8846878b) (w 0x1c8232cc0cb0996 0x2ffc09d80ff00fa 0x32c32c87d718ee 0x60434a8911059e))) (q (q (w 0x1fb4158867d011e 0xcb41e28803012e 0x23a04bc0970fda 0xf1c2b243c58212) (w 0x25c41e43cd879a 0x19660e182f4812f 0x31a364c8730d29 0x20f435e85b906aa)) (q (w 0x2b7204bc09710b6 0x25c0dd88631a82 0x216c274808f02ea 0x18d42b746f9812e) (w 0x1dde2f089eb0e3f 0xd3c55c8175116d 0x23c0dd8233045a 0x336410a47a58df2)))) (q (q (q (w 0x8cc11681c305da 0x134c56b47ab8b76 0x8440758914907b 0xdcc26b832107de) (w 0x23c0ba81bb06aa 0x84604b87ed0df2 0xa14177826d0c3d 0x139c28f88d113e2)) (q (w 0x16b40b787890422 0x171c5a988031036 0x19fc31c86970b92 0x1e9404b84d70d2a) (w 0x6ec1aa83730642 0x84637c808f02ea 0x19840e2856f1099 0x139c30a86b311a2))) (q (q (w 0x844292852b09c2 0x171c2e486350cfe 0x135c34b8b530d2a 0xd540ba83730642) (w 0x206c2d685b90b7a 0x1be404788030376 0x2132108c7a5012e 0x21521f7c1cb0f56)) (q (w 0x6ec46f82110d76 0x1f5a108c6f9011e 0x23c3f682110412 0x211a108c0970a32) (w 0x3e4366451f9a3e 0x187c225806a8f57 0x25c04781211036 0x22de26b809690b7))))) (q (q (q (q (w 0x22dc2918b3d0d29 0x2a9462d80f90daa 0x22de04b881b0b5a 0x7dc426858b12b1) (w 0x211c45b81cb03f2 0xac41678ac7032a 0x245610887a51006 0x80c0ff819510b5)) (q (w 0x316c142826d01f2 0x16b41f7871b154a 0x1e9440182110d32 0xcb448a43ef8df2) (w 0x1c6c61c485b8422 0x15d431a826d12b3 0x2a9417984950ae6 0x213446581cb0db2))) (q (q (w 0x1474359843f0cc2 0x16f442d84e109ce 0x1a6440d85ad0b72 0x1e9440182110562) (w 0x1c1228ec0970df2 0xc9419583ef10d6 0x2454266844507ce 0x16b42928529185e)) (q (w 0x1e9440182b11036 0x25621f7c0970422 0x15d431a826d063a 0x2a9417984950ae6) (w 0x213446581cb0db2 0x138427386b30cc2 0x21541aa851d07de 0x206c2d685b90b7a)))) (q (q (q (w 0x8443eb82b10d32 0x1be43d28803012e 0xb3c0cb8d0a87df 0x1aec593862b0642) (w 0x6ec2db85b902ea 0x8443eb82b1011e 0xfbc37c87a51006 0x70c044821687df)) (q (w 0xfbc04781bb116e 0xb441678023031a 0x8443d288030562 0x23c0dd88de8a3b) (w 0x2154196851c8b6f 0x84437c85b70d76 0x16de0e886d88a3b 0x134c3768cf30341))) (q (q (w 0x206c2d688d10dfe 0x1bc43da462b812e 0x28e434986950342 0x9b42b746d99036) (w 0x1a0431587b584ca 0x139c0fa86d90c6a 0x1abc35d885509c6 0x13843598661109a)) (q (w 0xb3c01185b90b7a 0x5d41b9832105a2 0x1be41aa81bb0a3a 0xac404b83ef011e) (w 0x206e10887a51006 0x90c11c8be7087d 0xbbc0e7862a8473 0x8e436c881b0d02))))))) (q (q (q (q (q (q (w 0x213416882cf0046 0x1aec330832110aa 0x5d435786b306e6 0x138427384e306aa) (w 0xac41f781f50a3a 0x1be43d288030422 0x23c0dd85b90b7a 0x5bc04b41bb812e)) (q (w 0x84401785248423 0x1e22017c097011e 0x6ec418802f00de 0xe9454b402f811e) (w 0x72c49b884c80df 0x25e2dd85b90386 0x147a108c44307a5 0x32c07187c10372))) (q (q (w 0x1f5c3f6808f045a 0x65c2a088ae845b 0x25c1168c7d108e 0x21340f68aaf1006) (w 0x11cc2d68231115a 0x1fb43eb81bb1062 0x26b4047402f805e 0x20c41e2802e812f)) (q (w 0x224447402f8376 0x2212017c02f011e 0x40c3908473012e 0x20c4047802f021a) (w 0xf1c099402f8376 0x23c25281750912 0x6ec41884e108e6 0x15c0af41ed805e)))) (q (q (q (w 0x37404b814300af 0x8cc252817503da 0x6ec418808f07f2 0x20c4084802f09c2) (w 0x4a2017c08f0376 0x80a047c06501e6 0x108430f40978092 0x109c51741bb8856)) (q (w 0x8b6277849703db 0x75a118ccd1092d 0x75e100820504be 0xd02119c0490401) (w 0x1a0434942398e2e 0xf1630d885284bf 0xfbe1008aab0405 0xaea1fcc8a70fe5))) (q (q (w 0x11941e842bb8da6 0x113228fc5910a3b 0x159c2d545ad851a 0xe9c0e388d08b73) (w 0x16f60f485808b77 0xc041a2834b0469 0x8c102462b805e 0x16cc32046d9803a)) (q (w 0x164465146f98b6a 0x107c213861a8e43 0x1e962d78a768f13 0x65c158818f10d9) (w 0x1a1418586a48f83 0x17e42a28c928faf 0x150c32047ed8b0e 0xa2c14286fe8a87))))) (q (q (q (q (w 0x206e1928d449007 0x19022d6c5ad0c35 0x18e434843138626 0x8ce02182329063) (w 0x126c022803f0401 0xcc12940458466 0x80a119c5630067 0xca416a425380c2)) (q (w 0x1a744974847831e 0x213617982f10396 0x2156332834f0d59 0x150e34d85e10a85) (w 0x157234dc0551809 0x10641bb485b8b0e 0xeb220cc02f0302 0x16fc516486b8396))) (q (q (w 0x216e2a2885a90db 0x8d21a4c02f0691 0xbc1a34235805e 0x1cf6017873c868f) (w 0x274a457c02f1275 0xbc4b148b7805e 0x24be0178a30922b 0xd6249bc02f14b1)) (q (w 0xbc5294359805e 0x25660178aa69277 0x25ca4b1c02f13cd 0xbc0084973805e) (w 0x267601789e88023 0x52150c02f0541 0xbc00b4015805e 0x1b7601786dc802f)))) (q (q (q (w 0x2bd24d5c02f14a1 0xbc00449ad805e 0x1b7e01786de8013 0x2c1a1f2c02f07c9) (w 0xbc45e49b9805e 0x274e0178cbc917b 0x33fa413c02f104d 0xbc4bb49d9805e)) (q (w 0xbe017895a92ef 0x4c2174c2e90c81 0x256e3d48807020e 0x3ea0d1c2430345) (w 0x188207dc385016a 0x279e30d85f7050a 0x1e724f4c6811695 0x24da4f8c17502fa))) (q (q (w 0x443cc49f98d86 0xc0434d8164943f 0xaf4083834d05fa 0x28c608b82fc8d37) (w 0x28365678a0d0d2d 0x294613482651561 0x20fa529c08707a5 0x283252cc6bd0d76)) (q (w 0xac46674a0d8b82 0x2aae64187ee954f 0x22da561c3330691 0x5450f4ac983b2) (w 0x17542af4a1f802e 0xd7c0174ad78352 0x4400b8754805f 0x2bd631c82ce95d7)))))) (q (q (q (q (q (w 0x1a5257fc58d1631 0x177c3574af595ea 0x2c662e08554960f 0x2a259ec0eb114d) (w 0xa4446840a98132 0x2d2e0d689748523 0xd5e1ad83570469 0x14a4108c0610421)) (q (w 0x3ac54d435b825a 0x11942d3863096df 0x24fe162893e971f 0x187a575c01515d5) (w 0x9940ea4ba78bca 0x2fa605d879897cf 0x2e3a5f6c17d0ff5 0x2e3e15385a71916))) (q (q (w 0x1dca5fdc1df120d 0x1dc2602c111022e 0x17a43514c198222 0x30be2f4861c9843) (w 0x299261cc1a105a5 0x2a0445b4a65820e 0x2a4e2708a929907 0x58a641c2bd1905)) (q (w 0x17043f34c9b84fa 0x32f607a81269947 0x271a668c50d0d5d 0x1cc3ac497b92f6) (w 0x33ce3668cfc99b3 0x165a617cb57185d 0x69411a45978cb6 0x33fe16f82e5057e)))) (q (q (q (w 0x1272505cc371415 0x73c2b74d0b874e 0x171c68c4d158bca 0x346607f87989a2f) (w 0x308a68fc25106f9 0xd543d74d338b9a 0x15e02d80568f5f 0x34fe31084230c39)) (q (w 0x35062e983970ac9 0xf5c1ed84310781 0x35162ef857e9a87 0x1aca685c4ef1a15) (w 0x27626a5c16504fa 0x19142b049d986ae 0x41407f87589a9b 0x354613881f29a9f))) (q (q (w 0x2b726a9c58d1201 0x99438d4add8642 0x2fca6abc2f31aab 0x8c42914d5982e2) (w 0x356e230853c8463 0x35526aec45d0c65 0xe9c6724d558656 0xe946a24ce58752)) (q (w 0x284e50981a09a8b 0x322480c5991201 0xea44f24d5f8c92 0x6543e04d6181e6) (w 0x358e0b8896c8f83 0x14da267c171099d 0x6dc2b04d6582fa 0x18142be4d67873a))))) (q (q (q (q (w 0xe740d78afe9ad3 0x35ae034867095ff 0x35a26b6c06107a5 0x25de330823512ee) (w 0x35a62fc85fb1569 0x157a62fc5fb18bd 0x35124d8c9b10492 0x161c6064d458386)) (q (w 0x35be1ab873c981b 0x20e26b8c1070271 0x13ec5924d738a8a 0x3ee02380fa9aeb) (w 0x19ca6bbc0650255 0x178c6964d798c0a 0x35ee0c782ce9a5b 0xe7409980350ac1))) (q (q (w 0x9c4106439d80fe 0x9c615e8d00841b 0x2da2680c59b1a81 0x1af45004d41880a) (w 0x4f6334813c9403 0x1aa62fc59118bd 0xe0c60b406b870a 0xb661c182d8982f)) (q (w 0x345a20cc6bd0831 0x16bc2e24d178b5e 0x33961c18ce48b8b 0x98a696c5b11a59) (w 0xe0c2dd4263839e 0x16ee0ba869a8707 0xb6234dc59f1095 0x34a42fb4d7d8392)))) (q (q (q (w 0x35fe0ca82d28bef 0x2eb26c0c3a51ad9 0x194c1804bad88a2 0xee41c54d838c8a) (w 0x361e0838d829b0b 0x25da6c4c1170eb1 0xd6463f86530586 0x41468c4d8b83c2)) (q (w 0x363627c8b249a33 0x1dd26c7c1110f31 0xd42464d9182de 0x36561d189a71b27) (w 0x8d22ffc5ff0a51 0x6540eb4d9783ce 0x15142c5892683af 0x2eae2a28baa9b33))) (q (q (w 0x366e2a281af134d 0x208e1c7838b1045 0x2b96276846d15c9 0x367619183290e05) (w 0x1d3a6cfc2b305a1 0x3d460885df1a72 0x313232cc0f50cb2 0x1be437d4d3988de)) (q (w 0x75462686f308de 0x7c38082410616 0xbcc50a891104ca 0x1c15888c31a0e) (w 0x22c2379c0f505ce 0x259c62d8d459a8a 0x126419d8d389b43 0xb9c0038cbf18b6))))))))) (q (q (q (q (q (q (q (q (w 0x3d46d04d3981ea 0x36643cf4da189d2 0x3696024849c9b47 0xe7c00a80170711) (w 0x11ac24c4da78746 0x35de0798d769b53 0x160cb818f0009 0x3d462d8da51a71)) (q (w 0x1c15880049a73 0xac44a2400585ce 0x36962368498928b 0x3ec24b4dab89da) (w 0x6340cb8da281f7 0x267e237899e9b47 0x36b619d81c51269 0x1dca49fc101127d))) (q (q (w 0x2c8a6d7c0dd01c6 0x124c2a140f981f2 0x1a140a682f10d4a 0x3e43e086d30672) (w 0x104416a45438562 0x13d2208c1970fee 0x36436944f58e0a 0x24923e0cd9d01a2)) (q (w 0x11d42434b238562 0x191c3248ade9b63 0x36ce06c893895bf 0x36d616a82b516d1) (w 0x225a6dbc0dd0eb5 0x22448348978132 0x36ee0b68cbc9b73 0x1f826dec0f51ac5)))) (q (q (q (w 0x5a44cb47e18722 0x14561aa85149b7f 0x2692637c35318dd 0x11d461449a58396) (w 0x181e3038c6e9b83 0x1d3c4f28337160d 0x2ec0744b0781ea 0x370e140825298df)) (q (w 0x127243ac45710e9 0x2c1e07a8b0709c2 0x2e226e2c3390e05 0x9a44684b89866e) (w 0x37260b687a09b8f 0x2fc226ac4d50a55 0x340c243813308ee 0x41407f83889b97))) (q (q (w 0x372e6818dcb091a 0xd8a6e6c16d0f25 0x177c66843639a06 0x2b412b802899a3) (w 0x2b66e08a1e8053 0x31fa12bcbdd1499 0x72c3bb4bdd83d2 0x37060e58ce88eef)) (q (w 0x70c698cd310445 0x37462f08dc09b9f 0x13522bfc58b0afd 0x36d43fb4dd3888e) (w 0x26e23fbc197124a 0x19c69149b98456 0x2b9e0338ae69b6b 0x37562f183a71121))))) (q (q (q (q (w 0x17fa6ebcb8310b1 0x9b42f945ff89d2 0x11c16c45f38d42 0x1cf26ecc4970932) (w 0x157239ec34d1372 0x7a402f49b98b16 0x376e2f0868280bf 0x36da6eec0e30f31)) (q (w 0x41c4474db781c6 0x2242d083da9bbf 0x3dc3d54de18732 0x16bc2d883c481ef) (w 0x35c06786d4878b 0x18ec248856c8f57 0x378e2d089268923 0xf5a6c4c1111b11))) (q (q (w 0x2244b783991b0a 0x441c64d859b36 0x379e1e384889bcb 0x22e2460c17d1181) (w 0x1441e84de981c6 0x23343d44deb87b6 0x304434e82e89bdb 0x37be073877085d3)) (q (w 0x4266cc0dd19b1 0x12726f8c45308ba 0x28ea6f9c0f30752 0x30ec4104a3b88de) (w 0x279417685749beb 0x15a424882e89bef 0x37e634f849c85d3 0x37ee07a874f13ca)))) (q (q (q (w 0x26526c6c5031b19 0x19a45704dfd854a 0x6dc4374ae183c2 0x33c43e0892490df) (w 0x1a1419c86a49bff 0x15ec4b082348d0b 0x192c3438689027a 0x1aec2fc86df1856)) (q (w 0x298459f413d869e 0x21140cb8b7292c3 0x30ae0738a8494c3 0x12aa4aec4ff12b9) (w 0x46c54744ab80fe 0x380626b8b3e951f 0x2576400895d1075 0x19ac65484a1151d))) (q (q (w 0x20ec4ae880109fe 0x128642c882f1c02 0x16ce2d985b10add 0x375a4aec5fb1559) (w 0x20bc25086991352 0x184464844a19002 0x184611483e908ba 0x1a5a3dfc1c50f7d)) (q (w 0x136c24349a98292 0x13ec26d8534951f 0x12346f48484955b 0x1efc56d82f29baf) (w 0x37a615880cf01ae 0x26b2700c1cf1405 0x29ec49789590662 0x9d613a8a4e925f)))))) (q (q (q (q (q (w 0x128a4acc4f910a9 0xe32527c4fd075e 0x293c5da8cef1736 0x13f43358451075e) (w 0x15146cb858494f7 0x2f263358bc8976b 0x159238dc32f0e35 0x324a6cbc3990b42)) (q (w 0xe22301c6030776 0x329a649c11d022a 0x49a701c5c90b82 0x137a00ec12b003a) (w 0x38162468489097a 0x22aa703c0850ef5 0x137424248ab869a 0xcac6bd4e099b4e))) (q (q (w 0x382e32a84129af7 0x29be0db8a6f134d 0x12cc39c8b0d0931 0x179c1368d170dfe) (w 0x28bc43189eb0d0a 0xbc2259c5c90cfa 0x1c0c15b89e90926 0x1cdc61088710e72)) (q (w 0x13bc2588c370e76 0x1724204867d0966 0x10402185728927 0x128a259cb8d0256) (w 0x28f239cc38b071a 0x92c11a8965062a 0xd3c1ae837b06ee 0xd7616189ac862b)))) (q (q (q (w 0x2d4c34a867f1a2d 0x1afc46a4a3d89ae 0x2e362708a2e961b 0x87451f807d1045) (w 0xb52411c93f03c2 0x30a40658651145a 0x1a4c26585bf18ea 0x1f3249fc3990d2a)) (q (w 0x142450f4a3f918a 0x1cc437f4e0d8a1e 0x8fc0ff4e0f8756 0x13c2708c1930a96) (w 0x132c34b44f19132 0x15361c8854d091a 0x234244cc9110ed1 0x13745154e13884a))) (q (q (w 0x38561968ac69457 0x15b20a6c3390299 0x2d625d4c56f1752 0x1b044514b59899a) (w 0x28ce0be8a329c2f 0x1dba70cc4db0a6d 0x177c2f081c30b0a 0x46c3b48c1105ea)) (q (w 0xe2c1c784ad01d6 0x119c52944ad871a 0x3046247888094a7 0x5d43bb88f70ea9) (w 0x19ac33387690ede 0x30441c6838b0952 0xe2c60884a509c2 0x2c8421285c491ef))))) (q (q (q (q (w 0x168422187570c36 0xe241bf83d707a6 0x4a22e2c5e10716 0x1d542e280611682) (w 0x3ac1c683891ba2 0x1716270838b094a 0x2ea43aa863d1099 0x1c142ae87330b42)) (q (w 0x16fc2e481530e06 0x12d42588691138e 0x129407585c507c6 0x1d4c1c784e10d3a) (w 0xfc4247838b0712 0xcec19c83eb07ee 0x23dc3b8866b0ed2 0x12d6333876f0bc2))) (q (q (w 0x12d43338a6d0edd 0x334c2808ca8896b 0xfac1fb83f10716 0x345c34845c5896a) (w 0x183a34ec4e509d6 0x21362c0857b04f2 0xe2c25a838d16bd 0x12d42cc884c9643)) (q (w 0xe3c1c583f10d32 0x2d143aa4b418c26 0x21342c587571682 0xe2c1f88699096a) (w 0x23dc3b88613071e 0x1d52590cb210ed2 0x1e6424788c50b32 0x1a64426858b1642)))) (q (q (q (w 0x12d4309838f0716 0x17141f888f70ee2 0xe2c5c684a28b8b 0x1dbc2f084b5071a) (w 0x1cc45d444b58b8a 0x213626584848b8b 0x21c43b786670959 0x12b625a886309c2)) (q (w 0x128c25685130eb1 0x1d64331838d0716 0x271449f44ad895a 0x12d663e80cb065a) (w 0x2b3c47bc0cb1489 0x1d5c2e081970f66 0x24fe1c68389096a 0x18824e2c4670031))) (q (q (w 0x1eca522c44b051a 0x13646964b218b82 0x1a5c30d819b0cfe 0x17042a58d491472) (w 0x110c2d08757065a 0x3a404483d307ae 0xe2c1c4837f0912 0x24fc3aa82cb071a)) (q (w 0x2d162d088ae9683 0xf5c244808901d1 0xe245a0876f0b32 0x1d54165838d0716) (w 0xc844ba493f927e 0x17045678697031a 0x2d045a281529683 0x640b58cbd0ed2))))))) (q (q (q (q (q (q (w 0x132c06584df14a6 0x29ac24284890ee2 0xe2c1c4838f0c26 0xfdc25684b7071a) (w 0x24fc3cc83eb07e2 0x1a44e283d282a7 0x2a540f749c580c2 0xd344d582fd0a5a)) (q (w 0x3ac0b4816b0032 0x137c4e28129025a 0x29ac24487710196 0xfac1c5838907ee) (w 0x24fc3cc8755071a 0xe34614876902a6 0xe3c1c488af0b16 0x137a0f7c3eb0c26))) (q (q (w 0x1dc40658a15138a 0x14b653584850912 0x54c3aa838b03de 0x12b425b893f0f32) (w 0xe241f883eb071a 0xaf451041ef87ee 0x27142968768938b 0x271c53b867b0eb2)) (q (w 0xe3c0f787570b82 0x12dc1c6838b0712 0xfac1f883f7095a 0x54c3aa893f0f32) (w 0x54e1c68389109a 0x7be19680d5135d 0x21c420082651845 0x30bc46844ad8aea)))) (q (q (q (w 0x13642688327065e 0x11b468d84968a5b 0x24fe27b8caa909b 0x126a44dc1811135) (w 0xaf454249c58c6e 0x32ec23b831a9443 0x62e0c588ae8637 0xb41ea4b4187a2)) (q (w 0x157412a840f0372 0xcbc3494b45915e 0x28e25afc7051a2e 0x19f453b8cf90a5a) (w 0x42c3b1452d8b82 0x1f43b14c118202 0x440a9407d80e6 0x274c00b8c2f964a))) (q (q (w 0x24ac4924cbb88b6 0x201c0838c76924b 0x100c67e86cd154e 0x18dc41288590a56) (w 0x34406c86970d2a 0x135c165832d19ee 0x70c12987da9c37 0x41c17e8c9512b6)) (q (w 0x1b3455388070686 0x1ea4412885919fa 0x80c1d4806a84a7 0x21643ed8ad30ae6) (w 0x8821d4c851104a 0x30341d480830b3a 0x171c425885d014a 0x2d4c0ba82530b96))))) (q (q (q (q (w 0x63434a86370c6a 0x1a5c2df8af50486 0xcb467b80d101b2 0x5bc3c684d70596) (w 0xa42041c7a91c36 0x21846cb884b0b96 0x2d4c412885910a2 0x63434a867f0c6e)) (q (w 0x1a5c2df8af50486 0x212a129c4d7065a 0x6343ed81971902 0x339404184968523) (w 0x365c129884b0b96 0x19fc31b885910a2 0x1a5c2df818d0d2a 0x36406880d50522))) (q (q (w 0x2bd41658cf70196 0x8c2041c4d7065a 0x1b343658cfd0e5e 0x164c4118807199e) (w 0x21642e085cb10ba 0x8c62b3818d104a 0x20c1188bab1095 0x36406887a90522)) (q (w 0x6342df80cb01aa 0x1a5c67b86390c6e 0x135c196869515ea 0x2c6442540838596) (w 0x168c1c8855b10ba 0x22ec32a867714d6 0x288a118c18d149a 0xb5c40c8c0306de)))) (q (q (q (w 0xdbc5ff42538462 0x4d2148c4770eb2 0x337c09b43a99a9e 0x232440381cb1a9e) (w 0x21441488a6b17fa 0x6341298a49036e 0x8c412888190fb6 0x94e6a78c868463)) (q (w 0x94a148ccd510b9 0x1fcc46682310356 0x150435f82908463 0x94e2cb8851031a) (w 0x94c33c85a50521 0x6342cb88510a82 0x2762129c1ad1096 0x94c42f42919b12))) (q (q (w 0x196c60d42538fe6 0x191c5fe84888b2f 0x1b042d2c6750cf2 0x27417f811e8d97) (w 0x145c0b1816104ee 0xdbc5f18e0507d2 0x11dc23a88b706ce 0x2a84244864708e6)) (q (w 0x94416d82d70d96 0x94416d85a510be 0xeec4ae409d90be 0x9de3708850823f) (w 0x209c6b484531921 0xf6c234878c85af 0x265a2d2c06100d2 0x242416f46cb81ea)))))) (q (q (q (q (q (w 0x1fcc07a81cb0d96 0x1b2c2cb88508d97 0x23122cbc7db10be 0x2aa2365c8351a42) (w 0x201c4c087590686 0x1f6c3d486cb0b2e 0x8c4129809d11ae 0x1ea40b6885f0fe6)) (q (w 0x1a6a04ec85f0462 0x19e466688951702 0x21040c686c10cea 0x2f5a04ec85f013a) (w 0xcb416a423182fa 0x6342cbc0d504a7 0x364a365c7a90d37 0xe6445c48198072))) (q (q (w 0x135c1968af49047 0x92468f4827831a 0x60433a8a430372 0x209c42048958d82) (w 0x31f2413c2cb112a 0x142c1f048239046 0x217c41386ca912b 0x4e466c81348d97)) (q (w 0xb409d48279a9e 0x5dc41380e31193 0xbfc1058676904f 0xcb44a5420b8cbe) (w 0xd432a8488919b 0x82e148820b0072 0x36243ac82c515f5 0x197c472820b034e)))) (q (q (q (w 0x63446688070686 0x2ee2105c85f0d96 0xd424442918226 0x11cc42fc0390d97) (w 0x276105809c919b 0x82e31582c30469 0x239642e894f1095 0x2bd2484c4dd115d)) (q (w 0x256e0c688190996 0x136c55a82911105 0x49a4aec473116a 0xd6e0b6835b1742) (w 0x230c3ac830f100d 0x6343d48ded12de 0x295c01a80cb08e6 0x94e06582529303))) (q (q (w 0x37c3ac83b706b5 0x257442082530fe6 0x3041cc818d1302 0x94e52b80350196) (w 0x12a425d84391b4d 0xd6e3338473176e 0x257633383bb13e9 0x206426e84db0021)) (q (w 0x11cc42f82909303 0x265e456827690bf 0x23143d48a710722 0x11cc247818d037e) (w 0x94c42f87db1096 0x11cc36548cd919a 0x1d6427e83bc8d97 0x137426d80df156a))))) (q (q (q (q (w 0x1b2c0df84850912 0x2edc13b41bf88e6 0xe44425818d0a02 0x233442081bf0072) (w 0x2a3a0dfc25310be 0x3243ac43bd88e6 0x129425383b70c92 0x265a42fc4bb0982)) (q (w 0xe444258473031a 0xe612980390522 0x123213bc2771095 0x4b407580cb10be) (w 0x2ad442081710256 0xf44229846508ba 0x2414648429188e6 0x2e740e0485f8452))) (q (q (w 0xa441da83cb10be 0x1dc3d4878d0eb2 0x1840168089010e 0x87a148c5a708e6) (w 0x1d645ce81c10492 0x367457a43cb8386 0xe4c3f984cb0e52 0xf2c00d81ab1032)) (q (w 0x15cc448840704d2 0x21442a085530aa2 0xf5c1d283b5076e 0x63442c85a70522) (w 0x6fc01c884b08e6 0x1ee4244429184a6 0x16641eb80770eb2 0xf2e2398667076a)))) (q (q (q (w 0x21443dccb8110b9 0x63414886cb0796 0x94c0df80391096 0x1c5c1a08af88073) (w 0x94e26e8d5a837f 0xa4646b81df0eb1 0x2da21e5c1ab1b11 0x2102365c127019a)) (q (w 0x1b2c0b4816d13f2 0x152c3dc81cd0b96 0x3ac0c6885104ee 0xe441a83cb0fb6) (w 0x22dc56543cb9096 0xf2c15e894d1b12 0xf2c0db8d888797 0x1b2e2a2881e8797))) (q (q (w 0xf2c42fc69b0fe5 0x94416d8c8c8797 0x70c0ff82811656 0xd0c18282fd0c8e) (w 0x1f6c42f82e7031a 0x23360348b088687 0x802482c169025a 0xd9417e81c3119a)) (q (w 0xd0c48280cb16d6 0xd0e42f818d0fb6 0x23bc17e88b70521 0xd0c0d281ab06ae) (w 0x33fa148c3cb10be 0x81c0ed83731b7e 0x5ac6fe878c83b7 0x241c3dc4207824e)))))))) (q (q (q (q (q (q (w 0x7403080cd189a 0xbcc1b981690256 0x33fc157825d0526 0x76c10380cb05be) (w 0x20d407a818d104a 0x7d414888070072 0x1d6401e81ad1096 0x6941a381ab11ae)) (q (w 0x152c2038b6883b7 0x1c0414b885104ee 0x49c09580cd00c2 0x20d442580f5031a) (w 0x29541bd42078072 0x2394103816902da 0x22dc14983470642 0x201c0d681a503b6))) (q (q (w 0x2e720d2c18d0522 0x35544a541db88ee 0x1fcc1588d0705e6 0x3d40c68859034a) (w 0xa444038039106a 0x35c19287be834b 0x230c4a58d7b019e 0x21643f982b105e6)) (q (w 0x1f6c07a818d104a 0x28540a389a8840f 0x9de07a85a50256 0x1c61dc807107a9) (w 0x17d214bc39903b5 0x2ddc033834398ba 0x2a940ff820119d2 0x3d44d281cb074e)))) (q (q (q (w 0xf2e234807086cb 0x214442d85bf04ed 0xa5c3ac803d06ca 0x20940db859b0732) (w 0x9de3098835031a 0x1e346b1851f1081 0xa5e1dc85910796 0x126c1e5c42505b1)) (q (w 0x172c25785a58932 0x154c2aa82d70c76 0x6f414b8391072a 0x63442c800d007a) (w 0x16442b3884b0fb6 0x12bc07c85a4852f 0xb5c31e863b0b96 0x2a841ca85530aaa))) (q (q (w 0x16442b3818d0722 0x6c40ed875885af 0x2942348c1e8363 0x2102052c6130f1a) (w 0xb40528d63122e 0xa5c16b81b1037a 0x212c07a88590b22 0x20d410382770d62)) (q (w 0x7341b240a58fb6 0x9dc42580a510a2 0x81c3ed818d104a 0x1c0a052c613106a) (w 0x7243fa814916a6 0x8141008b770516 0x209442c812b142a 0x6343ed885d01ea))))) (q (q (q (q (w 0x200c55286cc8363 0x172434b41fb83f6 0x6fc3df4207865e 0x7fc0e282070df6) (w 0x19c0328b5303f6 0x13846d48c28837f 0x132c0a5853511ca 0x36ec4208467037e)) (q (w 0x1e3407a882510b2 0x4940b4885d158a 0x52e0d8818d0fb6 0x31f41c885531095) (w 0x7ee235863b0912 0xf6460b83990b71 0x126c1d2842507a6 0x7ee23381fb0932))) (q (q (w 0x7ec42084d7037d 0x52c09380cb019a 0x6c4030806500ce 0x29442e8ac50f1a) (w 0x201c07a81a50fb6 0x63441288590522 0x27401c88350cda 0x32c16a8dec813b)) (q (w 0x1e3a052c09d031a 0x209c3d4414b806a 0x355c17841a5813a 0x82404187f28363) (w 0xe441a81a51082 0x1ea20d2c09d0f52 0x37b20dfc09d026a 0x27401c88350106)))) (q (q (q (w 0x353c46487a88073 0xe40df809d0f52 0x2743d481751082 0x1d644b781bc8073) (w 0x2c745ff8251005a 0x6943f98ded1a1e 0x2743d480390302 0x6960c083a88107)) (q (w 0x6960d2832d12b5 0x20c0d2832d0149 0xe604e87a90072 0x1a32041c4f707c1) (w 0x37c243409d8c6a 0x190c26440a588ee 0xef404184f7017a 0x1ae453c41a588e6))) (q (q (w 0x31bc0d280e8837f 0x11e426d84871886 0x7ee2eb8d5c834b 0x1e6213bcabd0f25) (w 0xac13b80dd00ea 0x1a5213bc0610196 0x42148c4b9028a 0x287a14bc3e5075e)) (q (w 0xb5e25d8433081a 0x12721b2cd970fcd 0xea607a822314b6 0x287a1cfc39f1949) (w 0x14dc22b83bd89b6 0xf6612988770a76 0xf962318459143d 0x287a22cc9f30d55)))))) (q (q (q (q (q (w 0x169627e84b989ba 0x16e608681030f31 0x175e26589890f25 0x3a21ddc3bb16b9) (w 0x46c3ee468d801a 0x115c2308a1e8f73 0x47408a87988feb 0x217e53687e8904f)) (q (w 0x13844e384cb1ac9 0x19f436087e714da 0x167c3f485a30fde 0x119448a45a39942) (w 0x138461a48c98bbe 0x232612988c9145e 0x1fbc466c5c11765 0x1fa43e287e71192))) (q (q (w 0xf94146877a9193 0x14dc22184db0c3e 0x285c53684e10a76 0x14ea472c7e90fde) (w 0x18a42ef8a2f09c2 0x132c43b85388c53 0x18a42df85d314ee 0x5f446488e508ca)) (q (w 0x25441bc46298f8a 0x177c558833710ef 0x19f431986310b7e 0x23262328629054e) (w 0x58402984370141 0xc5c51784e102c6 0xddc14982a5117a 0xba4674405386f6)))) (q (q (q (w 0x2e3466b853882c7 0xcdc1bb80530642 0x18a44648a171562 0x37843f3405382fa) (w 0x187c30e84430b82 0x361c58f42e98502 0x16fc2e48c370fba 0xc8451c86930fce)) (q (w 0x1fac3ef82e906e6 0x5f419b87ef0cfa 0x14fc1cc8b4085d3 0x74c2ba856f074a) (w 0x14d4221861f16ae 0x29b42708a170cfa 0x172461b87ef0fd2 0x248434987e70996))) (q (q (w 0x1cec37a86a31472 0x1a0c3f58a6d09de 0x1fbc3f484010fbe 0x15720e9c67d142e) (w 0x1f9c3da83990a7e 0x18742df85c11a2e 0xc8418583730502 0xba43c98d6103a6)) (q (w 0x29b419b84ef02fa 0x7d420086830d46 0x1fbc33e87e90fbe 0x74e02986c3142e) (w 0x15bc32083110705 0x17242ae853f0ada 0x16b454842e98b7e 0x1f9c33e839905d2))))) (q (q (q (q (w 0x12443888745119a 0x10043418a6d09de 0x285c0e987c51562 0x19f402986c30fde) (w 0x14643f487eb0fbe 0x74e46987e280a7 0x4d403a80dd02a5 0x3462174c1391482)) (q (w 0x10d429d431181c6 0x18040fd8964862f 0x26b40c48631143e 0x215a1c1c6890d0e) (w 0x23f43f84437851a 0x14e635f8a4a8923 0x16b61d28a970fcd 0xcec19c87df0d39))) (q (q (w 0x28bc3f7867d0d46 0x18a624887f309ae 0x18a435f8ce703a5 0x74e24887f30fe2) (w 0x159c0e98bd3142d 0x74e24887f30fe2 0x1f9c29c8bbb0fdd 0x19f40e987e91492)) (q (w 0x74e3f884910fe6 0x217a29cc4e116d9 0x195433b84a90af2 0x46c1a68afb05fa) (w 0x197c24887f30a72 0x12a63f881d30fba 0x19dc2ca84e910bd 0x1fcc25487e30cbe)))) (q (q (q (w 0x74c3ee87f10922 0x12a458687ee8953 0x74e3f881d30fba 0x2c2c29e84430c41) (w 0x1f9c52587ef0b82 0x168c360817d13ae 0x1f943f884910fe6 0xa0443b44a983a6)) (q (w 0x218c19b817d0952 0x292c3f387ef0b82 0x168c360867d13ae 0x1fcc3f881d30fca) (w 0x132c60544a98922 0x13844eb8c410fce 0x1b043f784a902fa 0x1fcc0e987e50b46))) (w 0x196c2c787f10922 0x74c3f286c10b46 0x74e3f884910fe6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,140203907260576),(5,25994340335139282386731012),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,17593863946245),(20,62871669742819887916654734),(23,1148518521837527190),(24,66800826099900788803485832),(25,98967322140813),(27,896324638145159302),(28,17047003262),(34,391858250309730311),(41,70126184053331279255101492),(43,999908529421893767),(47,69822771817639228533178503),(53,885524789128048197636),(54,19948751844240868136501252),(55,109408320004134),(56,8560329696077518348423),(60,6198826668829361446952),(62,7895967656007152246870),(65,1108009218089869462),(71,391835709247488007),(72,1035950524204638342),(73,9408924972110560551080),(74,67076987953229),(75,319781964573900807),(78,67626743660605),(82,14765432979),(84,6494042131851214160008),(85,62129789771824),(86,8449599690940385493044),(88,130857387729111),(92,12148080787),(96,15369732311),(99,1153061708313141438),(123,14647106643980540108804),(124,391843407506776071),(125,232759024547737345529512894468),(143,74357830281905344760963279),(158,9408947495606926762167),(165,761199057473577093),(166,69826370822199),(168,454889953395154949),(169,80273342496881),(177,314470019238983161108970790934),(179,9999671349),(189,1153061707440586897),(194,3468379737510098706453),(195,125908847050900),(196,9445881516150992003248),(197,8855482116403384426692),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773389486384832880644),(210,1013430327111483544),(216,38085074302354262623354902),(221,62128782958640),(223,77077913376038260135559344),(230,463926292795170823),(233,12080578612),(234,10847144907794660253702),(235,727939572700690847966047551493),(237,13154820243),(245,91819959591047),(246,69825297244231),(247,6174449689),(253,9445818460806594298029),(259,7584055341),(260,123157450399897),(261,1107986125325435030),(262,126455716831369),(263,982950687764386498554651525143),(264,108864805150729),(265,100617461989529),(266,77077544414117043620905126),(273,423386197419933721),(274,123159933763732),(275,56631425687559),(278,69824827506767),(280,17181712591),(281,71335072983970160288530573),(282,12483674284),(284,1765480327390117934),(286,17114521783),(294,99516540985477),(297,1153054010859167904),(299,107764757471385),(303,7248248891),(305,56628540219439),(307,30239925592079),(309,14765629588),(312,1031424932129742981),(314,140749233774752),(315,810729855737667636),(318,131957436235919),(328,4501428942933745877025),(331,119861197504711),(336,12483698833),(340,77380144857964063808102545),(349,163425616602537183589726994436),(355,9408947487359112798355),(363,1004424226965717044),(364,32040297760945562395926534),(372,87971199107185),(373,81917643251765),(379,135802303979653),(380,1107989974488637606),(381,100617059352726),(382,104465886920854),(386,1107989974220185750),(391,118211594346631),(392,810732055700873268),(393,441397847687389234),(394,9445881511752878186656),(395,77380661308245834894655648),(397,9076816000597370257555),(398,67077793030189),(415,1148550411030290613),(417,2555860942179479882243254735912964),(419,1564844),(420,17114325164),(427,12819292332),(428,140200551833772),(429,69823915686944322184462468),(430,132503433535665),(433,8412706190147039068313),(434,8707673943643574272052),(436,3800484172986658979881),(447,80273342496835),(449,633902378396466153427939262516),(450,548888),(451,224307217989731),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(457,178125984538628),(462,70126147164335738092437637),(463,125909182554260),(468,609136625549358370994986082329),(469,1468220762757849094),(470,1468229558850871302),(477,1108012516356276431),(478,8302030241950336450612),(480,1035945575865442438),(482,16107003984),(485,32040297783470157602545670),(486,1062975419496824969),(492,9445818456956625748020),(495,1513271053555212304),(496,1108007568822427798),(498,8302016732799110881332),(499,15053020595190753755202),(501,112709740839044),(503,88255274414892394825711620),(504,113809252466820),(506,549493036447842323),(507,120406322233476),(508,6752319076777224814644),(509,5839020087),(512,67077793497165),(517,9445746396615486775456),(520,990847447385677865),(521,14094540948),(524,9408852890874270654612),(534,38387453479846891496267846),(535,62129320009796),(538,1153061706366836926),(539,508929300431577105),(543,50581092057133),(556,5192928283521803777437658850263184),(568,1801489334743490578),(585,2576145827059780384436795417837623),(592,7181353014),(594,122060220711062),(597,10268885125),(598,1416263396679328755450448299263427222213967916),(601,3800484196624749502471),(602,15369650229),(603,981902380337037398),(604,8302030248547540434996),(610,1153045214363123867),(611,14698111124),(615,436871705521192977),(618,53331683287072),(632,262472306053458114634320543810),(633,311992929976338370547801489474),(634,277332120402588641210264829996),(650,140754603090127),(654,1085495068646228164),(655,1085494518890414276),(659,436900847076114449),(662,572019282197389378),(673,1416251145350842234205020179713939033307627524),(675,15436906723),(677,59380540940324),(678,666588274819039269),(683,12148088985),(696,2271899778577775274351287710793772),(703,1071983720276738214),(705,1031423831812808851),(708,17114521750),(715,3557064729),(722,68010305596595144383430708),(724,16711868585),(726,8412611612900361404454),(729,7181492262),(731,56630687752199),(732,7932910683750807928884),(733,999899734738272409),(734,74357498236005667501957255),(738,14647210247115820941390),(744,13429734148748914294828),(747,8154271612081942544436),(749,131957301805228),(750,130307430383788),(760,114362968227976),(761,906210496653181138927253831743),(762,13503584177088541343790),(763,311994441502579288907440308268),(766,125906632220841),(767,572010484829118496),(769,9408884439714182652111),(771,1153061707440578735),(772,1144046262788341966),(773,1144046262788341934),(774,1080995317645164718),(775,1144046262788145326),(776,76775681921134051743604901),(789,1107986125593870486),(812,70126220505415531538866201),(823,1013430876867526816),(824,13745237663752),(825,8781695141208258961583),(833,69826371084375),(834,69825297080375),(837,139654822838458),(838,810731505810817159),(845,11073396761),(855,1153061708313116862),(856,125355601207437),(858,10268770327),(867,1751936540138848260),(868,414365254605529110),(869,8560329707622524969126),(870,1787965337157812228),(871,12684574812),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(876,26391030702085),(877,140203907317905),(878,1148553161084747948),(879,140203907670193),(880,56631627382820),(881,67076383973453),(882,3350807),(883,968378385771700374),(885,3219749),(886,3252517),(888,3350821),(889,30830818381368988665061396),(890,3252519),(892,7181320242),(893,1769972931565568044),(894,262462330902642123870004674578),(895,1783483730447679532),(896,391843405828792327),(897,1819512527466643500),(898,1842030525603495980),(899,33853833920188962826453008),(901,1153054008510218385),(902,6778658893),(903,14352044320389790793794),(904,14499618272979467206722),(905,14794766178158820032578),(906,463926292258414633),(909,567511831393312814),(911,67627347927078),(912,1148550411634393254),(914,29017208394613598147706884),(915,3252549),(916,3318085),(918,116010624778388),(920,3252551),(921,3318087),(923,14942340130748496445506),(924,9076798001589674623108),(925,14610298737421724516418),(926,1040434880297746577),(927,140203907670221),(928,15503966423),(932,3318097),(933,283753167957860360),(934,391843407708028953),(935,391851654649405465),(936,990907380098572422),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,1143994578694602878),(941,1080944183911415920),(942,14315177864286972772396),(945,963850593599782998),(948,819735405523927094),(951,1035908187637710950),(952,684627416702812184),(953,1008886589873487968),(955,4685981958111276490793),(959,125908175724697),(960,69521167673649411661299865),(964,62129655373895),(967,761196308224704645),(971,136904097587350),(972,810728206269186100),(978,8523702364),(981,15089733919008555704326),(982,15101255863),(983,140204511797470),(984,118210789040263),(985,486444288650321940),(986,56631426015279),(987,1040456870329131143),(988,968372886065037364),(989,6778396717),(990,15034196175),(991,2150098843603716459575852614696964),(992,32038969464754120205443078),(993,15089936610131060293671),(997,1031432070834331698),(1003,69825297096763),(1008,887268506998317097),(1014,1148550411634647238),(1018,8892344073304956895284),(1019,3726584609449915523078),(1025,14610330271413866733609),(1029,2150098844208105591415719610859524),(1031,2150098844208105591415721020260358),(1033,132506520920200),(1035,100617059377302),(1036,14765301893),(1037,3959857188),(1038,8560113493055814828164),(1039,8560329705973257527462),(1041,8560320673483221794948),(1043,7932924209393097015348),(1048,7248511027),(1054,53331481591825),(1059,29140078370836),(1062,59379735519302),(1066,1153061709118423223),(1069,1085497268072390852),(1072,463924093772251215),(1073,8523595838),(1074,1148541614803255456),(1075,140202162667727),(1076,463909248217432086),(1077,98530332310453589293457414),(1078,1031448572636012581),(1079,1062975421308903557),(1080,69826572509246),(1081,67624126308374),(1082,1153054010859184288),(1084,51682885394454),(1085,34088551882774),(1086,1148539965200285846),(1087,17114521753),(1088,84122774044758),(1089,123709488226454),(1090,14094073989),(1091,14094344325),(1092,74357424264358147099312296),(1093,32989040255001),(1094,123705327009928),(1095,10268885128),(1096,60480052568134),(1097,120960373399705),(1098,135254628819094),(1099,77077913186856835860447377),(1100,55011511845290072500248596),(1101,1148541614937571481),(1102,17114603740),(1103,8560172009060684734484),(1104,140200014823574),(1105,17181909161),(1106,9408663724294946341006),(1107,140200014921878),(1108,1062975421309026473),(1109,118209782366358),(1110,127008023134358),(1111,8855482116403384385732),(1112,572017632124526614),(1113,16712122537),(1114,15101214925),(1115,12685058222),(1116,70126147096801536703266948),(1117,135802303979668),(1118,12483698857),(1119,1153054008375845024),(1120,140753663434972),(1121,30240126828564),(1122,8412530502476195242009),(1123,756688860037414952),(1125,463904850171043881),(1126,572019281996062761),(1127,1080948033208582196),(1128,262470492037476332793191841836),(1129,17181909207),(1130,17181909175),(1131,12617949331),(1132,109413554888838),(1133,1153054008510218409),(1134,118210855846020),(1135,140754602557593),(1136,14765711508),(1137,1148522370866495638),(1139,140202833264782),(1140,463926290647785513),(1141,127557107761288),(1142,135254360342663),(1144,810736453881167924),(1145,963858841211764822),(1146,69825498669118),(1147,13154099221),(1148,7010483406423381401742),(1149,84122707067016),(1150,2089209),(1151,1148550411231821977),(1152,1040432130579267720),(1153,218258158952452),(1155,132502493905032),(1156,72544109497576526297407684),(1157,8188035125),(1158,8188076085),(1159,62129185718332),(1160,32989040254996),(1161,9076816019291618558130),(1162,77380144857964065150599372),(1163,1085495068646211720),(1164,87971199107217),(1165,14832058428),(1166,90719708946482),(1167,135254830145686),(1168,8523579452),(1169,32039854985043497856811012),(1170,454914143926263849),(1171,127558718603428),(1172,3210048751038498021398),(1173,6174507059),(1174,105007051849766),(1175,1153054010858971296),(1176,13540387581146570522690),(1177,2271904730338006202848682145497134),(1178,34088551882790),(1179,1153054008040399008),(1180,454892702778163205),(1181,17181409425),(1182,454892702644117542),(1183,9076811514592211124359),(1184,6510215200),(1185,10805321808),(1186,91812912341014),(1187,1013431976714305681),(1188,62129185620016),(1189,32989040255012),(1190,127005875388591),(1191,62129185456164),(1193,100617462030469),(1194,463901001544704022),(1195,9224412492627606724791),(1196,9445881521098324664503),(1198,1040455223410835663),(1199,1080989267109191734),(1200,15369691243),(1201,1153025970359500945),(1202,140204578291884),(1203,4685909891719534927897),(1204,30240126844950),(1205,67077793087533),(1206,184665178586136593),(1207,15369183379),(1208,67076383940677),(1209,1148518522240204950),(1210,103366375415972),(1211,77077581330138582339649705),(1212,495452588020785190),(1213,508966138299514948),(1214,60480052420678),(1215,9408947493954839863391),(1216,123708883902597),(1217,99517749108884),(1218,2990417),(1219,104464342556721),(1220,53332622934041),(1221,391858252256043033),(1222,144296838723706290810587421937615168020501),(1223,436900846270357521),(1224,7895855029175781105673),(1225,6235720156970874232885),(1226,104466222547089),(1228,83023127379993),(1229,549501283724927009),(1230,1153061704957165713),(1231,51682885427219),(1232,1153045214430232721),(1233,391851654179504150),(1234,3800421130838347161625),(1235,1044961022799282309),(1237,17181352081),(1238,16174760113),(1239,50581561843732),(1240,71335183677961894102442152),(1241,3557179417),(1242,3691421721),(1243,572010485164728400),(1244,1062976521022226628),(1245,8523620405),(1246,9371909852130196578344),(1247,1126035161940942995),(1248,633902378359595187678180262094),(1249,47833453633555),(1250,67625804152854),(1251,67077793423452),(1252,2150158270771006118243477641109550),(1253,311992929939422362203222278210),(1254,7600914342913118437519),(1255,92919471218836),(1256,67626274054214),(1257,123709689569415),(1258,15100747909),(1261,1044949475913932933),(1262,14430011540),(1263,1121500773102272665),(1264,756688860038086696),(1265,9445818464106941358256),(1266,495452589698629654),(1267,906210194089666827543739220009),(1268,53881573171255),(1269,572024230469492830),(1270,614087781132905173920030982280),(1271,16712122593),(1272,10805313560),(1275,127008694296791),(1277,118210789040275),(1278,135254360244374),(1279,122601385640006),(1280,140204511772897),(1281,60480052568102),(1282,33539064520742),(1283,16712122597),(1284,1026924081684324520),(1285,172883715272962920245334912622559960162348),(1286,815232903998644316),(1287,1144046262788087982),(1288,314470321470415540720478142508),(1289,262473513614020486333089488900),(1290,391843405828882440),(1291,8855473082259450224692),(1292,8486452634044358377606),(1293,495452588557656105),(1294,123314603042287727302688800),(1295,981897982156111924),(1296,1031424932129702021),(1298,2804215865172004241414),(1299,67627347927110),(1300,99517749035161),(1301,140752589529248),(1302,1062975421309026341),(1303,8523726942),(1304,104465886920839),(1305,140752589611216),(1306,1148541614803345562),(1307,609136019573621941037767655577),(1308,67077793423420),(1309,51682885181459),(1310,34156176231213392105799726),(1311,68916667739741308687400985),(1312,87971199107205),(1314,508966138030661649),(1315,120956212289669),(1318,103366241173657),(1319,1108009217821393103),(1320,8523210791),(1321,1013418780964233361),(1323,15369691284),(1324,141304357847136),(1326,62129185718308),(1327,140200014921894),(1328,125351506649129),(1329,56826191981916165036359704),(1330,123707340300436),(1331,6510329888),(1332,9076843046387410083975),(1333,115461875736729),(1334,69826572509278),(1335,1044961019779252357),(1337,9408911461862038347942),(1338,1013430327111630998),(1339,8523710556),(1340,77380661380308928101482672),(1341,1044958823038181559),(1342,9445863504497972994208),(1343,1040432131183132807),(1344,1107986125593895081),(1345,936845490254913671),(1346,1031423832416747653),(1347,1108016912255041711),(1348,8560104498502420471974),(1349,1040435979809603759),(1350,1040435979809628310),(1352,572019282331623472),(1353,9408965512751395758175),(1354,999899734335553686),(1355,56631627399206),(1356,8855121781692070961176),(1357,140200014946454),(1358,1071978770998018193),(1359,122408425186410819356295234),(1361,119688342092277903713206338),(1362,47832447107091),(1365,77380661105554710980329524),(1366,123709756670112),(1367,12282282134),(1368,8523726910),(1369,114362363740231),(1370,1144034165945630846),(1371,87971199107207),(1372,140200014946457),(1373,815239503753126021),(1375,1153061708312854623),(1376,6752265019837868179496),(1377,140200551882933),(1378,508929300297359377),(1379,508962287257034793),(1380,851280947035054247),(1381,103366241173637),(1382,1148555360443678942),(1383,59380406648868),(1384,1148555359906676919),(1386,91820294275113),(1387,8892375604550803234985),(1388,9408965508355497582782),(1389,14647012062339038109700),(1390,96767761178685),(1391,1112514464434159769),(1392,1040435979809628329),(1393,123314603042287727034376258),(1394,572007736318550042),(1395,22542136057861),(1396,495452590638030889),(1397,981897982156013608),(1398,7584178224),(1399,968373436425642131),(1400,100616052613255),(1401,968371786755506323),(1402,50581561843748),(1403,10773132750418941878293),(1404,34088551653395),(1406,14429905077),(1407,127008962322565),(1408,69825498669088),(1409,55531914371117),(1410,138000857333908),(1411,77380660758732454125559833),(1413,14832099436),(1415,1153053458149802000),(1416,463924642386993193),(1417,463926291654434857),(1418,9076622340863711936647),(1419,140754603065566),(1420,62129185521700),(1421,120960373399685),(1422,123705326993544),(1424,508962286787174420),(1425,454896551404675113),(1426,1080983771162443888),(1427,1148550408748531872),(1428,486444291670548557),(1429,103366375375008),(1430,7584178256),(1431,53332488618001),(1432,103364830945329),(1433,59380540940356),(1434,14899929223),(1435,62129185767492),(1436,15301746755),(1437,69826572492860),(1438,140200014921751),(1439,876636),(1441,14429888645),(1442,4868352778273971311274220911394981),(1443,7248551996),(1444,802217790180640615974389973017),(1445,1031427681043259561),(1446,118211393142934),(1447,1153045214564843673),(1448,6174507067),(1449,753723),(1450,508963389318750249),(1451,69827176046639),(1452,7248552027),(1453,81915763957768),(1455,8295807619419184355405253619171374),(1456,486444287844851717),(1457,262472305868950137102397882384),(1458,277330608654923736974124138512),(1459,72539681652918763341316112),(1460,342311506240749574),(1461,103366375415956),(1463,140200014946327),(1464,87971199082632),(1465,7181475876),(1466,7932955736241568268438),(1468,247725470584791078),(1469,1153061704957354160),(1470,55531578957860),(1471,2150158270771006118223683948429316),(1473,8523702366),(1474,9445881516150925017278),(1475,10268868743),(1476,1153061699789250623),(1477,1148550411634622679),(1479,633898146381262183640384176297),(1480,8892375587506359509128),(1481,572024229395554336),(1482,11342651540),(1483,59380406452284),(1484,140754602655920),(1485,127557309087877),(1487,118203875909655),(1489,1108007568553697430),(1490,13503584177088541343783),(1491,508963388110798895),(1492,12027772588649064611918),(1494,123709823770784),(1495,77077913155334382012825632),(1496,139654822863034),(1498,609138438938101360918879723692),(1502,2150098843603716468584700197396484),(1503,463901001544548359),(1504,122060220457095),(1505,144296838723706290810476723457673614475268),(1506,56631426162767),(1507,1108001519562055830),(1508,968389381894627481),(1509,88255311515560969450618884),(1510,6174695484),(1511,6510329881),(1512,122060220211335),(1513,2040049),(1514,1153045214564835488),(1515,140752589545632),(1516,100616052613267),(1517,55314555074038113164623912),(1518,1040435979809603719),(1519,815239503753060485),(1520,62129185521724),(1522,14832607354),(1523,10847144917140509089798),(1524,6641507992001781465140),(1525,9076798001593969991833),(1526,100066363441206),(1527,508966138030718993),(1528,950343643813716100),(1529,508960090381090833),(1530,87971198992519),(1531,10268844167),(1532,14429511775),(1533,1085468126852743303),(1535,87971199090823),(1536,114362498031749),(1537,8412530547011919970436),(1538,1008906931979452512),(1539,74357719601440899886145702),(1540,12684615772),(1543,824251100920053800),(1544,7896030706402270937174),(1545,815243901531111464),(1546,74357424264358147300638888),(1547,3763487110841554223108),(1548,6752192961143177773080),(1549,16712122599),(1550,14765670469),(1551,936845489248239752),(1552,572024230469156911),(1553,2576128491667288936085707345477676),(1554,124809335308436),(1555,76773541869103828330864680),(1556,15369732306),(1557,125906229543045),(1558,1035925232349929606),(1559,8855419053362740609158),(1560,140200014946439),(1561,53332421566496),(1563,2576128490155799620174094440783916),(1564,722987208043732522256977526788),(1565,69826572509251),(1566,131957301805245),(1567,1040424433796546693),(1569,14765670533),(1570,53332488618009),(1571,887312492832915590),(1572,53329870921750),(1573,15369142419),(1575,67074706038837),(1576,9445881516150320775343),(1577,1013431976714674336),(1578,3691421716),(1579,8560253110688288637014),(1580,1148555908722868372),(1581,423386197419933718),(1583,1108018014988288207),(1584,1071983720276615337),(1585,9445881521099398504670),(1586,69825498636355),(1587,1013431976714305617),(1588,87971199090697),(1589,5839020054),(1590,262460819671553603842240454660),(1591,810731505945059460),(1592,9445881516150522241214),(1593,77380661402822527587860628),(1594,15369732244),(1595,10268885140),(1596,1040449725517054102),(1597,55529833930793),(1598,15369650324),(1599,1040435979809603750),(1600,125905088446524),(1601,1107989424464371881),(1602,887308094383890564),(1603,92919001432212),(1604,10268868741),(1605,8818588628804915822788),(1607,129757943210148),(1609,968382234062151812),(1611,17181909223),(1612,123153825849411),(1613,72544367756494956485935258),(1614,1319590975911280644),(1615,131398552535110),(1617,1026919678671167540),(1619,2028404386586195586886435954900998),(1620,135254830145734),(1621,1108007568553951367),(1622,122060220711065),(1623,1108003719927357575),(1624,1040457421293019305),(1625,15101255815),(1626,981897982155882520),(1627,14430101639),(1628,125908846813337),(1629,1080987620258488526),(1630,391843406298685460),(1631,423386197889835033),(1632,262460819745340580137078677510),(1633,15503909014),(1634,135802303979684),(1635,67076383744045),(1636,815249400700018821),(1637,8449626711987856973988),(1639,391858251249369095),(1640,1153061707037786223),(1641,1008926177124515936),(1645,631424986976139899957829845014),(1646,945863683820478524),(1648,1130538761300140182),(1649,572019281996030039),(1650,262474421489161483201370275844),(1651,69826371133527),(1652,495452587550883862),(1653,4058770141607484596265),(1654,572013781216305199),(1655,122060220588179),(1656,454892702778335252),(1657,2150175607069896720337864199553028),(1658,968389931113570457),(1659,1144013267573112852),(1660,572024230469533775),(1661,8560329705974398263431),(1662,119687567288493311217205314),(1664,132506520756388),(1665,14765203589),(1666,120960239321221),(1667,391847256133115929),(1668,463904850170945558),(1669,572013783364001814),(1670,69825498636350),(1671,103366241026201),(1672,463901001410486280),(1673,1085497267938148548),(1674,508963389318815791),(1675,34156176199688194714189870),(1676,810732055700734004),(1677,7248535643),(1678,8523710561),(1680,16711983319),(1681,15089828501747556081668),(1682,463901001746030614),(1683,17181909221),(1684,1652879341253935148),(1685,2804215876716876439558),(1686,279808000370424893023302664236),(1687,486445391383273513),(1688,38387490341792246518718486),(1689,21103705478206154725143263955883868206),(1690,3800452665381587591193),(1691,508963389520125993),(1692,314467601055266492132563820548),(1693,53332622925904),(1694,8523710524),(1695,62129655373872),(1696,418872699906048006),(1697,8560325195776425787526),(1698,574473998380395573308752715798),(1699,572024229798355023),(1700,7248240693),(1701,5172633493308612027649046307143830),(1702,1112516666678870180),(1703,1143998428126150782),(1704,1035927981732978822),(1705,8523427186985137373320),(1708,508960090381033489),(1711,9113637413006729183379),(1712,495452589698260999),(1713,436871705521209361),(1715,1044961022799421573),(1717,22541666254865),(1718,114362498449417),(1719,127005875339414),(1720,100616052613256),(1721,1031449124270817376),(1722,8855450587906115731568),(1723,391835709717291015),(1724,9408884439714383716527),(1725,29140413947945),(1726,2150187984958800258231751212867623),(1727,238718270792957957),(1728,114362363207689),(1729,124807321936022),(1730,1044962122512277657),(1733,9408884439711296618665),(1734,9408920465212465315952),(1735,6752319061932744146996),(1736,684626314707345432),(1738,1044961022799741061),(1739,129757741392036),(1740,15504023716),(1741,1044962122512277637),(1743,32989308690452),(1744,70126220505421030774726681),(1745,8523080338336983064600),(1746,51683154124822),(1747,125908712800453),(1749,69825095983126),(1750,571987392802971689),(1751,1008890439170834528),(1752,14765744276),(1753,55528894382085),(1754,123615875086324775648419849),(1755,1080948033208762480),(1756,132502493905049),(1757,436896996301938708),(1758,3579060193706555678737),(1760,495452587550908438),(1761,97315973308454),(1762,122106193731488467680346156),(1763,2251609936497372893390938084573223),(1764,1035911484024823841),(1765,120957017727124),(1766,810731502320386081),(1767,50477338941852881355218966),(1768,4685981958108659130390),(1769,62128917159968),(1770,508963389520404559),(1771,70126147137333933349601433),(1772,262474119405294048980687765580),(1773,572019281995980887),(1774,6641516999201841528884),(1775,12282175624),(1776,125908041408665),(1777,125909249368228),(1778,8043730788922128744582),(1779,115462076792969),(1780,65965089389670053909351535265074847765),(1781,127557309071495),(1783,6678405983749633261592),(1784,132505782591621),(1785,463922444504342535),(1786,131949919002691),(1787,4058747614811174461495),(1788,4685972942114318180374),(1789,4685936913317299150873),(1791,262473816140654823666065154054),(1792,495452590638030895),(1793,2292182176090692842454464659079174),(1794,123158994124948),(1795,810732054760554512),(1796,8449622215535994978509),(1797,13758783636),(1798,9408843898519966613556),(1799,262469283111634195767028449286),(1800,463926289976598566),(1801,2150170653798176453410861072367660),(1802,62129185398825),(1803,16711950505),(1804,1153045214564933792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742138 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195a248ce09143d 0x2fc25384a98986 0x30c32b40bf8176 0x121c24484bf06b6) (w 0x15143338473017e 0x30e333811e817f 0x16e208fc5d310b5 0x16fc68e435b9a06)) (q (w 0xb1c4bb45398aba 0x121c6218be8858f 0x124426d8083127e 0x163e333847312ba) (w 0xb222d1c00f017d 0x1ec432b860f045e 0xefc2618e0d0b0a 0x199c2398caf1956))) (q (q (w 0x12ec3a042c987da 0x168c16487991886 0x26e2164c54508e6 0x287c6d38485082e) (w 0xeec2a284730592 0x14e2164c66708e6 0x163c05f87e51b4e 0x199c16387f30186)) (q (w 0x33ec6cd879908e6 0x1514164858715ae 0x15145c587f2817f 0x132c01a848a8187) (w 0x16fc2ea8a770372 0x161c2a2885b0ac2 0x30c2398399058f 0x21f205fc2c9017e)))) (q (q (q (w 0x44c3cc40c39c1a 0xeee0d78de28593 0x287a245c66b17d5 0x137a261c45113ee) (w 0x14e62068a1f08a2 0xc4430d8c7d1945 0xd5435981610bbe 0x148c27487f30cc2)) (q (w 0x14ac0b4816d0f26 0x136c25f84c10fca 0x1d043f1853908ea 0x1fbc16b84cb0886) (w 0x163e26d87f48a73 0x1aec63145a38a72 0x1e4c08483e08b73 0x32a2314c66702da))) (q (q (w 0x196e33382d70862 0x196c50f86290a55 0x103416b84cb0886 0x16e2314c5a30fca) (w 0x13a43f984df097e 0x110c31487e30a46 0x14e420682d70996 0x1f1229cc5a30fca)) (q (w 0x1fbc0e181cb1b72 0x15743f385c1152e 0x1fcc3228a770b7e 0x122c3ee80c307c2) (w 0xf0c1e484bd0212 0xb5c26583a5052e 0x32b429c87e9081a 0x326c35940c385ae))))) (q (q (q (q (w 0x31121e4c66306aa 0x30c3c984cb0886 0x1f9422883bc8187 0x10d2061c40d0186) (w 0x14c426d8a1f06aa 0xc4444243bd881a 0x1e4c1aa81611a32 0x311426084bd02d2)) (q (w 0xef43f284df0a56 0x103416b84cb0886 0x187c1438c2285af 0x2d4c3bd89eb0b8e) (w 0x163c1f287ef142e 0x9144db87e509b6 0x1fcc33e892114ee 0x1fa406187e305ae))) (q (q (w 0x110c3f587df0a72 0x175442d40c38996 0x16fc2e0836485af 0xd9626b87e48623) (w 0x287a1dec44b0a4d 0x10cc24283950a16 0x11cc061835b094a 0x89e1138bbe86b7)) (q (w 0x10ce2858511143d 0xa640bc80990051 0x9de13b83d28053 0x15142c582790b01) (w 0x18243078667076a 0x12f61cc83d284f3 0x2fc20bdc46702f5 0x10cc252452780fe)))) (q (q (q (w 0x3743cc45318212 0x11a42d382a88a73 0x16060e18a968553 0x163e2528b350591) (w 0x1a922d1c16f0ef5 0x346409c45d58be6 0x14da039c073001a 0x1ca2f9c53b0186)) (q (w 0x198c36e407382ea 0x183e22189408c13 0xc0a314c3bf18f1 0x196e33582c5022a) (w 0x129421980e90825 0x11cc1db800d0026 0xe5421946778232 0x4341ad84a507a6))) (q (q (w 0xd6e1db867700ea 0x14c233bc0e3148d 0x15042b983a50826 0x25bc06e81cb0fce) (w 0x22b43e287990fd2 0x11cc1ad808900fe 0x1e02298c7dd0212 0x22b43cc8531058a)) (q (w 0x11cc1ad808900fe 0x1af42f945318212 0x377235fc4ff0d3b 0x5d409980dd06b6) (w 0x29b2298c1090a62 0x464314478189c2 0x138429885d68c53 0x175c2d287e48baf)))))) (q (q (q (q (q (w 0x46416445a58976 0x90612085548233 0x357a164c5a511c1 0x46414b84a70982) (w 0xd6c1cd87990b1e 0x11cc24382c908e6 0xbd415b8dc68233 0x139461b8ab105e2)) (q (w 0x46424442c99312 0x1ed4351411988e6 0x155616487b886b7 0x46623984130231) (w 0x1fac3ef80eb0aa9 0x1fa450587dc8aab 0x155425386670cd6 0x14945c98b0109c2))) (q (q (w 0x5b44908327065e 0x132c26e87e50cfa 0x1e4c23987eb0fbe 0x27a22aac3fd0a62) (w 0x178450885d10a82 0x199c55884710fd2 0x1c4c61b875f01da 0x139454f82c9094e)) (q (w 0x29dc4c4824509c2 0x11cc24787eb0fbe 0x135c49085310f26 0x9b43eb833c8593) (w 0x1c7433e86a5145e 0x13845e744718e6e 0x1f7433584a70b1f 0x1e4c1fe84730592)))) (q (q (q (w 0x2e4a1fec7e50a62 0x1e4c33e83fd02da 0x11cc45a87e50a62 0x1696361825287fb) (w 0x14b43f784610cdd 0x1f9c2aa87eb0fbe 0xfb423983e90922 0xfb40b4812687db)) (q (w 0x3ac06585310f26 0x37321f6c11907fa 0x1f9409384618a62 0x1e4c1fe80eb07da) (w 0xfb608c80cb0a62 0xb221fec0130d19 0x31142758a770806 0x19ac3ee84cb0a4a))) (q (q (w 0x49c0758473094e 0x1e4c0b681190196 0xdc26442c98a62 0xa5c1648037890a) (w 0x11cc25284a70c86 0x5b409380eb07da 0x4641fe80cb0f26 0xb261f684330a62)) (q (w 0xf9404d80310cdd 0x5a40b580610ef6 0x14c43c981270252 0x3ac44140318196) (w 0x1f9408c8a1f0062 0x692018c3ed0592 0xb243f280310a62 0x4660a08af28063))))) (q (q (q (q (w 0x69601886bf0fe5 0x119450f86871381 0x14cc218845b0986 0x198c27f86bd1952) (w 0x2e12164c0310fe6 0xb241b243ed8d76 0x144c3f944338996 0x12e626d84b88923)) (q (w 0x130e1cd8c931985 0x17e03a83b900bd 0x132654889871a79 0x380a299c109111d) (w 0x1a5434b8635044e 0xcb4158891101a2 0x8ce119841a844f 0x1f8c20dc0d50f35))) (q (q (w 0x1f5c1368d288aab 0x13b434188630baa 0x841c945d78cfa 0x19a41dc85bc8043) (w 0x11f623e89128773 0x19cc333c27b060d 0x2daa337c66903ce 0x11dc32b831901be)) (q (w 0xc6615e85450cd2 0x157c12c80df05c5 0x15140f382350366 0xc0a339c319057a) (w 0x19a433982bd0176 0x157c12c82e28607 0x2ec43a842598366 0x35e433780c50cae)))) (q (q (q (w 0x207c1818259046a 0x19a400983190ce6 0xe22181c2bd0a8a 0x6dc18cc561134e) (w 0x15f42bd81e90716 0x19ce33483030a8a 0x6dc346c1530eb5 0x12042b043198632)) (q (w 0xd6432b81b304b2 0x19bc1838a0f0d4e 0xc640f4881f00b6 0x19a418182bd0a8a) (w 0x188c1e842598ce6 0x359c1cc838b0aba 0x151433982590772 0xefc2de42598606))) (q (q (w 0xd3463f43038cd2 0xc1e12c8579057a 0x8d45da81e70ccd 0x260c18382bd0cd2) (w 0x19a406f82bd0636 0x25d20f3c1110a8a 0xc6e1ab88b70366 0x19a40f4858504f6)) (q (w 0xaf45ee83070a8a 0x1a340738a2084f7 0x79c12c858704f6 0x96608e8a7e83cf) (w 0x122213dc34f06e5 0x1a2a183c47507fa 0xfc21dfca0f045e 0x2baa240c0dd01c6))))))) (q (q (q (q (q (q (w 0x37ba2bcc4db09ba 0x55c17e458581be 0x17e0f4805f15e2 0x147c0af88a50a2d) (w 0xfdc1c480a10286 0x1204042868d0716 0x4d409c8a4101ba 0x8ac114805f1986)) (q (w 0xe6416b405f9ade 0x55e22e83da8143 0x1044d142d7872a 0x2cdc3f740418086) (w 0x35433845178fce 0x2b9c6bb86cc8b7b 0xb7c16081528ccf 0x22420dbc2e5036e))) (q (q (w 0xbca337ca97174a 0x1aca338c2f117ce 0x19ce33d8635193e 0x1a2e431826d145d) (w 0x181a28ac6bb0a29 0x43c60846078d7a 0x161607285848d4b 0x29ba353c5a11b09)) (q (w 0x1a1c4ac471381ce 0x1d6e08d88aa8e3b 0xc6a23cc479127d 0x32e41b1431b8696) (w 0x4f6332813c8697 0x1cf21b1c5b109e9 0x1b0c49744f5820e 0x11c65c184708e7b)))) (q (q (q (w 0xd141ab88bd1511 0x47a1a2c1e115c2 0xd6417c411f872e 0xaec37c83e685f3) (w 0x3cc07780f51a46 0x6fe36f81be8577 0x7fc11f823b1a79 0x90c4a541918322)) (q (w 0x2d7a11dc32b1a7a 0x34f21acc3e70cfa 0x2f243b446f9865e 0x1a523afc38b071a) (w 0x14f23d8c67f0962 0xbfa1e7c485079e 0x2de40ff42ff86ae 0x185421183628f73))) (q (q (w 0x28bc2918a1104da 0xc2c17847f190c6 0xf2c24c42f1861a 0x7b2186c0f51316) (w 0x52449041ed884a 0x10845174147828e 0x39409d41498846 0x9b42ba43cb810a)) (q (w 0x13ec70c47f584ca 0x215e1d189dc903f 0x2be242dc1cb10d1 0x1b1c15b80b70626) (w 0x90c5e586e90da2 0x15043708b330046 0x11d426d8c288047 0x17f445e8218816f))))) (q (q (q (q (w 0x15ac4584313835a 0x15ae07a8dfb09d2 0xab242fc2a706f5 0xddc125845914fa) (w 0x277a43bc34f06f6 0x14343564885869a 0x65436a48a58d0e 0x23262c883c09157)) (q (w 0x230a470c03f0081 0x29e23e0c94b0f82 0xe645a248e58d76 0x2872477c5451b32) (w 0x241636686d519fa 0x244e23a84db1125 0x1b5c0a0c1410449 0x43455b46d788ee))) (q (q (w 0x24fe1b786ac925f 0x25060938db50259 0x138c1f38ae309a9 0x237a26aca1d09ce) (w 0x223c450805f041a 0x17e08386bb02ea 0x1f7247fc46511fd 0x23241e9405f80be)) (q (w 0x1fc68180c307b6 0x14c40828d190736 0xf4c2cd85ac820b 0x334457445ad87b6) (w 0xe641ca87e7002a 0x2392464c1cb0b5a 0x23243f485910dbe 0x23261aa85150d76)))) (q (q (q (w 0x110c23485a30a55 0x38c06e87991192 0x1f140ba813309ae 0x1f9430986bb1556) (w 0x41628a810511fe 0x1c822d1c0c3090d 0x80c3f481c31bce 0xd0a464c0611a22)) (q (w 0x73457487150332 0x23921a1c1cb0402 0xa0c1a187e90b22 0x14c43f187df0502) (w 0x17c46486990c26 0x3744b787e70b46 0x1f143cc80b308ee 0x22403f80751c0e))) (q (q (w 0x5f41ec428380c2 0x2c0c69e43438d86 0x51449043d98b9a 0x13a42668ae50a4a) (w 0x168e274868a828b 0xd6e2a08a1106b5 0x295a464c5310fc5 0x1db247fc91f1332)) (q (w 0x2a5c12282f10f86 0x1a54348866f1122 0x19cc3f387dd138e 0x1fac1aa88ff0236) (w 0x3ac29887930866 0x11cc25183a5123e 0x1fa401887f30cc6 0x149429584210e82)))))) (q (q (q (q (q (w 0xc43f984330a26 0x2a4c30f446188c2 0x135c6ac46738a46 0x15144d847c38ef6) (w 0x18743f385bf0b16 0x15f247fc2810156 0x162c2a28d9915aa 0x1b540b68d7692a3)) (q (w 0x2d640a8862115c6 0x25663ef87eb0b82 0x28ec4ac89510fcd 0xd2433086b309c2) (w 0x8ae3f1822b0d12 0x35dc4a086d90da9 0x28ec310852115c6 0x5142748d171312))) (q (q (w 0x8ac3f985e90bce 0xa943e288ff0bbe 0x1f7c3f583090f86 0x8ae3c982810fc6) (w 0x3cc07786d91209 0x358c2678171107a 0x22f415087c50ef6 0x1f7c3f587930456)) (q (w 0x3762115c2810fc6 0x135c34886370cfe 0x1fac3108447088a 0x117c05643098fde) (w 0x2141e984550186 0x23c434e40858732 0x5fc48c40ad8fca 0x117e23087e488ab)))) (q (q (q (w 0x66433f89230139 0x170456789c70d2e 0x1a2629687f28a43 0x1b4440185eb0155) (w 0x2741c987230e4e 0x1a5c0c981990d02 0xf742e08acf138e 0x28940fe81ba813b)) (q (w 0x18dc28b8551092e 0xf7430985490c6a 0x145e6bb85c10f12 0x17ae0fe814f0259) (w 0x28944a0872b0041 0x125a34ecd7716d2 0x2c6431d85eb0376 0x145c51c869d0a9e))) (q (q (w 0x27421987e31386 0x1f7c3f583dd0f12 0x17ac59d409d8b82 0x1c3431089e714ee) (w 0x213436a876d07ce 0x17043ef87eb1386 0x18821eecd770332 0x346c0fe87110e1a)) (q (w 0x1cbc0778a3b0256 0x35dc1ee83ad182e 0x2742e087df0fd6 0x12443a040ef8332) (w 0x346c16c43dd8062 0x2df434e89c31476 0x35dc0778acf1632 0x17043ef87eb013a))))) (q (q (q (q (w 0x2763f483dd0fc6 0x3be23081a50fc9 0x12620d2c16d0139 0x18dc33f86810576) (w 0x1c3421185211336 0x1fac0a880ab0c42 0x3bc3f185c10fbe 0x2802077c09d02d2)) (q (w 0x26741908a390cf6 0x1a240a8c6610d7a 0x1fac077828d0ef6 0x2740b487e90fbe) (w 0x3be3c981a50fca 0xaee3ef87eb0a59 0x1dec15d81510fe5 0x2740b487e9051a))) (q (q (w 0x5463c981a50fca 0x1c3c3a1816b0899 0x54431081bb0e1a 0x2740d280ef1a36) (w 0x17043ef87eb0f26 0x14d458587f2813b 0x3be3f288f1015a 0x1384077851b0a41)) (q (w 0x2742e087df0fd6 0x1482077c70d0886 0x219434441518e1a 0x1f9447881510996) (w 0x108c22180ef0612 0x1f7c3f580ab0c42 0x232404e85c10c26 0x3dc17940ef813a)))) (q (q (q (w 0xc8413d88030fba 0x6640fb87f30d02 0x29dc4e388310d2e 0x17043ef87eb159e) (w 0xa343bd817f0502 0x27429887e301de 0xf920d2c4d702a3 0x5fc432889b09f2)) (q (w 0x9ec15d87f284f7 0x54426581a50fca 0x274077828d0ef6 0x132c13d836481df) (w 0x54607788cd0fe6 0x6962e08ceb0155 0x381c0fb806f07ad 0x1a04696870d0c42))) (q (q (w 0x28c0a889c70cfe 0x7d433685ab0fbe 0xe4430985490ace 0x17042a581931666) (w 0x1be07781d3034a 0x23c435f80510121 0x110c05683d107b6 0xa345f786210fca)) (q (w 0xe443f9806f0ef6 0x19b42d58b33119a 0x184c0fa854903a6 0x1be07785670b82) (w 0x193428188b5143d 0x1af438e86ab0d5e 0x3112051c34f0cca 0x2c5a056c3ff09a6)))))))) (q (q (q (q (q (q (q (w 0x248a0a8c6bd09fe 0x1fac05685c116b2 0x2afc69a40ad8fbe 0x5443ee87e306aa) (w 0x2b43f286bd0146 0x6940cc85df0bc6 0x2ccc46687f30a96 0x1bc3c980ef0b82)) (q (w 0x2b601887e280df 0x249a077c3a10919 0x54632888b9005a 0x34f20d2c1a7187d) (w 0x339c23885d50c2a 0x134c26684e90cfa 0x14a45c987370ed6 0x159c17387df0fd6))) (q (q (w 0x134c26684e90cfa 0x1fcc0b684e90a4a 0x7de36188c083a7 0x245213dc7e50fde) (w 0x164462f85450d86 0x137425c85fb0cd2 0x1f943f7827b0186 0xb6629687e684f7)) (q (w 0x22e21b2cc9d07dd 0x22bc1f488b51302 0x15146cc83990b16 0x159c3e2809d0fce) (w 0x26fc3cc409d8c26 0x32c405b83b9077e 0x19a42a28c6115fe 0x184c04e82d90b32)))) (q (q (q (w 0x1fac0e987e504f6 0x2b409087f30fbe 0x7a43cc41d38fe6 0x299452082fd01ba) (w 0x1e4c4788107069a 0x1e6213dc7e503a6 0xbf416281e90956 0x19a443183370602)) (q (w 0x14c413d87e309d2 0x41c0e987930fe6 0x22840e9c1d30f26 0x93c1e6427b83c2) (w 0x362c0d482191aa6 0x93e0f08cb10b1a 0x1edc6c581a51b1d 0x74c13d824f0b32))) (q (q (w 0x27fc35941a583c2 0x4f2127c64d08d6 0x74c03787ef0b22 0x4f213dc1a50f8a) (w 0x1ec60f43018b0e 0x2b1411581b90ef6 0xcc3f28255081e 0x2742ae88af031a)) (q (w 0x15143e283991b32 0x1c72019c7930fde 0xc04019409d8d7a 0x69413d87e703a6) (w 0x369c6658a1e8457 0xe8626b8c448603 0x9ec3f3858b0455 0x8d44b289568457))))) (q (q (q (q (w 0x157420b88ae879b 0xf321eec3991bae 0x162c6bc85450142 0x17e43f683a5049e) (w 0x74c334858b07ba 0x1f9c2a287e3034a 0xc02115c22b04f6 0x93e3438965036a)) (q (w 0xed4706845d1735 0x1bc3f780930b22 0x74c3e280bf0fce 0x1622049c22b034a) (w 0x74c1158093104e 0x339a049c1d306be 0x307459b40bf942e 0x74e00e8ce4834b))) (q (q (w 0x8ae26986e30a45 0x9ee64384ab0a71 0x1f9a180c477030d 0x33d4245435f9472) (w 0xe0c42a43cd869e 0x11843f143838d76 0x13a41c187f287cb 0x149427084610fc6)) (q (w 0x1fbc0b4852b0886 0x5d43c984d71ab2 0x2a1c1c1790ef6 0x12cc05a86cd19fa) (w 0x2b9c6b184cf0a82 0x169c2cd87c50fce 0x14946ac87ef0706 0x1f7c3f5883d09ae)))) (q (q (q (w 0x5a404987e905ce 0x5e43bd81750f26 0xaac2348a82816b 0x19ec3678b268707) (w 0x1aec36e88550546 0x138427487f30cca 0x11c2151c4d7016a 0x19f41158695028a)) (q (w 0x148c17387df0292 0x1fcc02f8dcc87df 0x135c151852507de 0x17e3f783e505ce) (w 0x19946a5864f07f1 0x56c1a680930fe6 0x2fc1f2415982b2 0x184c05a809302b2))) (q (q (w 0x26c127415980be 0x1bc6b187e70ef6 0x152a04dc64b0f8a 0x69c0cf87e70622) (w 0x8dc04d81f50776 0x26e00d864b12ca 0x2a043bd8d630f89 0x193c3cc809b0132)) (q (w 0x2b440758111022e 0x9f41a687e902c2 0x26e33286130126 0x26c0adc4e114cd) (w 0x2fc26a87f30de2 0x1fac0ac84610fc6 0x17c30980b50fbe 0x183c057409b8126)))))) (q (q (q (q (q (w 0xa941618888815f 0x1ec05782990542 0x199408881170f32 0x46c3f180bf0fe6) (w 0x2d41a6815b02ca 0x1f0c049805f0c26 0x26e0b6805f0136 0x41c02f80b505d1)) (q (w 0xbf202fc09b0f26 0x41c446837b041a 0xd0c3f2409b869a 0x116c43240af80be) (w 0x17cc2818a1f0972 0x12e462940b58d7a 0x293c25c4159943e 0x1f9433584730592))) (q (q (w 0x15040d2415b80be 0x30a43f380930fd2 0xb620d2c0af0fde 0x14e3f980530b42) (w 0x1fac540860d0146 0x24c05787ef0fbe 0x69432a815b0fc6 0x28e02f87e50972)) (q (w 0xd5c05a84c90fe5 0x8cc2df85d902fa 0x1fa43e2806f0fce 0x194404980af0fde) (w 0x11d450f839508b6 0x17c3f284b9034a 0x83432380a2841b 0x17c3f284b9034a)))) (q (q (q (w 0x14d43c087f28147 0x1fbc04987e9016a 0x28c22883f3015e 0x1f920d2c05f0fca) (w 0x14a106c05f02fa 0x1f7c3f5820d016a 0x2bc3f7805f0fca 0xfcc0ad87e30126)) (q (w 0x7c0d140538146 0x2d5c132820303fe 0x2d4c38788d10dd2 0x21c453b84010b92) (w 0x132c33e8a170d06 0x5f405a81a50fe6 0x107402987c500de 0x56c3f180a307e6))) (q (q (w 0x17c3f280af0fde 0x24c3f487df0fd6 0x6e4061881880a7 0x2846cc86df11ca) (w 0xa0c082405f8b36 0x14c3ee8b070f26 0x54424240938d76 0xe641e883d70186)) (q (w 0x17c3f48093074a 0x134c388405f8b36 0xd0468b87170d22 0x138c31c82b70bca) (w 0x88c1798ce905ea 0x24e07a81cb074e 0x1fa4050c58b11dd 0x1f7c3f583a50126))))) (q (q (q (q (w 0x1f8c3f3805f0fde 0x1f143ee87f308c2 0x162c019409380a6 0x1e4c04989a50fd2) (w 0x11843f187e700be 0x14c3e287dd0fe6 0x162c2a283dc8127 0x30c1d282768147)) (q (w 0x14fc6148c7d1622 0x14c3e287dd0ca2 0x21b40ff40af8732 0x2d6225828d0c42) (w 0x2141d286b510b5 0x2bc05a877b1c0e 0x24c05187e90396 0x1f9c1cc805f0fde))) (q (q (w 0x1fcc02987c50fba 0x287a02fc4610fc6 0x1aec330873f114a 0x16b2042c3550a2a) (w 0x1e4c22e83950506 0x13842868d35143e 0x72c57485df0d5e 0x14541aa80850fd2)) (q (w 0x11843f180530fba 0x17c03787ef0d76 0x17e3f987c50fca 0x30dc49981cb1c21) (w 0x108c26b89b6810b 0x1f7c3f5806f010a 0x8ac4318ce70b46 0x1f7401887e309d2)))) (q (q (q (w 0x1fa2037c67d00a6 0x8b46a3846b058e 0x21601887e30cfa 0x72c2db81910da9) (w 0x21461b893307ce 0x339c2d187df0fde 0x13a41158863133e 0x1bc3f383990cfa)) (q (w 0x1f7401887e3028a 0x2163e287eb00a6 0x2fc2c580a30065 0x1bc3f380850c26) (w 0x1f1401887e3028a 0x1e4a019c7e500be 0x17e02987dd1b42 0x223c110814b1a31))) (q (q (w 0xcc02f808902ea 0x1be3f280310fc6 0x21601985a7054e 0x350c0f9839b1909) (w 0xa9c0398db90442 0x24e04485a700a6 0x1e4c07a856b18b5 0xcc04287e90126)) (q (w 0x1f9401887e309d2 0xc22042c0530fba 0x1a9c14087e70b82 0x1fbc274805f00de) (w 0x21405f85990ace 0xcc01887e30fca 0x1be35d885e80bf 0x1fcc30986bb1555))))))) (q (q (q (q (q (q (w 0x148a042c03300be 0x1fbc049c44509ce 0x1f9404284d70fca 0x1514178835e810b) (w 0x1c643f783a90682 0x1bd439085990cc2 0xe9c31b86710fd2 0x70c1328049074a)) (q (w 0x88c24e849910f2 0x2143c980f5197e 0x7d402987dd09ce 0x1f9402f87f30066) (w 0x1f7c066806c80bf 0x74093803303ea 0x1e4c07a812b11c2 0x2dfa042c0530fba))) (q (q (w 0x7447080850892 0x1fac619812b024e 0x1e4c07a805f0fbe 0x5b402987dd0fca) (w 0x1e4c62287e50f26 0x17e3f284d70fca 0x17c019807304f5 0x346407189ce810b)) (q (w 0x17c0198175010a 0xcc22f87e28067 0x88402781f28067 0xa7c2ce81a90432) (w 0x2160fb803280bf 0xcc36182310971 0x22740194085810a 0x14ea057c0c30147)))) (q (q (q (w 0x12e428180b582fa 0xcc05786bd0146 0x2be01880a38fe6 0x28c04282bb0fdd) (w 0x21403980a0817f 0x38c3c780a080e7 0x5f4039896f0f32 0x15fa039c033010a)) (q (w 0x1e4c07a8dcf0bbe 0x1f7405787e300e6 0x34c2039c0a300a6 0x1cc16c40af81ea) (w 0x1fbc05187df0fd6 0x172437c4073810a 0xc601887e31846 0x100419c833b145e))) (q (q (w 0x1f7c3f580731562 0x2143f780530fba 0xc2039c0a30cfa 0x1004018c7df0fd6) (w 0x2ac419d83390cfa 0x21450b87ef145e 0x1cc02987dd0146 0x56405b82d880e7)) (q (w 0x28c3ef87eb0762 0xcc03980850fde 0x218c270803302fa 0x2fc3f340c38146) (w 0x12e424b846b1852 0xcc1da83b10fc6 0x30c34f8073074a 0xc451740338146))))) (q (q (q (q (w 0xcec05180850fde 0xcc55884010672 0x28c02987dd0cfa 0x2b2018c0850fde) (w 0x15b431a86a31bee 0xe9401887e9142e 0x1f7404280a300e6 0x604104403180a6)) (q (w 0x36e2029c8bf0067 0x14c45b803304ea 0xcc36182088067 0x103c21884b68067) (w 0x37842d088a907ae 0x7143dc40538732 0x216004803080e7 0x28e1bd835d146d))) (q (q (w 0xa0415589911a21 0x2fe45b8030815b 0x30e2328591037d 0x2e3a082c5fd0061) (w 0x234123414b88ca 0x173458181930512 0x5662028970811b 0x22dc01885551221)) (q (w 0x12da0adc3210242 0x12da0c8c4f90a06 0x14dc29d84db08ae 0x9449141a384a6) (w 0x13742058484804b 0x6fe35e817a834b 0x10ac4688c210ae1 0x3ba106c8630d46)))) (q (q (q (w 0x4bc5ef40ef89ba 0x8de5e9885c825f 0xc841ba83371269 0x72c1b482811646) (w 0x165442487d9109e 0x2f4c33c8d271146 0x93e4dd883e848f 0x23f411b82470d82)) (q (w 0x2fd211bcbd3100a 0x3fc346424780ea 0x4d413bc24701ff 0x934123868d01b6) (w 0x2f4c11b80db8062 0x9ee7078b10846f 0x221211bc175046d 0x2f4c520868d058a))) (q (q (w 0xa0e11b817515e2 0x1a3403f8db70275 0x2bc45e982830202 0xb8211bc23702ea) (w 0x23143ec42838196 0xa2624785a91a42 0x20cc14fc4e9179d 0x23f442e82890547)) (q (w 0x136c5eb8b248513 0x19e432381a5079e 0x20fc0d2c6c10cea 0xc45e987a70512) (w 0x325c42742bb846e 0x36345ea8b24858f 0x144c67087ae8593 0xac40e582f301d6)))))) (q (q (q (q (q (w 0x1a438342d98cba 0xac44aa87d885d3 0x235440282c701ea 0x228c3d388d31066) (w 0x1adc127885c858f 0xaec11b81a5058e 0x281417441a597a6 0x8042d7823f1b5a)) (q (w 0x65c69783691646 0x65c2cb423f8396 0xa2614487a6849f 0x694144817d107d) (w 0x299a144c23717a6 0x23f415dc85d09d2 0xb1e5e981a502d2 0x2f4c16389ef107d))) (q (q (w 0x93c3ec42c78cbe 0x20cc4598d211092 0x2f4c3d3865f058e 0xb1e1448031046e) (w 0x228c0b486b70575 0x385c41f85a91066 0x1e9c3a680308577 0xa24163880502d2)) (q (w 0xba65e981a5046e 0x2172178c65d1835 0xbc442782d9047e 0xba44198d211092) (w 0xb1c40282bb0fb2 0x2f4c3d382890062 0x9ba0d2c237034a 0x99c2f781cf04c6)))) (q (q (q (w 0xc945a842378676 0x99e2658924847f 0x135c4928b950fb1 0x6340658c811092) (w 0x1e9c158894b05a2 0x1f84246426f936a 0x9ba144c4cb0d1e 0xbac246426f865a)) (q (w 0x136c55683c30577 0x246c5d642c7865a 0xe5415d42d98302 0xb1c16c8b2509ba) (w 0x60442e867d065a 0xb2426d889a8577 0xaec52c8a2b1b1a 0x372a15dc83f0302))) (q (q (w 0x1e9c26d818102ce 0x296451582c8858f 0x132c48542c9907e 0x604174cbad05b3) (w 0x1d46db42eb8cfa 0x13741ca83d3091a 0x21741758b2508b6 0x60415d82c70592)) (q (w 0x26d43d3826f107e 0x9ae26e826a80eb 0x934577892f0d19 0x2e45ff868c84df) (w 0x60412688cf0aae 0xb455942bb8062 0x1a5419082e31316 0x132c228885d0cfa))))) (q (q (q (q (w 0x11d42468b250592 0xe6c077865508d6 0xb1e28c80e7110e 0x18f431d8ccf0619) (w 0x172c37085530bae 0xcbc1718a77031a 0x107433e86950642 0x21241648b2510ba)) (q (w 0x132c26d84dd0722 0xb0405281db1896 0x214c163868d01be 0xaec3d385190062) (w 0x44c44142c780ea 0x22d426d8b2505d7 0x1a32178c47b014a 0xb1c41982f11686))) (q (q (w 0x28d2163c0750062 0x296416484c509b6 0x12f442442c98a32 0x30dc0b285cb009a) (w 0xcbc3518683066e 0x110434a8a770bbe 0x2eb4282809f0996 0x2c944e9841d0766)) (q (w 0x27e33e882110a6 0x32c3c5816b024d 0x136c556848708ce 0xbc607a88b5013e) (w 0x27c27084dd0a69 0x11ac23a849913a6 0x3d4164885d05e2 0x1e9c1638cb31066)))) (q (q (q (w 0x1f6204fc0750576 0xecc1e842bb92da 0x27e0be809e858f 0x21cc17982650e35) (w 0x100c34888310d2e 0x139c2748b6705e3 0x5b45e7852b1866 0x1e9c07a885309ae)) (q (w 0xc2604f883f1066 0x2f3c186c0cd19e5 0x4ac093801d0e02 0x214c1848171107a) (w 0x20cc3d380f51042 0x9da00ec09f107e 0x233c0ba8135049a 0x7603a8031003a))) (q (q (w 0x2cd213bc17504dd 0x9dc3d3868d0b1e 0x1b5a13bc0311686 0x20fc13b80df0226) (w 0x27c03a801d0062 0x4b4108852a803b 0x32c52b4075876e 0xd544b2831e813f)) (q (w 0x2b241894211846a 0xcb426b892a84ef 0x36dc09a43099366 0x5d4083831195e2) (w 0xc7e18480308627 0xc41a0c2af1365 0xa8a1a1ca9b114e 0x21744dd803115fa))))))))) (q (q (q (q (q (q (q (q (w 0x20fc4028343100a 0xa8e40283130f4e 0x22dc1b686b10151 0x39c6158acb05c2) (w 0x358c3c58b0f00f6 0x1e9c15e89530fb2 0xaea054c7a7063e 0x1e2c184803112a6)) (q (w 0x1a34054816902f2 0xa8c07581170222 0x20fc40283130f4e 0x58421e815c8153) (w 0x2a600e80a88547 0x65c36384090eb9 0x23c67b88471a7a 0xc406a832d0b2e))) (q (q (w 0x22dc1ab8a8a8577 0x30ac56589830b56 0x270c15d82bd01ce 0xf6c16483a510ba) (w 0x119c0c1807b1802 0xe6c00d81f51042 0xd345468a1880f7 0x4ac01880eb110e)) (q (w 0x1a40b5800d0b7a 0x1ee0fa807b0f16 0x5f416482bb10b9 0x26cc2cb82b5032a) (w 0xfd215dc0311042 0x28240a14313856a 0x5940ae88b709f6 0x45c17e805503ca)))) (q (q (q (w 0x7d42a4834d02fa 0x13c1e940558d1a 0x16c1e9414380ba 0x50c17e804d02bb) (w 0x2dc1cc89d3063f 0x1a3402a88490636 0x1ec15d81f50172 0x16044244055900a)) (q (w 0x137419b80c116ea 0xa5c42e884f10c6 0x22b404184e1074a 0x45467789fb0b12) (w 0x1ee239866b058a 0x2d0c018824f1091 0x2dc45a8b248577 0xc3c03d868d0576))) (q (q (w 0x20cc3358473149e 0x302202ac80500aa 0x22f424383730996 0x1ee23b813f017a) (w 0x1ec1518d7502c1 0x217423b88b502fa 0x77c34682c511c6 0x1a3203dc34d05fa)) (q (w 0x1f6403d81170222 0x5ac529878a80f7 0x2eb409389010782 0x19f434a84cb1032) (w 0xb2442e80d5065a 0x46c4a980310736 0x5f4040800d01d6 0xd6c11688d0817b))))) (q (q (q (q (w 0x134426c863f0566 0x150449082d107b2 0xcb442e88490cfa 0xc416483bb01aa) (w 0x5f4410885312a6 0x784427834d1b06 0x1d6a09fc0bd155e 0x20cc33585011746)) (q (w 0x1f6403d80bd027e 0x1a3202ac80500aa 0x2bc418889d50202 0x1543d3407b8302) (w 0x7440280a900f6 0x105c2ee401d834a 0x11943618a3280ab 0x2f61968d3c80f7))) (q (q (w 0x245a09fc4dd03ed 0x12341e0802b0b22 0x119400884db1a0a 0x147a0b0c39b001a) (w 0x8c40b042a38762 0x7403d813f0d86 0x4840df808a82c3 0x32d40c080a28463)) (q (w 0xe2c0a583d30462 0x5400b80c30712 0x19941a7871d18e2 0x26a061c4650d86) (w 0x1c2a04dc6c30302 0x2684265834d0d9e 0x52c04d808b0306 0xe241c5851f07a6)))) (q (q (q (w 0x5455a80170cfa 0x26e06184650d86 0x300a061c6c317ad 0x13417e4231857a) (w 0x5f4061404f809e 0x136c0fb409b8136 0x26e0b0801d0136 0x454649838b07a1)) (q (w 0xe241e840c3823a 0x20c14b8015002e 0x30e3358a7b0186 0x4544fd8083052d) (w 0x220c00a40838cd6 0xaee335811d08f2 0xde401883211249 0x268419b89370996))) (q (q (w 0x22c43181830556 0x138427f89ed0eb2 0x1ce43ab838b0eaa 0x169c2cd85910ebe) (w 0x1b0c06180830712 0xaec173866b08ca 0x58400e81a50136 0x26e19f80308107)) (q (w 0x20e00e813f0105 0x4f2061c5bf0179 0x1c5c19e413d862a 0x58612182d4827f) (w 0x2d2a0d2c32b1a7a 0x1714551424384ee 0x25419783271422 0x20ac2a0852b1242)))))) (q (q (q (q (q (w 0x13a433e8809105a 0x90c57e84eb09ca 0x12840b685a7068a 0x174204ac2e709d2) (w 0x90e201844f130a 0x32c53b852b099e 0x1524190832f16d6 0x25461388c50d2a)) (q (w 0x5b44c484e909d6 0x19f434c8031003a 0x1dc5fd409589ae 0xaee57e879a84ef) (w 0x8ac3f842c989d2 0xcbc193814514ee 0x51626b867d1242 0xe1401882c90576))) (q (q (w 0x218c56e89208577 0x5240b782428593 0x29dc2918549048a 0xc8415389ad1412) (w 0xc400e89210592 0xaec26b81750a4a 0x138401985ba8487 0x7401882bb0486)) (q (w 0x8840d5881c8067 0x90e15385a70112 0xca15dcdf10c5d 0x12ac1184033812a) (w 0x191c3bf409581ca 0x155c04a831b060a 0x15454382ba812b 0xdbc1b588b708ea)))) (q (q (q (w 0x2b7c443824d1992 0x1dcc1388a4d0696 0x25408581010486 0x246c0c34055857a) (w 0xb841908c83037a 0x1dcc06280bb11ae 0x25615e82ff00b2 0x150468589230aa5)) (q (w 0x63441c84d909a2 0xb8441b8a8b1242 0x39c6158321116e 0x203404a801b1596) (w 0xd5c075867d1076 0x2d0c3b9401b857a 0x16400d8829022a 0x301200dc2bd05fe))) (q (q (w 0xaf400d83331596 0x16617b8c048037 0x300c49084cb030d 0xe6c0738cdc812b) (w 0x191c02c8321180a 0x1dca00dc0310036 0x132c58d809501be 0x191c17e81e50d2a)) (q (w 0x22dc3158357102e 0x19f415e83210666 0xa044ca878480b3 0x70c10081ff00d2) (w 0x9dc3e7834d05fa 0x33140c688d70ee6 0x2541a68304812b 0x6c02c8acb00b2))))) (q (q (q (q (w 0x7401980550f3a 0x6e01882bd0106 0xdd446d86df1859 0xcfc0aa8a9a8067) (w 0x16642080558012 0x1d9438885cf0df5 0x15bc2b984270bea 0x1a545a986350cfe)) (q (w 0x209442884d70d2e 0x974545805510b2 0xaf40e188b706ae 0x156199832100b2) (w 0x5b409380390505 0xaf452f81070f52 0x1541ab82fd01d6 0x25d202ac0590666))) (q (q (w 0x7404180550072 0x30c40198a5e80b3 0x15402c834f0d76 0xaf4041801d0036) (w 0xac1f8401b8062 0x1562038d2a8067 0x16f202cc29b06e9 0x101c010409580d2)) (q (w 0x4fa010c54b0dc2 0x33c65340c58df6 0x32c144410185a2 0x4fe0cb8acf0f66) (w 0x13520c3c2670821 0x231401842319282 0x99e1a68a308487 0x9c658c81590725)))) (q (q (q (w 0x369213bc32d1675 0x17044bd428389c6 0x3fe07f81348513 0x37fa15dc4cb1139) (w 0xb9c003807301f2 0x2d32164c1970562 0x2b0c4b142f78212 0x15344a74311933a)) (q (w 0x3fa18ac5c1172e 0x3fe0b98bf71576 0x1f42072c0e50061 0x274c6f241738b82) (w 0x10da197c45b08a2 0xa3410243438386 0x39c40c872c868b 0x54617435b9636))) (q (q (w 0xd7e51f882886bb 0x20da1aec01706b9 0x17045f74369929e 0xe4e2718d3a86db) (w 0x345a1d4c0151bc9 0x13e41ae43b58bce 0x60c29e853708c6 0xf0e6f486fe8777)) (q (w 0xf6c1e7c477065d 0xf761cc80b71852 0x2baa1f2c90d0061 0x5f440f85a510ea) (w 0x15e46d3848487df 0x15e02b83c087eb 0x2f5c40f8a2b15d5 0xb721fcc6c102fa))))))) (q (q (q (q (q (q (w 0xc21ffc1b30666 0x278403c44039a1e 0x5bc3c8877917ee 0x5a41fc87cf02da) (w 0x54c5a183e480f3 0x19742398cab0226 0x149427089bd0f2e 0x1f6c33e87cf09ae)) (q (w 0x1f641fc88fd00f2 0x144c3ed407997a6 0x304c2098e0487cb 0x1f4448787d887f3) (w 0x1ab419b86c8880f 0x27841128487097e 0x1464184832d0f22 0x11cc25380eb1956))) (q (q (w 0x31ca205c4d70cc6 0x146420580311826 0x102e23986631956 0xf221b3c367188d) (w 0x311c1b788b70c0a 0x12fc26383670d66 0x304c1fc8225090e 0x11cc3318cab0a32)) (q (w 0x1e421b3c40b0d76 0xd9c018830910fe 0x1cea1b3c7db07ca 0x333c3668ca70b96) (w 0x18dc33f80d101b2 0x10fc34a89110d2e 0x1e421e4c2b1065a 0xf9606588c71b76)))) (q (q (q (w 0x334069804100d9 0x3d40b6812b1ab2 0x24fc09d404189ae 0x2e429382570c8e) (w 0x28343e8839918fa 0x1b63c887d909ae 0x1b401880930791 0x1f543e487d90082)) (q (w 0x2182020c0cb09ae 0xcb41e486950c6e 0x1b843e8425789ae 0xb8c108818d0366) (w 0xe4412b8031116e 0x19241128489098e 0x314435687d30c8e 0x1f2402086bb18c6))) (q (q (w 0x10606585190faa 0x104108c64d18b1 0x1061aa85190196 0x8440ba800900d9) (w 0x36ec01883e50f22 0xd5428c804118aa 0x1a5420f89d08083 0x3fa036c32d0792)) (q (w 0x1b401883e50012 0x1e440b4816f0ef2 0x13845e785250a46 0x135c1b387cd0082) (w 0x263ed87d50f92 0x1e42020c10918ed 0x5a43bc80310796 0x148c1de806d179e))))) (q (q (q (q (w 0x135c3ea87c90a4a 0x32bc4f08e0a81ff 0x199408788a1114e 0x144c1e6425788e6) (w 0x101a171c16d0f22 0x2b2c6158321175e 0xaf408a875506cf 0xc2401886e71862)) (q (w 0xb8c1a782570f22 0xaf4171836684af 0x1b9c08a8c310eaa 0xb8e1a783090062) (w 0xf34284850f15d5 0x1f1c12b82e30f22 0x269c0b9425789ae 0xb1412887550d2e))) (q (q (w 0x13d40f48577065a 0x229c4508d830416 0x41c54a8d4b0062 0x5a40b787790b76) (w 0x1ab435d87d90d66 0x11520b9c665069e 0x14ac2258779020e 0x1ab435d87d902e6)) (q (w 0xc20b9c34f0cca 0xc8419681e99596 0x19ec45386951582 0x12620b9c1730c9e) (w 0xb4431b80d901f6 0x229c19682af0d2a 0x138455c81070062 0x135c3e3879102e6)))) (q (q (q (w 0x1f4207dc2570f9a 0x303c3ec8a85141a 0xaf454d833f1826 0x138418480311862) (w 0x1f1c07d816d0a4a 0x193424440fb89ae 0x1f6c00480fa82e7 0x1f3c28387da8013)) (q (w 0x1f6c35e853b0012 0x227207dc0090f9e 0x1af41aa84350af2 0x1f6c07d80090f9e) (w 0x2600487cf02fa 0xbda07dc6c307dd 0x2bbc3aa420b875e 0x5d4018824d048e))) (q (q (w 0x8ac3eb88d084a3 0x1f243e689bd0b46 0x1a5412286990faa 0x95e004867d0d22) (w 0xb8e4318c3708e1 0x15045d483271421 0xb8c27087410fa6 0x1f242b887110e5e)) (q (w 0x91400486130faa 0x31bc48f42e3891e 0x27846098645006a 0x166c52b855d0aca) (w 0x13843e88b350732 0x95c171822b0b96 0x1f3c34885bf0d2a 0x95e004867d01f6)))))) (q (q (q (q (q (w 0x1bec3a2816f07bd 0x149429187d704da 0x1f5427288f5145e 0x1a4434a82450c26) (w 0x2433e80fb0f9e 0x524275852285c7 0x3ec3e782e304ae 0x3ec3e784d70012)) (q (w 0x330c11387d281f7 0x1f643e4810904a2 0x26f407f425181f6 0x1f6434c82510f9a) (w 0x3fe26b800901f6 0x41c57889e10269 0x3fe0ba80ff0f8e 0x1a543bc83211275))) (q (q (w 0x1464362867d1ab2 0x2407d87d90d32 0x135c03c80ff0f22 0x6346cc87d080f3) (w 0xc1401885970a5a 0x243ea87c9181e 0xd3433480fb0fb2 0x2841d8898081ff)) (q (w 0x14b43e881e71b32 0x1f6400487d50f92 0x3fc03c87cf01f6 0x30a41e785348143) (w 0x2a7415640ff816e 0x25d430583a50492 0xc412e87f51656 0xc84185832d067a)))) (q (q (q (w 0x3fc26585790d2a 0x1c4438b852d0fa2 0x138427784ed0802 0x1f4c4f588710bc2) (w 0x1f543e4817d0142 0x19f407d87d90d32 0xb9c03c87cf0012 0x2bc44ea8bda8143)) (q (w 0x1f42128c7910302 0x15e406082578a5a 0x1f34239866b149e 0x1f543e482510142) (w 0x1f3c00480fb0fb2 0x1f2412b40a180f2 0x94600487d90faa 0xfd40ed8c6f1105))) (q (q (w 0x94405b839914ae 0x1e43e780fb0eaa 0xc2128c12108e6 0x1f1c1288b43136a) (w 0x32cc3e742518142 0x9dc3e8425780f2 0x27841378a570062 0x95c12887910302)) (q (w 0x1f3c07d87d90012 0x36c4575425180f2 0x1f3c4f0826b0af2 0xba4018425780f2) (w 0x1e43e780090cfa 0x93405c875484d7 0x1f3c0c0825704d6 0x1f3c0c0824700f2))))) (q (q (q (q (w 0x58c6fd407980f2 0x58e07a85e113d6 0x1004277833b06b1 0x1a0c5178ab1029a) (w 0x37e43a742578cfa 0x75437b8733075a 0x95c2f485e7015e 0x75607a867d02c6)) (q (w 0x12469c869f0e9d 0x95c0ea80af0002 0x1f3403c879102c6 0x19f405087c704a2) (w 0x1f6400487d50f92 0xe646eb400981f6 0x286160803080f3 0x187a077c0e301dd))) (q (q (w 0x40207dc5e916ae 0xc7419282b31676 0xcb401841018cfa 0x1a540b1c3211a1e) (w 0x1ec40bb816283ab 0x5de16e803082c7 0xc2128c2e10061 0xb7c018426b860a)) (q (w 0x9de198803084df 0xc2156c3330061 0xb2c07442c185ca 0x37e06f803081d3) (w 0xc2070c0e10061 0x6ac01840e781ce 0xaf615e80308357 0xc216ec2cb0669)))) (q (q (q (w 0x6b401842bf857e 0x6ce0d98030835b 0x7020dcc2cb0371 0xb6c01841c18596) (w 0xb7e54d803085b7 0xc2170ca6b0061 0x2e401842e392ea 0xb9657e80308173)) (q (w 0xc2174c8870061 0x93401842f79356 0xc1665c8030849b 0xc2198c8930061) (w 0x2d0c01843339452 0xcf62c18030866b 0xc219fc7510061 0x236401842098412))) (q (q (w 0xe46531803086cf 0xc21d7cc150061 0x106401843b1998a 0xf2e5068030877b) (w 0xc21e6cc830061 0x22ec01843cf96de 0xf966b3803087bf 0xc21a5c34b0061)) (q (w 0x1c4c01843ef90de 0xfe639e803087eb 0xc2203c2cb18dd 0x76c01840a5814a) (w 0x102e46b803083b7 0xc2208cc310061 0xc6c01841e783ce 0xc6618c80308637)))))))) (q (q (q (q (q (q (w 0xc1a119c2cb0465 0x161401843078596 0xff616583fc8833 0xc20dbc1b70061) (w 0x244c018441d9856 0x108e5828030883f 0xc20a8c2cb02a1 0x84c01844278e5a)) (q (w 0x4be09780308427 0xc2219c2cb1045 0xd6c01843118622 0xd7e1af803086b7) (w 0x1e2018c3ff0061 0x10ac27840798596 0xb2e33e86a310c6 0x4c21ffcadb0251))) (q (q (w 0x1d8a21ec37b1b86 0x20d208bc1170222 0xd440ad443f9242 0x1b0c0be837b06fa) (w 0x20cc15380830ff2 0x644431883482b7 0x16940d1833709c2 0x20cc361818110be)) (q (w 0x6440ad879a8323 0x51c095415b8f9a 0x6466128562828f 0xac41798dad1779) (w 0xd4606b8d7e8347 0xb420d1c3390345 0x24d2220c3210836 0x63e0ca818f0346)))) (q (q (q (w 0x140c1a786bd062d 0xbf40f584808347 0x132c0ea41eb826a 0x1a940718b1d0cee) (w 0x75641a867d03d6 0x2f20f5c52d1055 0x17a42f388091a2e 0xb440658a64862f)) (q (w 0x79c18b83250566 0x20a404185e1105a 0x12143528bc68567 0x7541ae8da701de) (w 0x12bc0b18863066e 0x23cc0f382d90566 0x19a433e86990c26 0x20a404185e1105a))) (q (q (w 0x20c404882f03d6 0x2d5c4e441639052 0x33e430e8d1b0616 0x10045178ab11a7a) (w 0x12c3b141d58cfa 0x29940b28a4101ba 0xcdc27081071bbe 0x23cc0b18ab1145e)) (q (w 0xbc43b41639052 0x137407783bb0d4a 0xdec38e824b06ba 0xd3c35e81a306ee) (w 0x58c41a402f8cca 0x23cc0418613005e 0x135c1e4402f9052 0x139c036852281df))))) (q (q (q (q (w 0x135c34a85b501de 0x1b619682e7000e 0x253a077c4511975 0x194463e41638642) (w 0xf6c02883670632 0x2fa0b2c1db07a2 0x60412640298052 0x7ae23988668347)) (q (w 0xf441fe802b0715 0xf7463a8477065e 0x92e05b8c290732 0x5a126c4731169) (w 0x3a444184a5006e 0x11cc3218c43080e 0x7dc3464037849a 0x220c53a801483ef))) (q (q (w 0xdc1f042b3876e 0x2ec441801709ee 0x4e1268013014a 0x32cc2398c4303ed) (w 0x43415940138026 0x340c06e84850712 0x121c009824d08e6 0xcb44d7401388e6)) (q (w 0x136c1758016806f 0xca086c01309ba 0xce24183d317a2 0x12241cd8cb30d19) (w 0x3bc14b84fd0066 0x137426d847306ba 0x4e03d810d0026 0xce62d8d450939)))) (q (q (q (w 0x72c086c0af19d1 0x196434f803283ef 0x5d406d424d81ea 0x2d4c0138c6c81b7) (w 0xace2e08acf0512 0x198c34385090d51 0xbae00987f885b3 0x2c20f3c1e70485)) (q (w 0x192412840b184f2 0xc2e0b7883c84f3 0xc5e1cb85d31a25 0xc6615386bb16f5) (w 0xede2d081ad0ac9 0x2c721ddc6a505bd 0x39419e820900fa 0xe7c30384b680fb))) (q (q (w 0x24fa19ec0e5083e 0x121c5ff82790976 0x11d41d183890ab6 0x8441a984b71c0a) (w 0x84607280bf067a 0x104c20e8b870719 0x84607282111c16 0x3814112855b084d)) (q (w 0x39410883e907e6 0x2552108c0bf067a 0x1a5441680eb0c72 0x11f426386610192) (w 0xccc6d387f90ab2 0x76c23b83bb0f7a 0x39400780a50142 0x135c190807d0f9a)))))) (q (q (q (q (w 0x3e05f833d1052 0x8441fa8b870ec5 0xdca007c0e5001e 0x16203ec29902fe) (w 0x250c1b940598d76 0x1aac1b88402814b 0x20cc22580a504e6 0x8d403e80590f06)) (q (w 0x193c15f88290692 0x9bc1de83df0366 0x3e072800f0582 0x394137865518f9) (w 0x10fc265833080b3 0x2ffa03ec321001e 0x1d8c21f84d711e6 0x1f432a8477083a))) (q (q (w 0x164190800f01ca 0x162c692882c801f 0x1fe407587cd0866 0x149c58a813700a6) (w 0x191c32a865108ea 0x3c4b78c7d0ec6 0xabc12840539912 0x1f60ba840280b3)) (q (w 0x2fa052c00f1055 0x24d2064c3211326 0x365a0d9c26904da 0x170441589cf123a) (w 0x20cc1588bef0b7e 0xa9441487830412 0xddc1b986bd0502 0x20d41aa806f0192)))) (q (q (q (w 0x1af416e82088193 0x8bc149837b06e6 0x20d41aa80c90452 0xa140d9861e8193) (w 0x20ac0b380528423 0x18d4394827080a7 0x206c2a88b610e06 0x65c67885c100e6)) (q (w 0x1f344178d7b00a6 0x10f2029c2b10192 0x72c065896901d6 0x1b7c190882d1222) (w 0xd5435d837b06ee 0x14c41941678f9a 0x14e064883502ce 0x8be211827908b1))) (q (q (w 0x72c416858b14e5 0x6344a781ff1056 0x9d41408273045e 0x20cc1aa837b0622) (w 0x2fc19087cd010a 0x1a5c2e080a484e3 0x9c435e882909ae 0xafc10a40a58642)) (w 0x6dc2a2805b04de 0x36f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,1376296),(5,25994340335139282386731012),(7,1031441972680376372),(8,119860593524869),(9,1843415),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(13,12281839668),(14,1966192),(16,1459222910895161353),(17,1182079708640177267210661022146486275846348806),(18,32039854985043497856811029),(20,936860885363859508),(23,963870935839670358),(24,125906028175412),(25,70126220505419381507285014),(27,6174449684),(28,17047003262),(32,14429659284),(34,391858250309730311),(39,104465886683271),(41,64683434996606265895346229),(42,4021700985581706846214),(43,69521425946093487897444506),(44,90169886015539),(47,72846267165479696074121385),(53,885524789128048197636),(54,436896996302168104),(55,1148550408882692256),(56,8560329696077518348423),(57,247725470450524196),(58,532373459238932434681300459540),(60,8560320695473454391349),(61,16175079639),(62,12617719860),(65,15100993648),(66,140203907088436),(70,454917441454415889),(71,391835709247488007),(72,1035950524204638342),(73,508960090381541455),(74,29139809804305),(75,319781964573900807),(77,1148550411030290484),(78,140202833830071),(79,15369691157),(80,12013690932),(81,5192905997880423025465606658064537),(82,347123574942035890538286029184257814356020),(84,16107962480),(85,62129789771824),(86,596751782997513995299716407321),(87,4685972942113311342617),(88,9372026980363983839438),(90,140752589668560),(91,15369773275),(92,11275493428),(94,8523710517),(95,12685000756),(96,15369732311),(97,15905841205),(98,3910993502292410744876),(99,1153061708313141438),(100,64683767069539636150452279),(109,16107380788),(111,10000425012),(112,84122639835188),(114,10268876852),(115,10000310324),(116,684629066775560245),(119,131956496613585),(123,14647106643980540108804),(124,391843407506776071),(125,572024230469304367),(127,1031448024625938592),(128,314470924568126662345981370374),(130,125906632122420),(134,38387195193887067165892630),(139,963870935705747542),(140,986406527840714899),(143,132506655170765),(151,689133765310586932),(158,9445881516150924697760),(159,486444289187291177),(160,1008921775654994067),(161,114362363994247),(162,572010485298946114),(163,571970898047967240),(164,8523489359),(165,77380144821931418901315753),(166,69826370822199),(168,70126147096801535897706549),(169,80273342496881),(171,1085495067304034440),(172,8187912261),(173,1013427571419430952),(174,936856484767137927),(176,490925348289355796),(177,103911432953892),(178,8855482116402176360500),(179,5172611200713841687450536502550581),(185,16845930644),(187,103366039732276),(189,140754602958993),(194,3468379737510098706453),(195,55529364168745),(196,9445881516150992003248),(197,8855482116403384426692),(199,2576128482901396048662391750434841),(200,8707894648065009942676),(207,10773132750418941878276),(208,10773348923201055662084),(209,123705326870580),(210,69822545502228),(213,92919806599220),(214,125905424130100),(216,38085074302354262623354902),(217,61026586763311),(219,42373828169296000837330477253783330868),(220,774711505958502453),(221,62128782958640),(223,17114603665),(224,1026915284114505781),(230,463926292795170823),(233,17614360255194815450199050153248342034),(234,4685981961960507129922),(235,727939572700690847966047551493),(237,13154541620),(243,69822218027972258880102425),(244,103366039478324),(245,17114521807),(246,8523472967),(247,6174449689),(251,38387195193887067367219222),(253,9445818460806594298029),(259,7584055341),(260,123156644962356),(261,14430101657),(262,172883715333817579719282907070393343229996),(263,982950687764386498554651525143),(264,4169324478868675223593),(265,100616321048628),(273,423386197419933721),(274,123159933763732),(275,34155954847759911646306344),(277,67076719624269),(278,69824827506767),(279,42540468473834888141138846391588749364),(280,2292174757820628414908018500771860),(281,4787215711312213236697871265628213),(282,12483674284),(283,572013781216280623),(284,1765480327390117934),(285,69822679785517),(286,17114521783),(287,6174498869),(288,486444289657118765),(289,8412152194057900466201),(291,10738671751),(293,8560320698225723113525),(294,70126220505428727356121113),(295,55528894308377),(296,97867541938228),(297,1153054010859167904),(299,38387564232379373621624887),(300,1040449723704950919),(303,7248248891),(305,56628540219439),(307,12282282119),(309,1107989974219931700),(311,103366039601204),(315,12685107252),(316,135800693096500),(317,144296839372812729721148809542174547189766),(318,131957436235919),(321,53332421566486),(324,62129185718340),(328,4501428942933745877025),(331,119861197504711),(335,69825498636313),(336,12483698833),(337,1085494518890488004),(340,1153054011731288209),(342,12684992564),(345,279806489139372392445768990760),(349,17114603613),(350,12282388532),(352,103365100077108),(355,1044949476652384391),(356,3911164655021236592681),(357,314468810054886610900305330238),(363,132506722082952),(364,1153061708313092311),(365,103914923008052),(367,140200014692404),(368,115461875507252),(369,103366375276596),(370,14429904948),(372,14093951028),(373,123707272642614),(376,38085074441980146535030806),(379,17181057076),(380,9408947465916823994534),(381,100617059352726),(382,104465886920854),(383,1107986125593870502),(384,125908846542995),(385,8560329705974398378119),(386,125908846583860),(387,986396080735313973),(388,6509994009),(389,6510190609),(390,17614238573116593933007787372035751940),(391,118211594346631),(393,549493036447866899),(394,81371444584508),(395,132506520928461),(396,1148550408748589225),(397,125906900672564),(398,67077793030189),(399,936856487384768647),(407,1013429777087471762),(410,14429495348),(415,990907380098187316),(416,12012920857),(417,752163262929510417),(418,508929300297293832),(419,1564844),(420,17114325164),(421,990892534610993204),(424,238718270792998917),(427,12819292332),(428,2576145826152495624826925770817582),(429,14765039668),(430,131956026753228),(431,68917036823241569843183641),(433,33854018585804027250196524),(434,2028404384167901171741917249060868),(435,109411407282228),(436,8412724166056936439844),(438,508962289740021777),(447,80273342496835),(449,132501889753223),(450,548888),(451,224307217989731),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(456,56825564738566216843952152),(457,53332421566544),(462,70126147164335738092437637),(464,6510215193),(468,981900731069595794),(469,1468220762757849094),(470,1468229558850871302),(471,74357424264358146830827572),(472,135802303840308),(474,314470926228558829303919755310),(475,1062975419295539252),(476,1044962122311065735),(477,9408663720445178724404),(478,9408852890872391565364),(479,9372076524908358353095),(480,1035945575865442438),(481,17613609726801645568909298694829056021),(482,16107003984),(485,666594874036551732),(486,1107989424464273460),(487,140200013889559),(492,69825767161901),(498,1044961022799028276),(499,15053020595190753755202),(501,112709740839044),(502,1148550411634589886),(503,1062975421308510260),(504,113809252466820),(506,127558717841460),(507,120406322233476),(508,132506251952180),(509,5839020087),(510,83572884037685),(511,119988322814681399993368580),(512,67077793497165),(513,103364831682612),(515,684630166488514613),(517,12617670708),(520,140200014569524),(521,14094540948),(524,81922609283096),(525,963853888912793621),(526,125906027847732),(531,116009483796532),(534,38387453479846891496267846),(535,62129320009796),(537,8560320666884809719861),(538,1153061706366836926),(539,508929300431577105),(544,7896057727445916622898),(554,10268885137),(574,9076816019291618295955),(576,113809722351750),(585,2576145827059780384436795417837623),(592,7181353014),(594,122060220711062),(596,9076816020391130185906),(598,1416263396679328755450448299263427222213967916),(602,15369650229),(603,981902380337037398),(609,127008023027895),(618,123314603042287726832926752),(632,262472306053458114634320543810),(633,311992929976338370547801489474),(654,1085495068646228164),(659,116008745582729),(662,572019282197389378),(665,14429659272),(673,1416251145350842234205020179713939033307627524),(675,15436906723),(677,59380540940324),(711,14966071321),(715,3557064729),(721,69825498636335),(722,132506252320928),(729,7181492262),(731,56630687752199),(732,1148555360108077278),(734,29138735996936),(744,13429734148748914294828),(746,110621398517234025747955790),(749,131957301805228),(760,114362968227976),(763,311994441502579288907440308268),(767,572010484829118496),(769,9408884439714182652111),(772,1148550411030552748),(776,76775681921134051743604901),(788,127008023134343),(812,70126220505415531538866201),(813,118209782268051),(819,119989097627480888594079762),(823,110621361578704934185582662),(825,5172633493306766826251792895574064),(833,69826371084375),(834,69825297080375),(837,8523595823),(838,131951194325124),(845,11073396761),(855,1153061708313116862),(869,8560329707622524969126),(870,1787965337157812228),(873,1823994134176776196),(874,1842008532686258180),(876,26391030702085),(877,140203907317905),(878,1148553161084747948),(879,140203907670193),(880,56631627382820),(882,3350807),(885,3219749),(886,3252517),(888,3350821),(889,30830818381368988665061396),(890,3252519),(893,1769972931565568044),(894,262462330902642123870004674578),(895,1783483730447679532),(896,391843405828792327),(897,1819512527466643500),(898,1842030525603495980),(899,33853833920188962826453008),(901,1153054008510218385),(902,6778658893),(903,14352044320389790793794),(904,14499618272979467206722),(906,463926292258414633),(909,567511831393312814),(911,67627347927078),(914,29017208394613598147706884),(920,3252551),(921,3318087),(923,14942340130748496445506),(925,14610298737421724516418),(927,140203907670221),(928,15503966423),(932,3318097),(933,283753167957860360),(935,391851654649405465),(937,80273342496875),(939,1026900988382969956),(940,1143994578694602878),(941,14429905074),(945,963850593599782998),(948,819735405523927094),(951,1035908187637710950),(952,684627416702812184),(953,1008886589873487968),(955,4685981958111276490793),(964,62129655373895),(978,8523702364),(981,15089733919008555704326),(982,15101255863),(985,486444288650321940),(986,56631426015279),(989,6778396717),(990,15034196175),(991,2150098843603716459575852614696964),(992,32038969437732522441342982),(997,1031432070834331698),(1018,56629546967087),(1019,3726584609449915523078),(1025,14610330271413866733609),(1029,2150098844208105591415719610859524),(1031,2150098844208105591415721020260358),(1033,132506520920200),(1037,3959857188),(1039,140752589643936),(1048,7248511027),(1054,53331481591825),(1059,29140078370836),(1066,1153061709118423223),(1067,125908510998661),(1073,8523595838),(1076,463909248217432086),(1077,98530332310453589293457414),(1078,1031448572636012581),(1080,69826572509246),(1085,34088551882774),(1086,1148539965200285846),(1087,17114521753),(1088,84122774044758),(1093,32989040255001),(1096,60480052568134),(1098,135254628819094),(1099,77077913186856835860447377),(1100,55011511845290072500248596),(1103,8560172009060684734484),(1108,1062975421309026473),(1109,123615100264526885496700934),(1111,8855482116403384385732),(1112,572017632124526614),(1118,12483698857),(1121,30240126828564),(1125,463904850171043881),(1128,262470492037476332793191841836),(1134,118210855846020),(1135,140754602557593),(1136,47832446869511),(1138,9408924972660920287408),(1139,140202833264782),(1140,463926290647785513),(1141,127557107761288),(1142,135254360342663),(1145,963858841211764822),(1146,69825498669118),(1147,13154099221),(1148,7010483406423381401742),(1149,84122707067016),(1153,218258158952452),(1154,18777495616066588343973959022728495108),(1155,132502493905032),(1156,72544109497576526297407684),(1158,8188076085),(1160,32989040254996),(1167,135254830145686),(1168,8523579452),(1169,32039854985043497856811012),(1170,454914143926263849),(1171,127558718603428),(1172,3210048751038498021398),(1174,105007051849766),(1176,13540387581146570522690),(1177,2271904730338006202848682145497134),(1178,34088551882790),(1180,454892702778163205),(1182,454892702644117542),(1184,123615875086324776118198292),(1185,10805321808),(1186,91812912341014),(1187,1013431976714305681),(1188,62129185620016),(1190,127005875388591),(1199,1080989267109191734),(1200,15369691243),(1203,4685909891719534927897),(1204,30240126844950),(1205,67077793087533),(1207,15369183379),(1209,1148518522240204950),(1212,495452588020785190),(1214,60480052420678),(1215,9408947493954839863391),(1220,53332622934041),(1221,391858252256043033),(1222,144296838723706290810587421937615168020501),(1223,436900846270357521),(1235,1044961022799282309),(1238,16174760113),(1241,3557179417),(1242,3691421721),(1245,8523620405),(1247,1126035161940942995),(1249,47833453633555),(1250,67625804152854),(1253,311992929939422362203222278210),(1254,7600914342913118437519),(1255,92919471218836),(1261,1044949475913932933),(1262,14430011540),(1265,9445818464106941358256),(1266,495452589698629654),(1269,572024230469492830),(1272,10805313560),(1278,135254360244374),(1280,140204511772897),(1281,60480052568102),(1283,16712122597),(1288,314470321470415540720478142508),(1289,262473513614020486333089488900),(1290,391843405828882440),(1293,495452588557656105),(1299,67627347927110),(1301,140752589529248),(1302,1062975421309026341),(1303,8523726942),(1304,104465886920839),(1309,51682885181459),(1310,34156176231213392105799726),(1312,87971199107205),(1314,508966138030661649),(1320,8523210791),(1323,15369691284),(1324,141304357847136),(1326,62129185718308),(1327,140200014921894),(1328,125351506649129),(1332,9076843046387410083975),(1334,69826572509278),(1339,8523710556),(1347,1108016912255041711),(1356,8855121781692070961176),(1361,119688342092277903713206338),(1362,47832447107091),(1368,8523726910),(1379,508962287257034793),(1382,1148555360443678942),(1383,59380406648868),(1388,9408965508355497582782),(1389,14647012062339038109700),(1395,22542136057861),(1396,495452590638030889),(1398,7584178224),(1400,100616052613255),(1401,968371786755506323),(1402,50581561843748),(1403,10773132750418941878293),(1408,69825498669088),(1416,463924642386993193),(1417,463926291654434857),(1420,62129185521700),(1424,508962286787174420),(1425,454896551404675113),(1428,486444291670548557),(1429,103366375375008),(1430,7584178256),(1431,53332488618001),(1432,103364830945329),(1433,59380540940356),(1434,14899929223),(1435,62129185767492),(1436,15301746755),(1437,69826572492860),(1438,140200014921751),(1439,876636),(1443,7248551996),(1444,802217790180640615974389973017),(1447,1153045214564843673),(1449,753723),(1450,508963389318750249),(1451,69827176046639),(1452,7248552027),(1453,81915763957768),(1456,486444287844851717),(1457,262472305868950137102397882384),(1458,277330608654923736974124138512),(1464,87971199082632),(1465,7181475876),(1470,55531578957860),(1473,8523702366),(1476,1153061699789250623),(1480,8892375587506359509128),(1481,572024229395554336),(1483,59380406452284),(1484,140754602655920),(1487,118203875909655),(1491,508963388110798895),(1492,12027772588649064611918),(1504,122060220457095),(1505,144296838723706290810476723457673614475268),(1506,56631426162767),(1509,88255311515560969450618884),(1510,6174695484),(1511,6510329881),(1512,122060220211335),(1516,100616052613267),(1520,62129185521724),(1522,14832607354),(1526,100066363441206),(1529,508960090381090833),(1532,14429511775),(1535,87971199090823),(1538,1008906931979452512),(1539,74357719601440899886145702),(1540,12684615772),(1548,6752192961143177773080),(1552,572024230469156911),(1553,2576128491667288936085707345477676),(1563,2576128490155799620174094440783916),(1564,722987208043732522256977526788),(1565,69826572509251),(1566,131957301805245),(1572,53329870921750),(1575,67074706038837),(1576,9445881516150320775343),(1578,3691421716),(1579,8560253110688288637014),(1586,69825498636355),(1587,1013431976714305617),(1588,87971199090697),(1589,5839020054),(1594,15369732244),(1597,55529833930793),(1598,15369650324),(1599,1040435979809603750),(1605,8818588628804915822788),(1607,129757943210148),(1609,968382234062151812),(1612,123153825849411),(1621,1108007568553951367),(1623,1108003719927357575),(1627,14430101639),(1630,391843406298685460),(1632,262460819745340580137078677510),(1633,15503909014),(1635,67076383744045),(1641,1008926177124515936),(1645,631424986976139899957829845014),(1649,572019281996030039),(1650,262474421489161483201370275844),(1651,69826371133527),(1652,495452587550883862),(1654,572013781216305199),(1656,454892702778335252),(1662,119687567288493311217205314),(1664,132506520756388),(1665,14765203589),(1667,391847256133115929),(1668,463904850170945558),(1670,69825498636350),(1672,463901001410486280),(1674,508963389318815791),(1675,34156176199688194714189870),(1677,7248535643),(1682,463901001746030614),(1686,279808000370424893023302664236),(1689,21103705478206154725143263955883868206),(1690,3800452665381587591193),(1691,508963389520125993),(1694,8523710524),(1695,62129655373872),(1696,418872699906048006),(1699,572024229798355023),(1700,7248240693),(1702,1112516666678870180),(1703,1143998428126150782),(1704,1035927981732978822),(1712,495452589698260999),(1717,22541666254865),(1718,114362498449417),(1720,100616052613256),(1721,1031449124270817376),(1723,391835709717291015),(1724,9408884439714383716527),(1725,29140413947945),(1726,2150187984958800258231751212867623),(1728,114362363207689),(1736,684626314707345432),(1738,1044961022799741061),(1740,15504023716),(1743,32989308690452),(1744,70126220505421030774726681),(1745,8523080338336983064600),(1749,69825095983126),(1750,571987392802971689),(1751,1008890439170834528),(1753,55528894382085),(1757,436896996301938708),(1758,3579060193706555678737),(1760,495452587550908438),(1762,122106193731488467680346156),(1764,1035911484024823841),(1765,120957017727124),(1768,4685981958108659130390),(1769,62128917159968),(1770,508963389520404559),(1773,572019281995980887),(1775,12282175624),(1776,125908041408665),(1780,65965089389670053909351535265074847765),(1781,127557309071495),(1785,463922444504342535),(1786,131949919002691),(1792,495452590638030895),(1801,2150170653798176453410861072367660),(1802,62129185398825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742138 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac10ac4d70795 0x72c098882d036e 0x8140ff80610386 0xa040c682491052) (w 0xd541b982c1077a 0x2943e680851066 0x14c07280851066 0x59a029c0c9106a)) (q (w 0x5d4042835500de 0x199409e80a2814b 0xd5403780a50ff2 0x1be41986bb02ea) (w 0xa9c35d80bf1731 0x230c02a86e08147 0x29a02ac5410aa2 0x2ea45e2842902d6))) (q (q (w 0x1b543848735051e 0x1e0c3b180b30da6 0x184040808700ee 0x6340cd819d0436) (w 0x7442d380a300aa 0x280c44881c3039e 0x1e6c3fc88090a82 0x177c15381f500de)) (q (w 0x20cc2fc882d0c02 0xac44d9879a80ab 0x17c11a40a38ff2 0x15441580a3020a) (w 0x20cc03785f90c02 0x17e1568b9880ab 0x18c43c18443131d 0x12da052c5a70552)))) (q (q (q (w 0x138405240a78a1a 0x56c41483550d5e 0x1aec0fa82a700aa 0x156037879b1066) (w 0xd7a052c44106e9 0x292059c5190b36 0x1fe435d80b30562 0x1aec31883550f36)) (q (w 0x20a435d80c6814b 0x29a052c355014a 0xd54357843508ba 0x2b441640a78d76) (w 0x2b63e687f90dbe 0x1e6c05680a70149 0x2b9c0348364814b 0xde436d81690f06))) (q (q (w 0xd5457480a3017e 0x72c67480f101da 0x177c2fc8601105a 0x1543e680ad014a) (w 0x20cc35d88090ff2 0xeba02ac06f0f36 0x28e332834f0612 0x1f34051830903cd)) (q (w 0x20a2051c8290f36 0x28c628879b0b1e 0xd3c41986bb0106 0xf32051c05500de) (w 0x20a405183190612 0x20cc02a80830cca 0xfe202ac06f0f36 0x96c01d406f82fa))))) (q (q (q (q (w 0x1f0201dc1b50ac6 0xac44b480730392 0x206c66384ac8147 0x1ffc24f85e10cfa) (w 0xe143d280a30ff2 0x28e239846b0242 0x3ac099818109bd 0x158c0c680390146)) (q (w 0xec26584750bb6 0xe94004801d0ca2 0x31d4323864d159a 0x10e41d984810716) (w 0x162c1f483d30876 0x149c6f083db0b36 0x149c6ef839912de 0x176c1f740a392de))) (q (q (w 0x12041c5803b0146 0xf4c32883e90766 0x25bc29383db0b36 0x39409b403b8732) (w 0x11cc01d83c100b6 0xe641e983db0b16 0x23ea051c96f0a4e 0x11cc1e0805b08fe)) (q (w 0xe641e983db0b16 0x16e4b7803b0a4e 0x29616886390d25 0x8cc2df80cb065a) (w 0xea4051805b18ea 0x19441cc8de10076 0xda01dc96f08ea 0x103426f403789ae)))) (q (q (q (w 0x11d401d832f00b7 0x18f45aa40a392de 0xcb442382d1101e 0x1f3c41c883f1076) (w 0x18f45aa880a814f 0xa145d340ad832a 0xf401b80a68167 0xe34065859b0b16)) (q (w 0x28c6818c7500f2 0xec1978121070a 0xea203cc96f08ea 0x22a41eb840f0862) (w 0x11d432883990b42 0x1e401d896f0a4e 0x1e402d830480f3 0x25bc23a803b065e))) (q (q (w 0x1e62258b2e8077 0x15a051c0cb006d 0xb8202bc52b02d2 0xee1cc803b096a) (w 0x29e3c285bd0f39 0xc24063cd910a55 0x119423480a70076 0xf5c1e880610886)) (q (w 0x132c2cd803b0732 0x11d40518c7c814f 0x1ef41e0811f09be 0x32628c80a7091e) (w 0x1e6a051c0a314ad 0x324051841b113e 0x132c2cd803b0732 0xf0434d8d988147)))))) (q (q (q (q (q (w 0x29c01d879d0f7a 0x1b0c0a540c98146 0x31f4015808a81db 0x3b429d81510306) (w 0x166c01d83990122 0x22e361881308ca 0x204015815118f9 0xa8c045402b8732)) (q (w 0x1374015838b002e 0xe640648813016e 0x1572045c0a70b36 0x21f432288410186) (w 0x4c2398399123e 0x137c34d8d008123 0xac20380910976 0xec3ce8a570b36))) (q (q (w 0xae051808b0026 0x24652b80bb0121 0x189416c80bd1081 0xd42b285bf0c46) (w 0x16c25d809107ee 0x295c009802b07b6 0x166c1cc80a30116 0xc5c40984de8057)) (q (w 0x31f4219865100ee 0xac00683fd060e 0x362cd803b0732 0x194423b8d9501d1) (w 0xe640068485091a 0xb1a006c59b0076 0x137a015c01508a6 0xe341e8848508ca)))) (q (q (q (w 0x76c2cd838b07d6 0x37aa01ac399001a 0xe6401a802b08ba 0xae2cd800d07ea) (w 0x1f3a01ac0c70f39 0x15c045c7851ad6 0xfcc01d8443006a 0x132c63e80cb016e)) (q (w 0x15146f584690982 0xfd41fb86451956 0x121425d81db0b36 0xac23a8399001a) (w 0xedc313821e80af 0x37ac028805d00ae 0xac0ed83f507ee 0x1461cc859b001a))) (q (q (w 0xd4096816902bd 0x184026804b0886 0x2dc01d805107ae 0x12ec2658c7d0196) (w 0x11a423a84850982 0xfd401583f71bd6 0xe642cd800d03b6 0x14ac0b4837c8097)) (q (w 0x189c31280350116 0x249c2ae81ad05b6 0x37ac22184690096 0x31f424280cb0996) (w 0xac05b847507ee 0xe6400681db07ea 0x6a006c59b0076 0x28432b402b8c26))))) (q (q (q (q (w 0x12e07a81f6806b 0x642026c0551069 0xc6c17e40518b7e 0xcd406f868c80af) (w 0x2502045c00d14ae 0x289a048c667019a 0x28e34b86950c2a 0x13544a08d770f55)) (q (w 0xe9c4be8496814f 0x22c205dc4e70bc6 0x13a40a240c389d2 0x1060728040818f) (w 0x902024c0491981 0x13bc21640c9848a 0x3712076c1490bda 0xdb2082c33b0476))) (q (q (w 0x20ac1048009051a 0x23cc0bf8783001e 0x47e41a80550302 0xbc1dd80e10429) (w 0x1a6402a80530ff2 0x2202017c00f1056 0x39409a813b025e 0x20d408f802e80a7)) (q (w 0x24841908402805f 0xbe26b8175005e 0x10401788f300a5 0x1061108008805f) (w 0x1a32029c1ad0011 0x2ffc0d1806f0172 0x237a02ac181139e 0x2e603e8277135a)))) (q (q (q (w 0xd12070c4d700f1 0x28f208fc78518d2 0x4be26b86970126 0x2a40908385023e) (w 0x97402a8321005e 0x634004807d017e 0xa8405c836b045e 0xd2446f8277117a)) (q (w 0x1e3205cc07d055a 0xc8426b80e11242 0x17042498694823f 0x20ec3fd867d1a7a) (w 0x4841c2811f1082 0x2e402a8321005e 0x20fa08fc2f700fa 0xdec14d885d018e))) (q (q (w 0xe140ba80bf068e 0x1f4156802f0242 0x2e608f80b900aa 0x302408fc4cb1b95) (w 0x4c603e80b906de 0x4bc02a86bb0151 0xc8405c80bf04ba 0x4841c2802f00fa)) (q (w 0x4d41748d4e8153 0x109c03e80b906de 0x2a605481310072 0x1a5206dc61301b5) (w 0x2964420867d023e 0x2e41b7832101b6 0x2a602a80a900fa 0x19940758a8719b5))))))) (q (q (q (q (q (q (w 0x1a5401c867b05be 0x2e615e8921179a 0xc8405c84cb0695 0xbc10982ad06ae) (w 0x2a403e80bf0412 0x5d4123402f80aa 0xbe072802e80ab 0x2d1a03ec03b0ff9)) (q (w 0x87400440a9865a 0x36e48380088173 0x143c301864b0b71 0x239421a8cd281cb) (w 0x1aac34386df13c6 0x1aec2fc866106aa 0x70c494411f8b22 0x3d42bd857d074a))) (q (q (w 0x14442858cd28263 0x4de21583628267 0x4f62e581591665 0xf9a0a2c0131081) (w 0x220a4ccfd0122 0x1194077414b8b4e 0x45e08d811681df 0xe0a099c5010265)) (q (w 0xaf417f415182f2 0x59e2d885f682bf 0x24ca0bfc5ef1c01 0xe0449141918b62) (w 0x961c080248347 0x3b20d6c5e90769 0x65400240ed874e 0x4fe09f8186800b)))) (q (q (q (w 0x220dac29d0011 0xa4c00441a7834e 0x7461528008836f 0x220f3c2a70011) (w 0x163400441f78b3a 0x8262d08008840b 0x22109c5930011 0xa5400442158b32)) (q (w 0x21e0438008843b 0x22044c0890011 0x6ac004407780ee 0x7660ec80088357) (w 0x220eec1dd0011 0x78400441e383c6 0x6a60d4800883c3 0x220d7c1af0011))) (q (q (w 0x77c00440818102 0x86610c800883bf 0x2210bc2170011 0x86c004421f843e) (w 0x7c60fa81f08013 0x6e20dec1f50379 0x16bc10641b983ea 0x83618d826a83eb)) (q (w 0x1a3210dc0ef07a1 0x14c2b04221801a 0x158412a81b8845f 0x79c10f42338aba) (w 0x91e04483d68483 0x9561c48b5b13b9 0x96e0a580871721 0x5c41eb806104a9))))) (q (q (q (q (w 0x91c3b8825b0032 0xe240a5821b19a6 0xfdc1f5838b0d1a 0x52c1eb421b87e2) (w 0xe24346838b0112 0x61e1968186848f 0x8843ab4247848e 0x15ea110c02f048e)) (q (w 0xe3c34685f90716 0x78417e42478eb2 0x1dc2138c34d04ab 0x91a139c2210612) (w 0x1d62123c68d0426 0x132c19689210a0e 0x8841c480e9091a 0x1d6442a889884eb))) (q (q (w 0x35419684cb1242 0x9d4074848d02e6 0x1dc41c4868d0d86 0x18fc02240e98442) (w 0x1dca022c2cf0fee 0x312074c0e904e6 0x19841234173834a 0x86c0068242848f)) (q (w 0x123c11087710d1a 0x86e07480130ee6 0x2d2123c2470eb1 0x1dcc27084650d86) (w 0x1a3407a8da10066 0x8843b8821b0ec6 0x9ce00d8768816b 0x84c0748153016a)))) (q (q (q (w 0x2f2a05ac2470d1a 0x285413942758346 0x54c57b801f04ef 0x1d8c110877101d2) (w 0x9413b42818436 0x9d414086e10042 0x1cdc38786ef0e46 0x3a40a9875306fe)) (q (w 0x19f409e854107b2 0x1d8c05a876f01da 0x8611087710436 0x218c51d80f50df9) (w 0x13b432085ef0932 0xf64010846d0d06 0x150407487530cfa 0x8843b880b50ede))) (q (q (w 0x6a010c21b0ec6 0x1dca13ac0e902a6 0x262c14183a50a3a 0x11b413a876901ea) (w 0x1dc410d87630712 0x9de346814b0442 0x1dcc0b8813d03a5 0xe9412d80190a3a)) (q (w 0x18e431f82b91316 0x1a340a583890ea6 0x3d405a876f04ee 0x8843b8821b0ec6) (w 0x20f4012802283a7 0x643b98171197a 0xe941d3825b0a3a 0x3a41c4875306fe)))))) (q (q (q (q (q (w 0x16dc13b868d0296 0x3d40e982f3039e 0x8843b880b50ede 0x19ba00cc21b0ec6) (w 0x1274215813d1262 0x3d400c89e5138a 0x9dc0a9875306fe 0x1dc405a876f0042)) (q (w 0x9cc10d87630442 0x1da200cc0e902a6 0x2e2417a402184ea 0x3d40e58ae91a6a) (w 0x19842c881308047 0x1a34011876f0bf2 0x86c3b18019071e 0x1a3435d82210ee2))) (q (q (w 0x1a342c886588047 0x8c3ac804b0ede 0x1dc400c821b0ec6 0x164412640258442) (w 0x1dc410d87630d1a 0x29da05ac76f0442 0x4c62e580e989b2 0x1eec0c987231691)) (q (w 0x4c4611870f0b9a 0x2d43418a2f09de 0x12c012833b0672 0x6401080230eb2) (w 0x86c3b1875306fe 0x343ab82210ee2 0x52c02040198d1a 0x7c169402183ce)))) (q (q (q (w 0x86a011c0d70252 0xd5a012c02d0cb6 0xb605c8c7f034e 0x13ac28d80fb11a1) (w 0x297a05ac67d09a6 0x15a44b4413183c2 0x4f631d80f51316 0x2dc409c810b0031)) (q (w 0x42c02780188217 0x10c02381288217 0xcd40ed87728087 0xb142548296808f) (w 0x129c3b989fd0a8e 0xe6c1ca8c930986 0x4e6239830f0cd6 0x54e41b8be1107d))) (q (q (w 0x2b620b1c18d02c5 0x2c442ef863d125a 0xc520b8c1cb1436 0x7ca0e7c9110196) (w 0x6bc4d341d3995e 0x1fea0d7c2050a8a 0x3541968911047a 0x19140c541f38f3a)) (q (w 0xe642cf8a0702ca 0x121c5f2826e8437 0x11e09c804684b7 0xb209cc6110371) (w 0x6dc0e082350586 0x78410f80b9036a 0x166c0ab402d842a 0x22c0234157872e))))) (q (q (q (q (w 0x2e2023c473061e 0x4ea0dcc0411aa2 0x5d404480551b5e 0xec0c388368383) (w 0x24f20c3c02f0382 0x2ae14280ab04d2 0x367a0e0c6fb0471 0x109424c421f864a)) (q (w 0x22ac1f342398936 0x9a668b85c71036 0x1b2a137c66505f1 0x384a139c1e1040a) (w 0x1a8c4488a2f0f6a 0x9d633e85411422 0x66e2e6819b0aa1 0x1c1a13bc4e91be5))) (q (q (w 0x1efc49e820100c6 0xca419187c101a2 0x2c8c0cb8cf100e6 0x20da031c2b11b66) (w 0x7640af4201801a 0x220afc2ad017e 0x52c30481e7034e 0x72c4bc41a78102)) (q (w 0x4c43278a008503 0x26d43d0428f8cc2 0x5400880188527 0x115c26d8011802e) (w 0x6045a782530a6e 0x207c2828010802b 0x60400a8253002f 0x264a28008802b)))) (q (q (q (w 0x14ec29b84db01dd 0x140c27c801084a7 0x14ea14aca2b04a6 0x4aa14cc5a5002e) (w 0x13640d1429b82d6 0x2e402e81b8853b 0x744043804080bb 0x36445f98774810f)) (q (w 0x87c1958a128373 0x374a150c9111186 0x143400842a382da 0xd4c3008c5113c6) (w 0x62635d8189017e 0x1df2152c1870f39 0x39400842a7810e 0x3962fc86bb05b2))) (q (q (w 0x91e03b8081048d 0x17e410989e301c9 0x9fa072c1e70d76 0x7741b08099043a) (w 0xe940b840998c0a 0x198c25384a50c9a 0x230a0b8cd2501d6 0x1cc3e041dd83f2)) (q (w 0x2904085421d8562 0x6560ca806a8217 0x702035c06b0405 0x9fe17a82f3056e) (w 0x2852107c2ed041d 0x1132154c0670db2 0xbc3ca42ad8e1a 0xae61588d7a856f)))))))) (q (q (q (q (q (q (q (w 0x91634a82450d21 0xbba15fc02f0f3d 0xffc37f42c39062 0x1160cb8044858f) (w 0x2374346807707a5 0xcd424281db00b6 0x16e1ae839508e6 0xda2167c3090ff5)) (q (w 0x944190818d00a6 0xb4606f80a10816 0x1e5401d895f0151 0x1e8426b822685b3) (w 0x1c00e82d905b7 0x3ac43f81f31892 0x8f40098663123e 0x1a1c2a3803483e7))) (q (q (w 0xcd402d808b11ba 0x7ac65584a303e6 0xd623986630026 0x16e1c282db0f29) (w 0x5e404c80bf06e5 0xd204cc35503a2 0xb3c3ca40358e82 0x40c19b887b03d7)) (q (w 0x69c34388dd0d5a 0x128c0e980eb052e 0x8a40a5891f03f6 0x198c0f386bb0dba) (w 0xd4072803508e6 0x40e23e822481cb 0x79c35d805f0db9 0x8f407280350cc6)))) (q (q (q (w 0x5c414940358026 0x1d0401a887f03d6 0x151c0814035847a 0x22c1b3833f0142) (w 0xcd465584a311ba 0xd423986630e82 0x38c11040358026 0xd6289803480bf)) (q (w 0x187a071c2050abd 0x9f435740e5850e 0xc9419586fe8207 0x69e44a801082e3) (w 0x55c680807f0271 0x3c41d541398b36 0x179c2778a2e81e3 0x218c34580c482af))) (q (q (w 0x9c0d141d389da 0xb14123802c83d7 0x2a2016c6990262 0x5f414a41318b82) (w 0x151407141f38d7a 0x784102857c81c7 0xc4c5e141fb8a8a 0x1b0c23282988443)) (q (w 0x4ec06e805e8453 0x37635e829480bf 0x42a09dc5df1561 0xd3409a89cd11f2) (w 0x6d42ed4107820e 0x28a09ac0410abe 0xd5408140a399ca 0x40e07588e70a0e))))) (q (q (q (q (w 0x6d600c81df04cd 0x259c011828319c9 0x13a451d82b101ea 0x20403b8018847b) (w 0x91e70a882a8103 0x9f656782cd0d2d 0x7ea143c00d0f3d 0x46c13841fb8cd2)) (q (w 0xa143a58c208237 0x87c47b823e84e3 0x19ec14286728527 0xcb448684d7025e) (w 0x2d5c0dd84f0852b 0xb2c0d680c5145e 0x7bc10f85c709a2 0x2f633e80d5017a))) (q (q (w 0x15ba0ddc21f058d 0x1b32024c56d0092 0x3120ebc6f503ae 0x87c43881a50fea) (w 0x1ffc07187fc852f 0x218c09b8ab08533 0xd44164137818a 0xd440342c790a2)) (q (w 0x194c12c42cd8ff2 0x90410c80250606 0x960f0821303ce 0x1a142e584b10595) (w 0x9066a4823f0672 0x96619585cd1a79 0xb3e3b38aa30ba9 0x6960d2821f026d)))) (q (q (q (w 0x20e40f0834118fd 0x20ea16cc34d0b46 0x210216dc5b119ce 0x222a16ec829006a) (w 0xac44c642e1864a 0xbbe1a0875a85d3 0xd442c42f98ff6 0x58405242fd905e)) (q (w 0x98c0e041618656 0x1ea2131c8cb1a22 0x66a17fc0351376 0x294449e419b8a82) (w 0x2a181c67d16ae 0x8a005c2b5003e 0x112c07240fd81fa 0x170c594861a81cb))) (q (q (w 0x212c01a882a856b 0xe00180fc860b 0x1fea07ec07b1071 0x46c4044025804a) (w 0x6208dc007102a 0x35e411a4307937e 0x78410a802d04de 0x25a40ee8a14846b)) (q (w 0x162c12541dd81ea 0x27e04f883684df 0x512187c0131011 0x1c7c3504145806a) (w 0x5a0e3c5ef038e 0x29da00bc2531456 0x218c47a81ad016a 0x87c0b940b59562)))))) (q (q (q (q (q (w 0x7b40c285fe82e7 0x6a46cc418589d2 0x323a016c235005a 0x133449041a98412) (w 0x1eac36683e702e2 0x8ac11e817301ae 0x168c2748a3b10c6 0x9dc6328d4705b6)) (q (w 0x6a20d6c5190cfa 0x26d405e4235831a 0x9de0be8016847b 0x51441481f31069) (w 0x26cc00585968623 0x49c096803f136a 0x46c11e400b8236 0xfe184831102c2))) (q (q (w 0x20a207ec0fd1059 0x119429a412d82b6 0x9b451784e1004a 0x102426584d10596) (w 0x26d469e8921034a 0x3f4188811b065a 0x5a401f812d003a 0x2e06a83090016)) (q (w 0xbb42ba81ed0755 0x41400080230e66 0x615882370542 0x1bac37280030341) (w 0x18f4397873505a6 0x7b402187b50756 0x584000829702e6 0x17840ea85c110e2)))) (q (q (q (w 0x2032000c3111876 0x22001c0070f5a 0x24e40dd8adb00c2 0x340a581e7106e) (w 0x63410f86ff0562 0x1fec15882371186 0xc0b0801305de 0xe000801d025a)) (q (w 0xc01a807b1081 0x6000801d025a 0x170420d8013013d 0x42f08c3b03aa) (w 0xba2001c00b0612 0xbe40cd817f0482 0x4b4009880d013e 0x2c00083110006))) (q (q (w 0x95442140018612 0x4a407582990352 0xcdc37681a1003e 0x63433e81f50e76) (w 0x38c59c40038b7e 0x16fc1168003102a 0x2cec31f818d09b2 0x26cc2cb89211a7a)) (q (w 0x87c37981d3065a 0xb43fd400382c2 0x212a004c8391082 0x6a414c8843051e) (w 0x2940c685bf0b82 0xc004832d0b2e 0xb643fd40038de6 0x1b0c5f682528017))))) (q (q (q (q (w 0x1a2c270800b0106 0xc00e86f3034a 0x20c5f682288017 0x740058009003f) (w 0x95a001c6f30006 0xa004c215049a 0xe000830901aa 0x8ec19c80230441)) (q (w 0x341c07a813d19da 0x2e33e82b107f6 0x125431e80231871 0x1eac38282970f6a) (w 0x1cec1f381010dda 0x7542008d610b82 0x1784536831d1bea 0x19f430988711bb6))) (q (q (w 0x7ba011c00b01da 0x3441b827509b2 0x74c011801d101a 0x7c0058161043e) (w 0x354011801d0016 0x8e427984988017 0x18fc26884d9167a 0x8e4d981ef055e)) (q (w 0x9640688410ff6 0x2ce4425802312bd 0x6342df85c10352 0x184c1968597014a) (w 0x92011c00b136a 0x26d4011801d003e 0x400180d50016 0x110c1e240018612)))) (q (q (q (w 0x2e0c26584e10a6a 0x5c42c86c3167e 0x441d817d01ba 0x3cc1d640018612) (w 0x13b42368dab092e 0x4c20d400387c6 0x9bc1cc89088017 0x58411e401f8a8a)) (q (w 0x5f400b86c3003a 0x20bc18785190016 0x37a40b8400b8026 0x6ec0fc818e802f) (w 0xc2412788368047 0x2f2012c01d001a 0x9418484a1101a 0x31405a402582c2))) (q (q (w 0x132c0c68050805b 0xfe11f881b1a92 0x5a012c0d50049 0x230a00bc88b05c2) (w 0x36b433e8c4f0046 0x5c15883510476 0x36b433e8c4f002f 0x258441740238476)) (q (w 0x4012802314c2 0x8ec00b400b8016 0x172c13a40179b5a 0x4fc40d813703a6) (w 0x8e0cb830304b2 0x7400680830ff9 0x19c0eb40238046 0x21c41c383130da6))))))) (q (q (q (q (q (q (w 0x5cc38187050dfe 0x19f418e808f043e 0x1a42008b62804b 0x9c42f480fb09de) (w 0x87c0e980250d16 0x354012c67d063a 0x8e28c80231c2a 0x15142c589db0465)) (q (w 0x30ec40a80439b32 0xe6405b882101de 0x14663d8811001a 0x36b411d83390785) (w 0x1440118d0703ba 0x138407f8a608047 0x2cfc5c1817d0996 0x2c8401240238046))) (q (q (w 0x8c005402583ba 0x9d409b40238002 0x58418187b30b96 0x6b40d24051843e) (w 0x7402882010b46 0x7740b0821f03a6 0x734366405185b6 0x96440d81370dfe)) (q (w 0x3441b81970606 0x33c06b82db107e 0x644398800280f7 0x6b40c2822b059e) (w 0x19f42d18ce709d2 0xc4da807a8007 0x92001c2db00a2 0x326400182db01aa)))) (q (q (q (w 0x9a430b8096804b 0x4946a48283093a 0x5cc0168a3b0246 0x339c27480171a1a) (w 0xb6c01280a70b46 0xc0ab867d063a 0x400580231932 0x2e28c83110007)) (q (w 0x35c00bc4051205 0x2c8458c817104fa 0x2b1c0cb80ab0b82 0x35ec31c831c8047) (w 0x2c18482dc804b 0x2543c3400b8006 0x212c42486b902f6 0x146006801c805b))) (q (q (w 0xc000824f005a 0x212c15d81ee805b 0x214404780ac80f7 0x366406a85971366) (w 0x7cc01288250072 0x41968e1500f6 0xb601680030016 0x1ee16a886d0149)) (q (w 0xc01681f310b1 0x24945be80448007 0x93c000402d832e 0x1141848836808b) (w 0x116001801d001a 0x20e2d780a91075 0x1ec31e8b551ae5 0x3544d9808f101e))))) (q (q (q (q (w 0xcb41cc880d004a 0x1140118309106e 0x20c000800b0006 0x1e7417f80018006) (w 0x43cd80010026 0x1e744f882288007 0x8e4dd800b8002 0x18cc022c5bf0151)) (q (w 0x79c1bd89430886 0x2c0a5834d0d76 0x8e00080230f52 0x2c011806d0f29) (w 0xc1a011c0030002 0x6bc05b83b9077e 0x8542a281fb04e6 0x177c603406d8cd2))) (q (q (w 0x1b43cf85c103aa 0xd343d183850d32 0x410a80230f4e 0x1ea2036c1e10cd2) (w 0x1b6000806d051e 0xa4c29f87b50091 0x1e7c10483990aba 0xc740ea85bf0b82)) (q (w 0xe14438867d0bc2 0x1e8417387a70f46 0x126000802300da 0x170418a80cb0149) (w 0x322c29786ae80f7 0x1ec3cf83990496 0x27406e80ef065a 0x1e9c1a6848f0d7a)))) (q (q (q (w 0x1ea4001802300da 0x1ea024c0010092 0x124104879f065a 0x12600080230f4e) (w 0x73a00fc215003d 0x7c036c79f065a 0x1243ca80230f4e 0x92c3cf401f8002)) (q (w 0xcb411381cf0996 0x1e5400f87a1070a 0x8c3d3879d0092 0x824036401f8002) (w 0x1e740248795003e 0x7e00080230f4e 0x15141cc80450ab9 0x12610a801f008b))) (q (q (w 0x1e9c02481310f3d 0x12600f80010046 0x56429185df12fd 0x68c2698447056a) (w 0x10bc2a88b59033a 0xd343d185410b82 0x8d2036c6650002 0x135c0548af50b7e)) (q (w 0x2ec036879f065a 0x1243d08ce30f52 0xc01187a7003e 0x7c024805b0002) (w 0x7e00080230f4e 0x3494011cb9f1435 0xe6402140498eee 0x38543cf80b701de)))))) (q (q (q (q (q (w 0x1e7400f800b0f4e 0x36043fa40438002 0x19f443880c504e2 0x2dc07780250f46) (w 0x38543cf83990526 0x1e7400f800b0f4e 0x10e00080430f42 0x10c3d489f101b9)) (q (w 0x1f2a021c0010f3a 0xe6402182b1065a 0x2c3d38e150f3e 0xb2005c01f0002) (w 0xc00f802d865a 0x10e00087a7050e 0x5c43d98b61002d 0x170458c80ab14ba))) (q (q (w 0x10c00087a3158e 0x162c0224017803e 0x2c6d180170f3e 0x28a00bc001003e) (w 0x34414a867f0b8e 0x243401b80a901b2 0x1e8c1c2832d09ae 0x338c3d48665069a)) (q (w 0x2c00f80170f42 0xde00080030086 0xe6410f80cb007d 0x14fc51681fe807f) (w 0x1cc0728194808b 0xfc13181c10366 0x338c465879f154a 0x5c3d08d370396)))) (q (q (q (w 0xdc3ca82b101f2 0x2c0218003004a 0x600087a3003e 0x17a001c6c30029) (w 0x40ba808900aa 0x560f180b88017 0x5e084820b034d 0x7e2f080490015)) (q (w 0x129411983c70a65 0x44322850b073a 0x2c09c859b002e 0x82c0ba8109006a) (w 0x23a441b40178002 0x5c4dd87fb1072 0x26ec41c40178016 0x1fea00fc01d003e))) (q (q (w 0x5e00b801f1376 0xb34474803b0609 0x4247801710a2 0x42466180350016) (w 0x41a00bc0130002 0x5d4105801708aa 0x42a00bc0010212 0x5d41a6875b058a)) (q (w 0xec123401f821e 0x9600b800b0002 0xde00b89bb009a 0x1744130830b00d5) (w 0x1b543df8761126a 0x34406c823f000a 0x315426b80a9043a 0x409083850592))))) (q (q (q (q (w 0xac401b80f90572 0x2a940ca40058016 0x71403982030896 0x409082850422) (w 0xfe00582b101f2 0x4841c2832d025d 0xdc002803f0002 0x1401d8a60800b)) (q (w 0x20aa002c00b0002 0xe1401d802500c6 0x20bc000800b0242 0xc00e4025802e) (w 0x400281870002 0x34406c85428007 0x4841c28c55043a 0x2c15880f90002))) (q (q (w 0x319a01bc00b1c2a 0x2e0c59684cb09c2 0x6040018037167e 0x940008005030e) (w 0x37401d884a804b 0xc70a80250302 0x400281870016 0xc03e80008007)) (q (w 0x1fe4016800a800b 0xe00280170006 0x35c4578807f0031 0x4001817517b2) (w 0x592001c02f0003 0x15141cc858b0316 0x353447640058002 0x11cc1cc808b0412)))) (q (q (q (w 0x1dda005c00100a6 0x5e2f08dd10046 0x4c06087bd0161 0x9607388568047) (w 0x3e000800f0f35 0x4037402d8016 0x2dc0778164806f 0xfe00083990412)) (q (w 0x4d41d88a690721 0x38c1178415187a 0x17843d08545040a 0xa9401b87a704ae) (w 0xb401787a3018e 0x4173800700a6 0xbc2a48286805b 0x8c3d040438002))) (q (q (w 0x1e6c02187a7002e 0x5e000802f0d32 0xb9c00385e104ad 0x8c00287a08047) (w 0x1e8c00b800d0f4e 0x5e000802d005e 0xec410b81b7017d 0x46558bd11782)) (q (w 0x10e00083e4805b 0x1e9c04384d70371 0x14c2a482870412 0x126001879d0002) (w 0x1242a48287007d 0x70416140498006 0x1c1c980b31a2e 0xa02026c1cb05ce))))))))) (q (q (q (q (q (q (q (w 0x1cec1428dc1041e 0xb9c00388d11a5a 0x19fc148852480ab 0x111c02a846d09c6) (w 0x135c5a98207009a 0xd43cd87a30176 0xc043b8404d8f52 0x29143ba80710832)) (q (w 0x157445785bf082e 0x15142c580430316 0xe643d3804d0f42 0x1e740248549050e) (w 0x10e0008003002e 0x2a641d28d6d1a21 0x374081818310d2 0x1e8407781cb0d7a))) (q (q (w 0xa1c1cc8005016e 0x12402187a90a92 0x4ba00bc0170006 0xdcc19080bf04ba) (w 0x6e40e8835502f2 0xd43cd800709ae 0x2c41940438002 0x20bc0ea4049801a)) (q (w 0x17840d4800b0b7e 0x402982e7000e 0x2c1048c56809b 0x1240298549009a) (w 0x3843c1404d8002 0xb74104800b010e 0x40298049009a 0x28406f82508017)))) (q (q (q (w 0xbcc06580588093 0x86403081c3142a 0x14c0fb81e70082 0x2412020c00101ea) (w 0x4ac59f80cd0e02 0x135c1518dbb01a6 0x3d4173800702da 0x14400b800b009b)) (q (w 0x103c02e83d48017 0xc416885db0102 0x6a46cc89270ca6 0x14c17383990412) (w 0x14400580010c26 0x12941b382788017 0x9202ac001123e 0x15408980190002))) (q (q (w 0x56c2398501005a 0x96000800b00a6 0x5c0128041007d 0x184c01f40258016) (w 0x122005c00b004a 0x8e443540258002 0x1b342378aa51386 0x3d417380070e62)) (q (w 0x2d4c61b81f4805b 0x2c0453b8b3f048a 0x15245c98dd309ae 0x14433e82e7000e) (w 0x22c5fc8a6c8083 0x4c00088390093 0x106028804100ab 0x1bec179872f01e1))))) (q (q (q (q (w 0x15bc2e481ed0c7a 0xce419d81d50aea 0x20b40e588710bc2 0x1661738007105e) (w 0x409080491b91 0x14402c804100aa 0x32c26580748083 0x51452b80c10116)) (q (w 0x15ba024c0010732 0x16fc30a8619008a 0xe8422289cb1a36 0xb9c0038dd3179e) (w 0x1160e5839905fa 0x1e0c02281bf05b9 0x72c21b8049106a 0x1560b68144808b))) (q (q (w 0x20d406e816d05b9 0xb1c022816900aa 0x12020c0510082 0x2c02080510c26) (w 0x51c50a4041802e 0x8ac6be404581ea 0x259c27482db015e 0x19f407a85190186)) (q (w 0x1662e380e880ab 0x16439d844d1659 0x194033802d0e8e 0x1c02a804500d2) (w 0x3d46d5804b05ce 0x104005805102ae 0x2e241114055802e 0x16e0e58d091b82)))) (q (q (q (w 0x14400b804d0081 0x1c6c4b5827e80bb 0xbd417985e50c72 0x3d40e58dc10b66) (w 0x21440f9883880bf 0x10402e805f000a 0x1443098055002e 0x415b400b8016)) (q (w 0x45408e8770802f 0x107400f834d04d6 0x3c00b82bd0cd6 0xada007c00b0002) (w 0x15a00fc0010016 0x1dc40a1804f02ba 0x19941064041883a 0x107460c404f8002))) (q (q (w 0x31c3d4804f0822 0xaf41c282a50006 0x3e000800f003e 0x2dc0ed80ef0081) (w 0xaf401d834d0732 0x3e00f800f0002 0x201426b8079054d 0x4029800d0412)) (q (w 0x262200fc00b0ff6 0x30404584cb17f2 0x1fec00780010ff2 0xc34118403b8016) (w 0x2f3c1518ae71aee 0x34402804182da 0x7c01d8801000e 0x7e005800f0ff6)))))) (q (q (q (q (q (w 0xee00f800d007d 0xfe00f800b05d5 0x3ec13284370899 0x3fc2658b5306b2) (w 0x13843888bed0e8a 0x55c43889eb1bb6 0x2004003867d00b2 0x143ff88050a32)) (q (w 0x2fb406e4005801a 0x2c28c8005100e 0xfc007803b003e 0x7e01281b4800b) (w 0x402982bd083a 0x640a180568077 0x10740ed80ef022e 0x415e8399016e))) (q (q (w 0xae000802a807f 0x9940ff818d05c5 0x185430c8ab1018a 0x12844908a770642) (w 0x426b820716a6 0x107408b8972809f 0x13c0248031106a 0xe840b6803b057a)) (q (w 0xc6015801d0002 0x11e0008013008d 0xc4023803f1051 0x2e005800f000a) (w 0x10463583cf1049 0x135c5e78b3f09d2 0x4015801d0076 0x15c1a187848063)))) (q (q (q (w 0x1b1420e8c0505ee 0xac00e803b057a 0x3c002800b0062 0x62015c0010d32) (w 0xaf418d841d063e 0x3bc000839903b6 0xac002803b816e 0xb7c20e8c048057)) (q (w 0xec00082bd1082 0x3c00280310056 0x34000821b0016 0x4017879a800b) (w 0x3600081768017 0xb02007c00104a1 0x406f402b8002 0xc600080e6805f))) (q (q (w 0x67a01dc0010141 0x415e403f8002 0x12600080be808f 0xb8a027c00105bd) (w 0x404d40518002 0x156000824280a7 0x7a202bc0010109 0x419a405d8002)) (q (w 0x1ae00083ca80c7 0x1042036c0010815 0x420c406f8002 0x6e000801a80e3) (w 0xd6a039c00105c9 0x415940758002 0xa6000802880f3 0x62203dc0010355))))) (q (q (q (q (w 0x412d407d8002 0x20e000815e80ff 0x262042c001057d 0xa1438140018002) (w 0x2cd400c40878516 0x17400c408980c6 0xc400c408b80da 0x1ec007408f805e)) (q (w 0x52c3d340958062 0xae03d802a812f 0x1ee03680710032 0x44536809711d5) (w 0x32dc270850b0f42 0x20446e80890c52 0x18c239806d00f6 0x89401d811880f7))) (q (q (w 0x1c623980710032 0xc26b8c0900f5 0x4422185f080f7 0x1384288850b0a52) (w 0x18c04088dd0112 0xbc0a08af28023 0x5b400880898076 0xc4015409788e6)) (q (w 0x25c03d402b8032 0x1ee04480188063 0x1dc59a82d70265 0xbc03f40898296) (w 0x18c04480190076 0x1b4015402f88e6 0x14b4017883e8057 0x20dc406883b0cfa)))) (q (q (q (w 0x9ea017c0050062 0x1e8438a8541038e 0xf459a862909c2 0x11cc3d1806300e2) (w 0x135c3488b530b9a 0x15404280030cfa 0x1cc00b4031800a 0x1401780550062)) (q (w 0x5ac5ad84128063 0x2cd43c2813300d2 0xc3ce847302a2 0x18c296883f00f6) (w 0x20dc239883b101a 0xbe0178031000a 0xc603b81e301b5 0x52c3168c370275))) (q (q (w 0x9140f385bf0b96 0x2c0422188330d22 0xe8429684d71726 0x20bc404867d02da) (w 0x2c415882900aa 0x6a01dc005005e 0x20bc41588090a5a 0xbc01d87f9000a)) (q (w 0xee12481bc805f 0x28c201ec1d905f5 0xe14063406383be 0x432036c02f053e) (w 0x11403080db0386 0xbc03682a501ea 0x34f426c8d3280c3 0x20ec40688371242))))))) (q (q (q (q (q (q (w 0x1c6002802f00da 0x1c419080310055 0x1964019814d0676 0x18441c8213049a) (w 0xbc15280f5107e 0x2df4122403180da 0x18637f873b0326 0x194016c0670059)) (q (w 0xcec2778061008a 0x93432c8033029a 0x19f441d880d0b22 0x20dc07a8dab107e) (w 0xbc152804b1072 0xbe018800500da 0x1b4017801b0ff5 0x20ec406852c805f))) (q (q (w 0x140368837005e 0xba009c013005f 0xc3d14031806e 0xc6018801c8067) (w 0x14b2025c0330a59 0x4c415882f1012 0x210a009c0050062 0xc442280230012)) (q (w 0x1ff40028013010a 0x12a004c005000e 0xc2011c031000e 0x5f4598404b8a5a) (w 0xbc2d88aed0d46 0xc84296867d0062 0xc400485c11a7a 0xb439d4009800e)))) (q (q (q (w 0x2bc0e48059008a 0x3d40ab82571b56 0x1c42280850ffa 0x1400980310012) (w 0x2bb40fe8044805b 0x8c003804b16e6 0x4c0048031005a 0x24400852c8013)) (q (w 0x260188007005a 0x6402481110079 0x2541a680630056 0x2caa011c009008e) (w 0x11c02e800d0076 0x251c3c3400d800a 0x27ac04884e102d6 0x1344421873b07ce))) (q (q (w 0x124490894d0996 0x1640be800d0642 0xbc422808502ae 0x2ce400480470cfa) (w 0x1401880230026 0x3459c852c801b 0x142009c0050062 0xc840098b73031a)) (q (w 0xc4004800d1676 0x36041802a8013 0x243cd80350f51 0x4402688348027) (w 0x94040802110ba 0xc3d4803902da 0x4600488070012 0x10bc6ea81eb0a95))))) (q (q (q (q (w 0x85400a40218b82 0x1d400c802110a2 0x216426584d109b2 0xe401280811096) (w 0x6c200ac0050012 0x5410386971062 0x21640a2883501ea 0x210401b885d0b82)) (q (w 0x2400187a91096 0x240088807000a 0xe404a801e8023 0x460048011008e) (w 0x1aec0a5807d1731 0x5600e801103ce 0xa24567844503d5 0x2d6415184d70742))) (q (q (w 0xc1417e80130b82 0x140048003002a 0x7e00180428033 0x86002804d0ff9) (w 0x2b3c3788027007d 0x135c26a8289040e 0x1704026880102da 0x4400c801f0042)) (q (w 0x1e200cc015000e 0x134414e401f840e 0x34542a58027003e 0x17042a08dd5085e) (w 0x1ac0a78314803f 0x53c0a940218196 0x32c066806b1a82 0x184c095812711c2)))) (q (q (q (w 0x1416e883701ea 0x43c240238012 0x7c41c802302d6 0xb743fd88371076) (w 0x6400a8011054a 0x49a000c009000a 0x5606e81690042 0x600881f30001)) (q (w 0x2cdc064863d0361 0x6600485c1172e 0x3200fc32704bd 0x44000866500de) (w 0x2400187a88003 0xbd43da827e801b 0x125400080090396 0x42a08b13011a))) (q (q (w 0x441f687a08023 0xcc0b7852509c2 0x135c0018013010a 0x7c444b4011800a) (w 0xa40a880490e7e 0x1dd415584690e16 0x7435d83550022 0x4152800d0006)) (q (w 0x9da008c01b002e 0xc3d380138d72 0x33f2001c011001a 0x199c5e783a10e1a) (w 0x209442c8127019a 0x5b402a80f51096 0xc00280090002 0x2400d88068023)))))) (q (q (q (q (q (w 0xdc42e40118022 0x2400888410012 0x10841788b648023 0x135c1d08bcf167e) (w 0x1c07a8dbd0506 0x4004800300aa 0x138c0a4401b800a 0xe845e7870d0842)) (q (w 0x6c40087fd02da 0x4001800700aa 0x296402d401b800a 0x20a407a811f1072) (w 0x4401a801b0ff6 0xe00e80010006 0x13c029815500ad 0xe0088003003a))) (q (q (w 0xc00880130039 0x23c0f282668007 0x46028800f0092 0x24009c05505b9) (w 0x252200dc001000a 0x6c422380f71006 0x1a5c41881990346 0x29740498289040e)) (q (w 0x17045ac84d7003e 0x5c00480010006 0x2c0198085070a 0x14152800d006a) (w 0x63419080508017 0x2c26b8acf0d2e 0x21400182a50b82 0xab430d400b800a)))) (q (q (q (w 0xa3404381670e92 0x400485c1050a 0x340f9800a802f 0x1400480130017) (w 0x10441b400d8002 0x6c0018007108a 0x4e00080050016 0x7600080690535)) (q (w 0x5c0e087890e9d 0xc2e0828b050a 0x1c9200bc0010012 0x34fc31082a90e1a) (w 0x5e00e8019002e 0x13402f801f1076 0x3d400180130b82 0x24000800b0036))) (q (q (w 0x200402087fa8027 0x6c00380030026 0x3a003c0010016 0x1bc047808b02c6) (w 0x135c59f8040801f 0x40018b390016 0x3c41b4013800a 0x11c00180131082)) (q (w 0x24002800d000e 0x1c28c8310800f 0x7cc425400d8012 0x3e0048005000e) (w 0x201c07a805f002d 0x7c003851910b2 0x3c2e0800d0016 0x7cc00480010006))))) (q (q (w 0x743c34001800e 0x11c42581bf167a 0x42002c009000a 0x2400080470072) (w 0x2459e80148013 0x1c0058003000a 0x1008e 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h44 h52 h58 h59 h62 h64 h78 h79 h81 h92 h96 h100 h106 h108 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u126 := (R u62 Z3158 62)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4059,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2841⟩,⟨(R u100 Z183 100),Z1182,(R u106 Z2152 106),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z541,(R Z1390 u92 92),(R u79 Z2415 79),Z3522⟩,⟨(R u96 Z822 96),(R u37 (R u1 Z1666 1) 37),Z2644,Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u92 92),(R u37 Z1960 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z349 u69 69),(R u96 Z1222 96),Z2211,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z565,Z1500,Z2450,Z3613⟩,⟨Z906,(R u106 Z1756 106),(R u100 Z2689 100),Z3933⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z443 65),(R u121 Z1271 121),(R u101 Z2311 101),(R u96 Z3309 96)⟩,⟨(R u79 Z657 79),(R (R Z1577 u15 15) u32 32),(R u57 Z2490 57),Z3670⟩,⟨(R Z934 u81 81),Z1817,(R u62 Z2764 62),Z4009⟩⟩,⟨⟨Z141,(R u21 Z1131 21),Z2051,(R u121 Z3036 121)⟩,⟨Z499,(R (R Z1338 u92 92) u122 122),Z2382,Z3424⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R Z2591 u122 122),Z3817⟩,⟨Z971,(R u37 Z1878 37),Z2811,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1018,(R u37 Z1913 37),Z2853⟩,⟨(R u100 Z187 100),Z1194,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R u79 Z545 79),Z1447,Z2420,Z3550⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2675,Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z2906⟩,⟨Z400,Z1227,(R Z2220 u108 108),Z3258⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u14 Z1517 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨Z922,Z1785,(R u100 Z2693 100),Z3939⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),Z2026,(R u121 Z2938 121)⟩,⟨Z455,(R Z1282 u81 81),Z2325,Z3318⟩,⟨(R u14 Z684 14),(R u96 Z1583 96),Z2541,Z3694⟩,⟨Z944,(R u100 Z1850 100),(R u62 Z2768 62),Z4020⟩⟩,⟨⟨Z158,(R u21 Z1142 21),(R u100 Z2056 100),(R u121 Z3040 121)⟩,⟨(R Z506 u78 78),Z1352,Z2388,Z3488⟩,⟨Z777,(R u96 Z1640 96),Z2610,Z3823⟩,⟨Z982,(R u101 Z1889 101),Z2815,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1027,(R u101 Z1935 101),Z2858⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1206 u32 32),Z2181,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),(R u79 Z2426 79),Z3559⟩,⟨Z895,Z1712,(R u100 Z2679 100),Z3922⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z2910⟩,⟨Z405,(R u57 Z1239 57),(R u37 Z2278 37),Z3262⟩,⟨(R Z612 u92 92),(R u96 Z1527 96),Z2475,Z3645⟩,⟨Z926,(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨(R u14 Z465 14),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 (R u14 Z2339 14) 62),Z3323⟩,⟨(R (R u14 Z693 14) u142 142),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3752⟩,⟨Z956,(R (R u100 Z1865 100) u108 108),Z2776,Z4026⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1156 85),(R Z2086 u42 42),(R (R Z3099 u108 108) u122 122)⟩,⟨Z520,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3496⟩,⟨Z795,(R u96 Z1652 96),(R (R Z2617 u52 52) u179 179),Z3866⟩,⟨(R Z986 u81 81),(R u101 Z1894 101),Z2827,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4091,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1037 u92 92),(R u101 Z1940 101),Z2875⟩,⟨(R u79 Z334 79),(R u96 Z1216 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),Z2435,Z3609⟩,⟨Z899,(R u106 (R u100 Z1752 100) 106),(R u100 Z2683 100),Z3927⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨(R u1 Z417 1),(R u57 Z1251 57),(R Z2299 u173 173),Z3298⟩,⟨(R (R Z616 u92 92) u108 108),Z1566,Z2485,Z3663⟩,⟨(R Z930 u81 81),(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),Z2046,(R u121 Z3026 121)⟩,⟨(R u14 Z476 14),Z1322,(R u62 (R u14 Z2349 14) 62),Z3351⟩,⟨(R u79 Z761 79),Z1592,Z2577,Z3773⟩,⟨Z967,(R (R u100 Z1869 100) u108 108),Z2798,Z4030⟩⟩,⟨⟨Z178,(R u85 Z1168 85),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z532,Z1384,Z2411,Z3506⟩,⟨(R u96 (R u79 Z811 79) 96),(R u96 Z1656 96),Z2630,Z3900⟩,⟨Z992,(R u101 Z1901 101),Z2837,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2849⟩,⟨Z184,Z1188,(R u106 Z2161 106),(R u57 Z3117 57)⟩,⟨Z542,(R Z1391 u92 92),Z2416,Z3524⟩,⟨(R u96 Z823 96),(R u37 (R u1 Z1672 1) 37),Z2645,Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1049 21),(R u37 Z1961 37),Z2888⟩,⟨Z353,(R u96 Z1223 96),(R Z2217 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z566,(R u14 Z1506 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨Z908,(R u106 Z1758 106),(R u100 Z2690 100),Z3934⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),Z2011,(R u121 Z2935 121)⟩,⟨(R u65 Z446 65),(R u121 Z1274 121),(R u101 Z2316 101),(R u96 Z3310 96)⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1578 u15 15) u32 32),Z2511,Z3689⟩,⟨Z936,(R u100 Z1845 100),Z2765,Z4015⟩⟩,⟨⟨Z147,(R u21 Z1133 21),Z2052,(R u121 Z3037 121)⟩,⟨(R u106 Z500 106),(R Z1339 u122 122),Z2383,Z3427⟩,⟨(R u79 Z774 79),(R u96 Z1634 96),(R Z2592 u122 122),Z3818⟩,⟨Z972,(R u37 Z1879 37),Z2812,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4084,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u101 Z1932 101),Z2854⟩,⟨Z188,Z1195,(R (R u106 Z2168 106) u122 122),(R Z3155 u126 126)⟩,⟨Z546,(R u21 Z1449 21),(R u79 Z2421 79),Z3551⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u100 Z2676 100),Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u37 Z1972 37),Z2907⟩,⟨Z401,(R u96 Z1228 96),(R Z2221 u108 108),Z3259⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u62 Z1518 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨Z923,(R Z1787 u36 36),Z2695,Z3981⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4147,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),Z2031,(R u121 Z2939 121)⟩,⟨Z459,Z1288,Z2329,Z3319⟩,⟨(R u14 Z687 14),(R u96 Z1584 96),Z2548,Z3696⟩,⟨Z945,(R u100 Z1851 100),(R u62 Z2770 62),Z4021⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1143 21),Z2064,(R u121 Z3041 121)⟩,⟨Z512,Z1353,Z2390,Z3489⟩,⟨(R u14 Z788 14),(R u96 Z1646 96),Z2613,Z3824⟩,⟨(R Z983 u81 81),(R u101 Z1890 101),Z2816,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u101 Z1936 101),Z2859⟩,⟨(R (R Z322 u5 5) u15 15),(R u96 Z1213 96),Z2183,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u21 Z1462 21),(R u79 Z2427 79),Z3560⟩,⟨Z896,(R (R Z1734 u36 36) u42 42),Z2680,Z3923⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4129,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z2911⟩,⟨Z406,(R u57 Z1242 57),(R u37 Z2281 37),Z3263⟩,⟨(R Z613 u108 108),(R u96 Z1537 96),(R Z2482 u108 108),Z3649⟩,⟨Z927,(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37),Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u100 Z2043 100),(R u121 Z2943 121)⟩,⟨(R u14 Z470 14),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2343 62),Z3325⟩,⟨(R (R u14 Z695 14) u142 142),(R u96 Z1588 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3755⟩,⟨Z957,(R (R u100 Z1866 100) u108 108),Z2791,Z4027⟩⟩,⟨⟨Z175,(R u85 Z1159 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3100 u92 92) u122 122)⟩,⟨Z521,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3500⟩,⟨(R u79 Z808 79),(R u96 (R Z1653 u92 92) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3868⟩,⟨(R Z988 u81 81),(R u101 Z1895 101),Z2829,Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,Z1038,Z1957,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z335 79),(R u96 Z1217 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3225⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),Z2437,Z3610⟩,⟨Z901,(R u106 (R u100 Z1753 100) 106),(R u100 Z2685 100),Z3930⟩⟩,⟨⟨⟨Z87,Z4135,Z87,Z87⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨(R u65 Z434 65),Z1256,(R u101 Z2304 101),(R u96 Z3299 96)⟩,⟨(R (R Z617 u92 92) u108 108),Z1571,(R Z2486 u108 108),Z3665⟩,⟨(R Z931 u81 81),Z1808,(R u101 (R u85 Z2745 85) 101),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u100 Z2048 100),(R u121 Z3027 121)⟩,⟨Z488,Z1331,(R u106 Z2356 106),Z3373⟩,⟨(R u79 Z765 79),(R u79 Z1596 79),Z2583,Z3774⟩,⟨Z968,(R (R u100 Z1870 100) u108 108),(R Z2803 u126 126),Z4033⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1170 85),(R u121 Z2106 121),Z3105⟩,⟨(R Z533 u15 15),Z1387,(R u79 Z2412 79),Z3517⟩,⟨(R u79 Z812 79),(R u96 (R Z1657 u92 92) 96),Z2641,Z3901⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),Z2838,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4061,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2850⟩,⟨(R u100 Z185 100),Z1189,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨(R u79 Z543 79),(R Z1392 u92 92),(R u79 Z2417 79),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),Z2646,Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),(R u37 Z1969 37),Z2899⟩,⟨(R Z374 u136 136),(R u96 Z1225 96),(R Z2218 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z576,(R u62 Z1507 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨Z920,Z1765,Z2691,Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z2019,(R u121 Z2936 121)⟩,⟨(R u65 Z447 65),(R u121 Z1277 121),(R u101 Z2317 101),(R Z3311 u126 126)⟩,⟨(R u14 Z674 14),(R u96 Z1580 96),(R u121 Z2516 121),Z3690⟩,⟨Z941,(R u100 Z1847 100),Z2766,Z4017⟩⟩,⟨⟨Z149,(R u21 Z1140 21),(R u100 Z2054 100),(R u121 Z3038 121)⟩,⟨(R u106 Z501 106),(R (R Z1340 u92 92) u122 122),Z2385,Z3430⟩,⟨(R u79 Z775 79),(R u96 Z1635 96),(R Z2593 u122 122),Z3820⟩,⟨Z979,(R u37 Z1882 37),Z2813,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4085,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1021,(R u101 Z1933 101),Z2855⟩,⟨(R u14 Z261 14),Z1201,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u62 Z3167 62)⟩,⟨Z547,(R u21 Z1452 21),(R u79 Z2424 79),Z3555⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2677,Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u37 Z1974 37),Z2908⟩,⟨Z403,Z1231,Z2222,Z3260⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u62 (R u14 Z1519 14) 62),Z2464,Z3642⟩,⟨Z924,(R Z1788 u36 36),Z2700,Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R Z2033 u36 36),(R u121 Z2940 121)⟩,⟨(R u14 Z460 14),Z1305,(R u62 Z2332 62),Z3321⟩,⟨(R u14 Z688 14),(R u96 (R u79 Z1585 79) 96),Z2560,Z3703⟩,⟨Z946,(R u100 Z1854 100),(R u62 Z2771 62),Z4024⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1144 21),(R u57 Z2076 57),Z3052⟩,⟨Z515,Z1358,Z2394,Z3491⟩,⟨(R u14 Z790 14),(R u96 Z1647 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3825⟩,⟨(R Z984 u81 81),(R u101 Z1891 101),Z2823,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R u101 Z1937 101),Z2862⟩,⟨(R (R Z326 u5 5) u15 15),Z1214,Z2188,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z554,(R u85 Z1478 85),(R u79 Z2428 79),Z3606⟩,⟨Z897,(R u106 (R u100 Z1749 100) 106),(R u100 Z2681 100),Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u37 Z2287 37),Z3295⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1551 u78 78) u126 126),(R Z2483 u108 108),Z3651⟩,⟨Z928,(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨(R u14 Z471 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3327⟩,⟨(R u79 Z757 79),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3756⟩,⟨Z959,(R u100 Z1867 100),Z2792,Z4028⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1166 85),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z522,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3501⟩,⟨(R u96 (R u79 Z809 79) 96),(R u96 (R Z1654 u92 92) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3895⟩,⟨Z989,(R u101 Z1896 101),Z2830,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1039 u92 92),Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z343 79),(R u96 Z1219 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨Z558,(R u85 Z1493 85),Z2439,Z3611⟩,⟨Z903,(R u100 Z1754 100),Z2686,Z3931⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,(R u21 Z1079 21),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨(R u65 Z437 65),(R u121 Z1265 121),(R u101 Z2307 101),(R u96 Z3300 96)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1574 u15 15) u32 32),(R Z2487 u108 108),Z3666⟩,⟨(R Z932 u81 81),Z1809,(R u101 (R u85 Z2746 85) 101),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u100 Z2049 100),(R u121 Z3028 121)⟩,⟨(R u106 Z489 106),(R (R Z1336 u92 92) u122 122),(R u106 Z2366 106),Z3382⟩,⟨(R u79 Z771 79),Z1597,(R Z2588 u122 122),Z3810⟩,⟨Z969,(R u37 Z1873 37),(R Z2804 u126 126),Z4034⟩⟩,⟨⟨Z181,(R u85 Z1171 85),(R u121 Z2109 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z538 u15 15),(R Z1388 u92 92),Z2413,Z3519⟩,⟨(R u96 (R u79 Z813 79) 96),(R u96 (R Z1658 u92 92) 96),Z2642,Z3902⟩,⟨Z1001,Z1905,Z2839,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1016,(R u37 Z1911 37),Z2852⟩,⟨(R u100 Z186 100),Z1192,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨(R u79 Z544 79),Z1393,(R u79 Z2418 79),Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2674,Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2901⟩,⟨(R Z378 u136 136),(R u96 Z1226 96),(R Z2219 u108 108),Z3252⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u62 (R u14 Z1510 14) 62),(R (R Z2459 u64 64) u176 176),Z3635⟩,⟨Z921,Z1782,(R u100 Z2692 100),Z3936⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4143,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1102 u150 150),Z2025,(R u121 Z2937 121)⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),(R u101 Z2320 101),Z3317⟩,⟨(R u14 Z683 14),(R u96 (R u79 Z1582 79) 96),(R Z2537 u81 81),Z3691⟩,⟨Z943,(R u100 Z1848 100),(R u62 Z2767 62),Z4018⟩⟩,⟨⟨Z155,(R u21 Z1141 21),(R u100 Z2055 100),(R u121 Z3039 121)⟩,⟨(R u106 Z505 106),Z1341,Z2387,Z3445⟩,⟨(R u79 Z776 79),(R u96 Z1636 96),Z2594,Z3821⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),Z2814,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u101 Z1934 101),Z2856⟩,⟨(R Z270 u5 5),(R Z1204 u32 32),Z2170,(R u62 Z3178 62)⟩,⟨Z548,(R u21 Z1456 21),Z2425,Z3557⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2678,Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R Z1983 u167 167),Z2909⟩,⟨Z404,Z1235,Z2276,Z3261⟩,⟨Z596,(R u62 (R u14 Z1520 14) 62),Z2465,Z3644⟩,⟨Z925,(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R Z2034 u36 36),(R u121 Z2941 121)⟩,⟨Z462,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2333 14),Z3322⟩,⟨(R u14 Z690 14),(R u96 Z1586 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3750⟩,⟨Z954,(R u100 Z1856 100),(R u62 Z2773 62),Z4025⟩⟩,⟨⟨Z172,(R Z1154 u151 151),(R u57 Z2080 57),Z3083⟩,⟨Z516,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2399,Z3495⟩,⟨(R u14 Z792 14),(R u96 Z1648 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3854⟩,⟨(R Z985 u81 81),(R u101 Z1892 101),Z2824,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1036 u92 92),(R u101 Z1939 101),Z2863⟩,⟨(R u79 Z331 79),Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),Z2429,Z3608⟩,⟨Z898,(R u100 Z1750 100),Z2682,Z3926⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨(R u1 Z415 1),(R u57 Z1248 57),(R u37 Z2291 37),(R u96 Z3297 96)⟩,⟨(R (R Z615 u92 92) u108 108),Z1553,(R Z2484 u108 108),Z3661⟩,⟨Z929,(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),Z2045,(R (R u121 Z2945 121) u122 122)⟩,⟨Z473,Z1319,(R u62 (R u14 Z2345 14) 62),Z3328⟩,⟨(R u79 Z758 79),(R u79 Z1591 79),Z2571,Z3769⟩,⟨Z962,(R (R u100 Z1868 100) u108 108),Z2795,Z4029⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1167 85),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z528,Z1379,Z2409,Z3505⟩,⟨(R u79 Z810 79),(R u96 (R Z1655 u92 92) 96),Z2627,Z3898⟩,⟨Z990,(R u101 Z1898 101),Z2832,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z344 79),Z1221,(R (R Z2196 u59 59) u171 171),Z3231⟩,⟨Z562,Z1496,Z2444,Z3612⟩,⟨Z904,(R u106 Z1755 106),(R u100 Z2687 100),Z3932⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4137,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨(R u65 Z440 65),(R u121 Z1268 121),(R u101 Z2310 101),(R u96 Z3308 96)⟩,⟨(R u79 Z656 79),(R (R Z1576 u15 15) u32 32),Z2488,Z3668⟩,⟨(R Z933 u81 81),Z1811,Z2753,Z4006⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R u21 Z1130 21),(R u100 Z2050 100),(R u121 Z3029 121)⟩,⟨(R u106 Z495 106),(R (R Z1337 u92 92) u122 122),(R (R Z2379 u78 78) u126 126),Z3384⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),(R Z2589 u122 122),Z3816⟩,⟨Z970,(R u37 Z1875 37),Z2806,Z4036⟩⟩,⟨⟨(R u100 Z182 100),Z1180,(R u106 Z2150 106),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z539 79),(R Z1389 u92 92),Z2414,Z3521⟩,⟨(R u96 Z820 96),Z1659,Z2643,Z3904⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z2840,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
