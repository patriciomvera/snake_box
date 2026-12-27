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
private def s1885765 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15101206673) (lf 3162443) (lf 141838207991812)) (node (lf 1269787) (lf 17114587355) (lf 125356540198966) (lf 1269787)) (node (lf 7315365933) (lf 69826572574799) (lf 7315365933) (lf 7315365933)) (node (lf 17114325175) (lf 69827176546366) (lf 17114325175) (lf 17114325175))) (node (node (lf 22541666164741) (lf 52232641372183) (lf 3309923) (lf 22541666164741)) (node (lf 6509830169) (lf 1153045214564941984) (lf 6509830169) (lf 6509830169)) (node (lf 3691421747) (lf 62129722499121) (lf 3691421747) (lf 3691421747)) (node (lf 14430101703) (lf 17248952545) (lf 14430101703) (lf 14430101703))) (node (node (lf 29138736029715) (lf 1810525) (lf 1179664) (lf 29138736029715)) (node (lf 30239724216359) (lf 60480052543558) (lf 30239724216359) (lf 30239724216359)) (node (lf 12617949332) (lf 16779231442) (lf 12617949332) (lf 12617949332)) (node (lf 7315628109) (lf 3326231) (lf 7315628109) (lf 7315628109))) (node (node (lf 10256632912558071889926) (lf 69825498701915) (lf 1835104) (lf 10256632912558071889926)) (node (lf 26391030841352) (lf 1941613) (lf 26391030841352) (lf 26391030841352)) (node (lf 8254906427) (lf 2072701) (lf 8254906427) (lf 8254906427)) (node (lf 14966989007) (lf 3309873) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 2483200005) (lf 5839151123) (lf 3293515) (lf 2483200005)) (node (lf 4093911061) (lf 17114587343) (lf 125358687682646) (lf 4093911061)) (node (lf 4228243495) (lf 13503521126143398363182) (lf 4228243495) (lf 4228243495)) (node (lf 1153025970829394080) (lf 9445881521099734106302) (lf 1153025970829394080) (lf 1153025970829394080))) (node (node (lf 11342651529) (lf 51682885550102) (lf 3244397) (lf 11342651529)) (node (lf 15100813465) (lf 194620404039779) (lf 15100813465) (lf 15100813465)) (node (lf 3691405331) (lf 62129655382064) (lf 3691405331) (lf 3691405331)) (node (lf 127557309087940) (lf 3227907) (lf 127557309087940) (lf 127557309087940))) (node (node (lf 29138736029701) (lf 6510321741) (lf 1245208) (lf 29138736029701)) (node (lf 56627600613383) (lf 135255904026855) (lf 56627600613383) (lf 56627600613383)) (node (lf 34088551858198) (lf 16577781975) (lf 34088551858198) (lf 34088551858198)) (node (lf 15906480325) (lf 3211559) (lf 15906480325) (lf 15906480325))) (node (node (lf 118209782161559) (lf 69825364451415) (lf 2064508) (lf 118209782161559)) (node (lf 127555161366664) (lf 68726792429645) (lf 127555161366664) (lf 127555161366664)) (node (lf 4094074925) (lf 68726725247036) (lf 4094074925) (lf 4094074925)) (node (lf 1712209) (lf 3277107) (lf 1712209) (lf 1712209)))) (node (node (node (lf 4764803079) (lf 14765670596) (lf 3244369) (lf 4764803079)) (node (lf 6241296397) (lf 53332690051105) (lf 131956697071716) (lf 6241296397)) (node (lf 26941189333009) (lf 132507192058063) (lf 26941189333009) (lf 26941189333009)) (node (lf 1679557) (lf 141304359002353) (lf 1679557) (lf 1679557))) (node (node (lf 13892722831) (lf 1108003719927611542) (lf 3211631) (lf 13892722831)) (node (lf 15100813457) (lf 59380406698052) (lf 15100813457) (lf 15100813457)) (node (lf 32988906012708) (lf 1007667) (lf 32988906012708) (lf 32988906012708)) (node (lf 181425459019852) (lf 3326211) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1237015) (lf 139103322218715) (lf 125354526933016) (lf 1237015)) (node (lf 10847144907794660253702) (lf 15638257893) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16510337207) (lf 8523849851) (lf 16510337207) (lf 16510337207)) (node (lf 6376005711) (lf 3195179) (lf 6376005711) (lf 6376005711))) (node (node (lf 18143619768329) (lf 140202833862875) (lf 138549740404776) (lf 18143619768329)) (node (lf 483375) (lf 13429788191944442740780) (lf 483375) (lf 483375)) (node (lf 1564735) (lf 1153060609606779068) (lf 1564735) (lf 1564735)) (node (lf 53331750395921) (lf 3350935) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 4765048839) (lf 14765555860) (lf 3211615) (lf 4765048839)) (node (lf 855771900466610318) (lf 53332622934048) (lf 139653412798566) (lf 855771900466610318)) (node (lf 11216124826914795126800) (lf 131957436235982) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 56630687948871) (lf 17249067233) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1543675923) (lf 6241869907) (lf 3342703) (lf 1543675923)) (node (lf 55528894308389) (lf 15839592677) (lf 55528894308389) (lf 55528894308389)) (node (lf 1540277) (lf 67076786634802) (lf 1540277) (lf 1540277)) (node (lf 6241787981) (lf 3195149) (lf 6241787981) (lf 6241787981))) (node (node (lf 47830433718279) (lf 139103322218701) (lf 1376296) (lf 47830433718279)) (node (lf 26940786663433) (lf 16175145189) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228358203) (lf 8523833403) (lf 4228358203) (lf 4228358203)) (node (lf 5302181903) (lf 3326251) (lf 5302181903) (lf 5302181903))) (node (node (lf 17593863929864) (lf 140202833862863) (lf 125356405981236) (lf 17593863929864)) (node (lf 3288702989) (lf 131957302001868) (lf 3288702989) (lf 3288702989)) (node (lf 1432213954964701230) (lf 69827243663455) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15101206735) (lf 3342661) (lf 15101206735) (lf 15101206735))))) (node (node (node (node (lf 1409359877) (lf 16174948497) (lf 3195211) (lf 1409359877)) (node (lf 1270064576834265106) (lf 140202699579599) (lf 131953610063926) (lf 1270064576834265106)) (node (lf 3288719399) (lf 69826438291535) (lf 3288719399) (lf 3288719399)) (node (lf 104466222547104) (lf 69827176415294) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 22541666230281) (lf 51682885648454) (lf 3342691) (lf 22541666230281)) (node (lf 6509830161) (lf 1153045214564843680) (lf 6509830161) (lf 6509830161)) (node (lf 3959857203) (lf 62129789829200) (lf 3959857203) (lf 3959857203)) (node (lf 15503909063) (lf 3162371) (lf 15503909063) (lf 15503909063))) (node (node (lf 3556941843) (lf 68725987057755) (lf 125353990062096) (lf 3556941843)) (node (lf 56628003282983) (lf 60480052543526) (lf 56628003282983) (lf 56628003282983)) (node (lf 1499191) (lf 17114783975) (lf 1499191) (lf 1499191)) (node (lf 14027432133) (lf 3244315) (lf 14027432133) (lf 14027432133))) (node (node (lf 10256777044238822162438) (lf 53332690001999) (lf 1867876) (lf 10256777044238822162438)) (node (lf 26391030824968) (lf 68727060930661) (lf 26391030824968) (lf 26391030824968)) (node (lf 1548349) (lf 68727664902236) (lf 1548349) (lf 1548349)) (node (lf 16040845519) (lf 3326257) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 4630683653) (lf 1522266157846519826) (lf 3342667) (lf 4630683653)) (node (lf 6241394709) (lf 9371954918371161194702) (lf 138552827412566) (lf 6241394709)) (node (lf 7449468967) (lf 13503584177088541343790) (lf 7449468967) (lf 7449468967)) (node (lf 140750240481440) (lf 9445881521099733975230) (lf 140750240481440) (lf 140750240481440))) (node (node (lf 9887797121270329483268) (lf 1108007568553951430) (lf 3309933) (lf 9887797121270329483268)) (node (lf 1319057) (lf 1876069) (lf 1319057) (lf 1319057)) (node (lf 11289668611578937106450) (lf 132507192107241) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1044949476048404616) (lf 3252619) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 3556941829) (lf 8389402717) (lf 98966247473176) (lf 3556941829)) (node (lf 56628540203047) (lf 130857454854342) (lf 56628540203047) (lf 56628540203047)) (node (lf 30239925518358) (lf 16577781943) (lf 30239925518358) (lf 30239925518358)) (node (lf 15906611405) (lf 3227943) (lf 15906611405) (lf 15906611405))) (node (node (lf 14429905047) (lf 69825364418639) (lf 2080894) (lf 14429905047)) (node (lf 15570641032) (lf 68726792429613) (lf 15570641032) (lf 15570641032)) (node (lf 8389107765) (lf 139104127525053) (lf 8389107765) (lf 8389107765)) (node (lf 62128917192783) (lf 3211583) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1543626759) (lf 14765670548) (lf 3293521) (lf 1543626759)) (node (lf 6241624085) (lf 53332689952801) (lf 138553766936676) (lf 6241624085)) (node (lf 62125695688745) (lf 140203907735759) (lf 62125695688745) (lf 62125695688745)) (node (lf 1876165) (lf 141304359002337) (lf 1876165) (lf 1876165))) (node (node (lf 1771031555610981269512) (lf 1108007568553853078) (lf 3244399) (lf 1771031555610981269512)) (node (lf 29140078370853) (lf 59380406698020) (lf 29140078370853) (lf 29140078370853)) (node (lf 32988906012692) (lf 811091) (lf 32988906012692) (lf 32988906012692)) (node (lf 14631420108) (lf 3350935) (lf 14631420108) (lf 14631420108))) (node (node (lf 30238247673875) (lf 16980353243) (lf 126454038577176) (lf 30238247673875)) (node (lf 1384489) (lf 16175145191) (lf 1384489) (lf 1384489)) (node (lf 135252682399894) (lf 8389615707) (lf 135252682399894) (lf 135252682399894)) (node (lf 7449747535) (lf 3244331) (lf 7449747535) (lf 7449747535))) (node (node (lf 17593863946260) (lf 15101321435) (lf 139649252048936) (lf 17593863946260)) (node (lf 163831125229612) (lf 139104396091621) (lf 163831125229612) (lf 163831125229612)) (node (lf 69823216705591) (lf 1139548160517701820) (lf 69823216705591) (lf 69823216705591)) (node (lf 62128917192721) (lf 3178821) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1122313) (lf 1761367) (lf 3277151) (lf 1122313)) (node (lf 999903581619568790) (lf 53332622835744) (lf 138554572243056) (lf 999903581619568790)) (node (lf 11879653521) (lf 1974385) (lf 11879653521) (lf 11879653521)) (node (lf 56630687883271) (lf 141304224686305) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 5570207763) (lf 6376087635) (lf 3252619) (lf 5570207763)) (node (lf 55528088969221) (lf 15571132612) (lf 55528088969221) (lf 55528088969221)) (node (lf 12617949332) (lf 2056439) (lf 12617949332) (lf 12617949332)) (node (lf 7315529805) (lf 3211535) (lf 7315529805) (lf 7315529805))) (node (node (lf 47832447000599) (lf 16980353229) (lf 1474612) (lf 47832447000599)) (node (lf 26940786647049) (lf 132506789388457) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094124083) (lf 8255135803) (lf 4094124083) (lf 4094124083)) (node (lf 7449862223) (lf 3178801) (lf 7449862223) (lf 7449862223))) (node (node (lf 87971199107220) (lf 15101321423) (lf 126455917625396) (lf 87971199107220)) (node (lf 7315267629) (lf 138554573168844) (lf 7315267629) (lf 7315267629)) (node (lf 1564855) (lf 69827243532351) (lf 1564855) (lf 1564855)) (node (lf 14027448465) (lf 3211591) (lf 14027448465) (lf 14027448465))))) (node (node (node (node (lf 2483101701) (lf 1728595) (lf 3244363) (lf 2483101701)) (node (lf 2214813717) (lf 14967038159) (lf 138550679928886) (lf 2214813717)) (node (lf 4228259887) (lf 69826438291503) (lf 4228259887) (lf 4228259887)) (node (lf 140750240579760) (lf 69826371108926) (lf 140750240579760) (lf 140750240579760))) (node (node (lf 9740061023700435124228) (lf 51682885648406) (lf 3178861) (lf 9740061023700435124228)) (node (lf 53328528744465) (lf 1153045214430625952) (lf 53328528744465) (lf 53328528744465)) (node (lf 3557187603) (lf 62129789829168) (lf 3557187603) (lf 3557187603)) (node (lf 127008023109831) (lf 3187075) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1677893637) (lf 6510321755) (lf 131951059927056) (lf 1677893637)) (node (lf 30239321546759) (lf 56631426072614) (lf 30239321546759) (lf 30239321546759)) (node (lf 34638307581975) (lf 17114783959) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832771277) (lf 3178789) (lf 14832771277) (lf 14832771277))) (node (node (lf 12282175639) (lf 69825498701911) (lf 1884262) (lf 12282175639)) (node (lf 11812544648) (lf 62129722662989) (lf 11812544648) (lf 11812544648)) (node (lf 4094124085) (lf 68727664902204) (lf 4094124085) (lf 4094124085)) (node (lf 14966972559) (lf 3195187) (lf 14966972559) (lf 14966972559)))) (node (node (node (lf 1543577607) (lf 1761491) (lf 3178833) (lf 1543577607)) (node (lf 6241624097) (lf 1843297) (lf 125359358771296) (lf 6241624097)) (node (lf 7449600047) (lf 13503584176538181550126) (lf 7449600047) (lf 7449600047)) (node (lf 1613893) (lf 9445881521099197104318) (lf 1613893) (lf 1613893))) (node (node (lf 1671309) (lf 999917328870719638) (lf 3342701) (lf 1671309)) (node (lf 1843361) (lf 59930162520101) (lf 1843361) (lf 1843361)) (node (lf 1482805) (lf 1007715) (lf 1482805) (lf 1482805)) (node (lf 745549) (lf 3260675) (lf 745549) (lf 745549))) (node (node (lf 12147957909) (lf 8389369933) (lf 100065759117336) (lf 12147957909)) (node (lf 56628540137479) (lf 135255501365446) (lf 56628540137479) (lf 56628540137479)) (node (lf 34088551759894) (lf 16577650871) (lf 34088551759894) (lf 34088551759894)) (node (lf 1695823) (lf 3260711) (lf 1695823) (lf 1695823))) (node (node (lf 1253401) (lf 12913288357382577635406) (lf 100066832859176) (lf 1253401)) (node (lf 127555161366664) (lf 13429734148748914294828) (lf 127555161366664) (lf 127555161366664)) (node (lf 8389107757) (lf 1153060609606910172) (lf 8389107757) (lf 8389107757)) (node (lf 53331750412305) (lf 3277119) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 2617434119) (lf 14094467220) (lf 3162451) (lf 2617434119)) (node (lf 414348759649124364) (lf 53332555735073) (lf 139653278580836) (lf 414348759649124364)) (node (lf 62125695672361) (lf 140203773452495) (lf 62125695672361) (lf 62125695672361)) (node (lf 15369609413) (lf 17249067261) (lf 15369609413) (lf 15369609413))) (node (node (lf 2951623176328392572936) (lf 1794139) (lf 3285391) (lf 2951623176328392572936)) (node (lf 55528357437477) (lf 55531914428452) (lf 55528357437477) (lf 55528357437477)) (node (lf 29140413874196) (lf 811059) (lf 29140413874196) (lf 29140413874196)) (node (lf 1679437) (lf 3178761) (lf 1679437) (lf 1679437))) (node (node (lf 47830433718291) (lf 15101305037) (lf 131951596797976) (lf 47830433718291)) (node (lf 26940786663461) (lf 132506789404841) (lf 26940786663461) (lf 26940786663461)) (node (lf 16510279830) (lf 8389615675) (lf 16510279830) (lf 16510279830)) (node (lf 6375989319) (lf 3260715) (lf 6375989319) (lf 6375989319))) (node (node (lf 13745371906056) (lf 123710025162959) (lf 100067638165556) (lf 13745371906056)) (node (lf 3288703013) (lf 139104396091597) (lf 3288703013) (lf 3288703013)) (node (lf 69823216672815) (lf 1153060608667254972) (lf 69823216672815) (lf 69823216672815)) (node (lf 12396644407632502292496) (lf 3195205) (lf 12396644407632502292496) (lf 12396644407632502292496)))) (node (node (node (lf 22541666164743) (lf 52232641470487) (lf 3293535) (lf 22541666164743)) (node (lf 1318945) (lf 53332488618016) (lf 139654083887216) (lf 1318945)) (node (lf 16174686377) (lf 62129856946257) (lf 16174686377) (lf 16174686377)) (node (lf 1468220762757849094) (lf 17249050865) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 1220629) (lf 6376087579) (lf 3187075) (lf 1220629)) (node (lf 10773132750418941878276) (lf 15839568068) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1482900) (lf 2023635) (lf 1482900) (lf 1482900)) (node (lf 6241755205) (lf 3211543) (lf 6241755205) (lf 6241755205))) (node (node (lf 47832446984211) (lf 1826911) (lf 1490998) (lf 47832446984211)) (node (lf 26391030841380) (lf 15638241449) (lf 26391030841380) (lf 26391030841380)) (node (lf 8254890043) (lf 17114833147) (lf 8254890043) (lf 8254890043)) (node (lf 7449731087) (lf 3211569) (lf 7449731087) (lf 7449731087))) (node (node (lf 87971199107208) (lf 17114603743) (lf 138550545711156) (lf 87971199107208)) (node (lf 4094009381) (lf 1957999) (lf 4094009381) (lf 4094009381)) (node (lf 17114325175) (lf 69826438225983) (lf 17114325175) (lf 17114325175)) (node (lf 15101206733) (lf 3227975) (lf 15101206733) (lf 15101206733))))) (node (node (node (node (lf 4630585349) (lf 6107619411) (lf 3260747) (lf 4630585349)) (node (lf 4093911067) (lf 17114587351) (lf 139650191573046) (lf 4093911067)) (node (lf 7449485359) (lf 13503584177088541540430) (lf 7449485359) (lf 7449485359)) (node (lf 140750240579744) (lf 9445881521099734106334) (lf 140750240579744) (lf 140750240579744))) (node (node (lf 11342585993) (lf 47834259308566) (lf 3195245) (lf 11342585993)) (node (lf 1319065) (lf 6913040483) (lf 1319065) (lf 1319065)) (node (lf 3959873587) (lf 62129789599792) (lf 3959873587) (lf 3959873587)) (node (lf 15637995657) (lf 3195139) (lf 15637995657) (lf 15637995657))) (node (node (lf 3556974613) (lf 68725987057741) (lf 139647641436176) (lf 3556974613)) (node (lf 56628540153895) (lf 60480052314150) (lf 56628540153895) (lf 56628540153895)) (node (lf 34088551858214) (lf 17114783927) (lf 34088551858214) (lf 34088551858214)) (node (lf 15906513101) (lf 3309861) (lf 15906513101) (lf 15906513101))) (node (node (lf 14429659287) (lf 69825498701903) (lf 1966192) (lf 14429659287)) (node (lf 15570698409) (lf 62129722662957) (lf 15570698409) (lf 15570698409)) (node (lf 8389107771) (lf 68727664771132) (lf 8389107771) (lf 8389107771)) (node (lf 8781650092566125265038) (lf 3227955) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 2617319431) (lf 1794259) (lf 3211601) (lf 2617319431)) (node (lf 4093812749) (lf 53332690051153) (lf 126459138850916) (lf 4093812749)) (node (lf 1450033) (lf 140203907735783) (lf 1450033) (lf 1450033)) (node (lf 178125984538628) (lf 9445881518900173848766) (lf 178125984538628) (lf 178125984538628))) (node (node (lf 1216014783430647814) (lf 1108007568553951382) (lf 3162479) (lf 1216014783430647814)) (node (lf 15100813465) (lf 59930162274341) (lf 15100813465) (lf 15100813465)) (node (lf 33538661720085) (lf 1007699) (lf 33538661720085) (lf 33538661720085)) (node (lf 745551) (lf 3293443) (lf 745551) (lf 745551))) (node (node (lf 12080840853) (lf 15101305051) (lf 117657945423896) (lf 12080840853)) (node (lf 10846928735012546469894) (lf 135255904018630) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12752183446) (lf 2056315) (lf 12752183446) (lf 12752183446)) (node (lf 5436465223) (lf 3162411) (lf 5436465223) (lf 5436465223))) (node (node (lf 13745439023113) (lf 123710025195735) (lf 117659019165736) (lf 13745439023113)) (node (lf 483373) (lf 13429788193594314162220) (lf 483373) (lf 483373)) (node (lf 16980091061) (lf 1153060609606910140) (lf 16980091061) (lf 16980091061)) (node (lf 62128917192781) (lf 3326271) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 4764917767) (lf 120960373522580) (lf 3162463) (lf 4764917767)) (node (lf 414364153214615564) (lf 53332622934096) (lf 138553901154406) (lf 414364153214615564)) (node (lf 62125695639569) (lf 139654084813030) (lf 62125695639569) (lf 62125695639569)) (node (lf 1630279) (lf 17249067249) (lf 1630279) (lf 1630279))) (node (node (lf 7674638256168252850316) (lf 6376104027) (lf 3309935) (lf 7674638256168252850316)) (node (lf 29139809902597) (lf 59380406452260) (lf 29139809902597) (lf 29139809902597)) (node (lf 32988905898004) (lf 679987) (lf 32988905898004) (lf 32988905898004)) (node (lf 5436448837) (lf 3211529) (lf 5436448837) (lf 5436448837))) (node (node (lf 30238247673863) (lf 16980386013) (lf 139648178307096) (lf 30238247673863)) (node (lf 22542605918217) (lf 15638257833) (lf 22542605918217) (lf 22542605918217)) (node (lf 135252682399894) (lf 8523833435) (lf 135252682399894) (lf 135252682399894)) (node (lf 7449731143) (lf 3309867) (lf 7449731143) (lf 7449731143))) (node (node (lf 17593863946248) (lf 15101321431) (lf 123157382692916) (lf 17593863946248)) (node (lf 4094042157) (lf 139104127590605) (lf 4094042157) (lf 4094042157)) (node (lf 1432179320012849198) (lf 2089087) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12396716465226540220432) (lf 3227973) (lf 12396716465226540220432) (lf 12396716465226540220432)))) (node (node (node (lf 13745036271621) (lf 47834326425623) (lf 3318163) (lf 13745036271621)) (node (lf 2214797329) (lf 1153045214564942032) (lf 139654889193596) (lf 2214797329)) (node (lf 16174686353) (lf 62129856716849) (lf 16174686353) (lf 16174686353)) (node (lf 1468229558850871302) (lf 17249050849) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 1677893651) (lf 4501428942933745877018) (lf 3219847) (lf 1677893651)) (node (lf 10773348923201055662084) (lf 1892455) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12617949332) (lf 2056403) (lf 12617949332) (lf 12617949332)) (node (lf 7315497029) (lf 3277079) (lf 7315497029) (lf 7315497029))) (node (node (lf 47832446984199) (lf 53332690034775) (lf 1753174) (lf 47832446984199)) (node (lf 22542538801160) (lf 16175145129) (lf 22542538801160) (lf 22542538801160)) (node (lf 4228341811) (lf 16980599003) (lf 4228341811) (lf 4228341811)) (node (lf 4058707078566841466894) (lf 3260721) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 87971199090824) (lf 14967070935) (lf 139650057355316) (lf 87971199090824)) (node (lf 7315234853) (lf 69826572574823) (lf 7315234853) (lf 7315234853)) (node (lf 2089151) (lf 69827176546398) (lf 2089151) (lf 2089151)) (node (lf 16175079633) (lf 3342663) (lf 16175079633) (lf 16175079633))))))
set_option maxRecDepth 65536 in
private def p1885765 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12860cc82630445 0xe0a251c3510705 0xe6415244a5865e 0xd14141822a894f) (w 0x5d406081468507 0xf141e980bf01e6 0xe8c1d483a50756 0xcc40a440bf8002)) (q (w 0x9ec13981b28953 0x12b619b82248957 0x12be1b6833f0425 0x8ca258c35d06d9) (w 0xf32116c22d067a 0xa9c1604233886a 0xd741ca8370867b 0x12ce21f8402879b))) (q (q (w 0xf3225ac35d06e1 0x6040a944b782de 0x9dc11744b9868e 0x12f6197837e8977) (w 0x64410844bf8446 0x13061ae836e8323 0xa9225ac3930969 0x48409a44c383fe)) (q (w 0xf5c20f8408898b 0x12fa263c0f30362 0x62a0ecc1d903ba 0xf620c5c0a702fe) (w 0x84a0eec0f30766 0xcd415a43d9841a 0xf061d983c0897f 0xdd223bc0af08ed)))) (q (q (q (w 0xd5c1c144c985c2 0xf5e1eb80f28997 0x1336054827d0545 0x117a267c2ff0709) (w 0xd340aa44d180ce 0x474076415588ba 0x48409940ed85be 0x1356106822e89a7)) (q (w 0x4c226bc35106cd 0x64c15d44d98172 0x1376198836689b7 0x10c226fc2650445) (w 0x51a270c1b10966 0xd741c344e38242 0x139e21d83a889cb 0x372274c00107a6))) (q (q (w 0xb8419444eb8172 0x4273840489db 0xcb415944e78362 0x13c605c82b489df) (w 0xdfa1d8c3b30761 0xd3c1c143b3863a 0x16c11444f382e2 0x13de090814a89eb)) (q (w 0x1da27ac26509e9 0xea400044f980a2 0x8c03b43a98756 0x13ee0df83628757) (w 0x3ca274c4e901e5 0xcb415843d387a6 0x101620281b089fb 0xe8e1d283a30001))))) (q (q (q (q (w 0x89a1d2c0a10531 0x15c03b44ff80b6 0x140e01e80728a03 0xd741c4450580a2) (w 0x142602480788a0f 0x142e01e82410425 0x4ca286c24b06c5 0x1446023850f82d6)) (q (w 0x11c03945138242 0x11bc13284728a2b 0x6c4259841888df 0xa403f441984da) (w 0xaec0e482b880ff 0x12ce0c6821888e7 0xaca28bc20d0429 0x146e09a8519866a))) (q (q (w 0x147611383330581 0xb0a28fc2ff06fd 0x10fc1fa4521854e 0xc0c18284c687eb) (w 0x149619982c48a47 0xa92293c04d0279 0x96612c81fd83fa 0xa8a294c35106fd)) (q (w 0x1a40aa427784ee 0x14ae171836480d3 0x89a296c04d0275 0x5f40a845258a4a) (w 0x63415a452f868e 0x14ce02682148a63 0x2167c349059d 0xd0c16443b18762)))) (q (q (q (w 0x14d61a883628593 0x53a166c3490599 0xbfc192453782e2 0x14ee0b181408a73) (w 0x79a29ec2a70589 0x45c22141e78062 0x50c03441178922 0x50e12b821280d3)) (q (w 0xe2a221c17b029d 0xcc41a7814902e2 0xe3419d838e8923 0x76613581d88677) (w 0x21c6c3af0001 0xeb4000438f874e 0xe9e1e780f28003 0x3ca1d6c3d101e5))) (q (q (w 0xf9c09540f387aa 0xf3e1f4812a875f 0x6c2095c3e50255 0x100c0d843d18802) (w 0xf9620381b087ab 0x6c21f3c4090361 0x105410541b18816 0xfa621182a88417)) (q (w 0x105a154c4210551 0x10f42174401887a 0xe9e21e83a68807 0x82a1e8c43d07a1) (w 0x10fc1dc420b887a 0x101e21f84268773 0xeb21c7c43f071d 0x10fc09543ad887e)))))) (q (q (q (q (q (w 0xf5621f83d48257 0xfda1e5c43b0795 0x10ec1fe43f78876 0xebe21d83ae87fb) (w 0x21efc43507bd 0x10d40794001886a 0xf9621a83e481e7 0x1072204c41f0825)) (q (w 0x107c1c6440b883e 0xf9e20f83e6871b 0xf8a1f7c3f107dd 0xcd409a43e387e2) (w 0x104e05c851a87e3 0x4c220ac0b9056d 0x13a220bc0b9097e 0x4cc05b81250246))) (q (q (w 0x14640984123826e 0x8640e482f8883b 0xdb220fc257095e 0x63410b442185f2) (w 0x14ac19884d88847 0x10be0288230884f 0xf4405d83f3031d 0xd8a21ac2b30562)) (q (w 0xe2a21dc2b3065a 0x31c161443d86ba 0x132a21fc2a705fe 0x7bc0d844af84c2) (w 0xd5c11f44bf83d6 0x14661d884be8997 0x148228dc04500f1 0x14c273453f818e)))) (q (q (q (w 0x18c00083be8a83 0xf9c21582f0877f 0x150e02b83b085e3 0x5222a2c01d0761) (w 0x152602985478252 0xd34035817b02a5 0x15360ed81b08a97 0x10f22a7c2610531)) (q (w 0x5fc2434551868a 0xcdc0a4455382f6 0x155e01e813e8aab 0xa1c2a8c17f0aa1) (w 0x9142a74559872a 0xacc05d818e8a9f 0x68c115455b8562 0x25601f80948abb))) (q (q (w 0x157e029803f00e5 0x158615380c70589 0xcea217c42f00e5 0x684141456382fe) (w 0x64612d81908507 0x159615382ff0581 0x51a2b3c16f0271 0x3140a545698662)) (q (w 0x15b61ca81888ad7 0xd142b7c3950879 0x158424c82870932 0x6222b0c1970346) (w 0xd640bb418982fe 0x152c24043ef87de 0x60e0bd81828ae3 0x60c2a9856d090d))))) (q (q (q (q (w 0x121e2ab80788307 0x15840d1817f0931 0x14fc2abc20d0456 0xa0c0d183188ac3) (w 0x12541ca84e50456 0x10ba141c20d0ac2 0x126410981a3007a 0x9041e684950a7e)) (q (w 0x834141825d0532 0x125429f84988507 0xa0e14183450692 0x9741098505045d) (w 0x83414e829b0482 0x1dc02285428427 0x12fa117c0790abe 0xa741a9815d03ba))) (q (q (w 0xfb20aec36906c6 0xd4c21a431981e6 0xcf424b442f865a 0x125a21ac1970346) (w 0xd2424f8485087e 0x1ca242c345069a 0x97402882990a16 0xc7c21a822b0462)) (q (w 0x124c05084850426 0xd4c20c4213841a 0xa72118c4d706ce 0x284125815d0642) (w 0x44c08a821302bb 0x840c742138ace 0x143221ac0e3056e 0xca40f581ef085e)))) (q (q (q (w 0x11a4231842f85c6 0x572109c5670426 0x122c2178113022a 0x5762b382130912) (w 0x84e08281070701 0xe1608281070709 0x7403b801501bd 0xbbc20383dc885f)) (q (w 0x121607d81bb0232 0x12261e8842505dd 0x1222245c02101bd 0x15a4109448981f6) (w 0x622282c1050206 0xc241bf4189872e 0xf6a285c32d054e 0xada286c119074e))) (q (q (w 0xf4420645438016 0x5cc0a3455f83ee 0xcd407a80d50a1a 0x157c0db82b1056e) (w 0xcd406a81468ac3 0x15822b4c2b1056e 0x152c22e8505090a 0x15761a4855c8ac3)) (q (w 0x15860e882610ac1 0xa0a07dc0fb05dd 0xd242ab428382de 0xc1c14181890932) (w 0x100c07d855b054e 0x103c20683f5080e 0x43c0b7818303ee 0x4141ef81188313))))))) (q (q (q (q (q (q (w 0xadc2b4841b01ea 0x6b40db81bb04da 0x97408781830312 0x15420c1c16f03a2) (w 0x2ac2228447073a 0x2ae2b0825d0306 0x2c0c783b107f1 0x2ac01184868307)) (q (w 0x2ae14e829902de 0x52a0c0c1810879 0x1e20c4c07701b2 0x57405542838016) (w 0xf040d840ab8142 0xf4a177c42f00c6 0x11a20afc15f075e 0x40c0a640ab8156))) (q (q (w 0x59c2634307820a 0x84c130829d03a2 0xd8c17484d701ee 0xa9c19c43af86a2) (w 0x3dc1b443df8612 0xba40fb440785d6 0xf841aa840906c6 0x74420381190a1a)) (q (w 0x4ac19c43e1853a 0xe415681f7081e 0x4b403c807701be 0xe3c01580948257) (w 0x740fb840f0772 0x10440fb402b8042 0x14c05d80570752 0xac03b80df0256)))) (q (q (q (w 0xd4c11d823d06c6 0xae14e81d10832 0xba40db84fd06c5 0x3c4081802a812b) (w 0xa7404a840707c2 0xab419c402b8142 0x12641a484d481e3 0x40c1a284d48207)) (q (w 0xce411d84188207 0xd9c0ad8103054e 0x40e028825d06aa 0x15c21783cf01e1) (w 0x8ec1b180450752 0xf4c205826d06a6 0x4b408183d701e6 0x44403c80770072))) (q (q (w 0xebc04a802b0046 0x574050829d03a2 0xae1d280ab080e 0x622055c0170589) (w 0xf74093838f00ae 0xaca078c1190a1a 0x76c16040f3854e 0x84141410383aa)) (q (w 0x1dc01c83b08223 0x4ae06d80bb00f2 0x2aa0eac16f0275 0x121415940ab802a) (w 0x62418380db066a 0x6dc0c7423b80ee 0xa0e0dd80fa847b 0xb32143c287093d))))) (q (q (q (q (w 0xa9c15842ad8346 0xd5605d8542859b 0x10b41d1812b0915 0x1440aa43af884a) (w 0x12e424f415580ee 0x6b40fb43b98ace 0x36c0aa41ad835e 0x6f40e082b6835f)) (q (w 0x101401f83a88383 0x3bc0bb8380879f 0x10dc10981190612 0xf9c19683ed07c6) (w 0x3cc15983e50362 0xa440d781c10912 0xd20d7c267046e 0xefc00980358122))) (q (q (w 0xbba009c0390176 0x1e401c80130382 0x99c0d7802300ee 0x4e148828f046e) (w 0x24611c803b0415 0x1ae1a6806b02ad 0xdfc0af81d307bd 0xe420180910706)) (q (w 0x1dc03c83db06b2 0x3d406d81190a1a 0x8f2048c385025a 0x74c184843107ea) (w 0xadc196811106fe 0x121404880f30566 0x552048c29b070a 0x4c05080910046)))) (q (q (q (w 0xe3a009c15d0056 0x1dc1ee805700a6 0x3d406d80bb0232 0x4442a081888123) (w 0x122415982b7066a 0xd208cc42f0382 0x14c1c783bb005e 0x24403b807900ae)) (q (w 0x99c08c80db0176 0xd6148828f046e 0xdfc21981d30611 0x14c19681110752) (w 0x3cc15982b7085e 0x141424280910476 0xa0c285855a8123 0x4ac1d783f90872))) (q (q (w 0x12ba088c1b901aa 0x44406f8119028a 0x7b403b805700a6 0x28414d80910046) (w 0x5740098505006a 0xd641c140138056 0xe541ce849c806b 0x126c1cb849e8123)) (q (w 0xee422e40918122 0xc3c19d411189f2 0x126c24f8497050e 0xcec17e853e8233) (w 0x127c143817f0232 0x44403c803d03aa 0xf6206dc09101b6 0x4461208073007a)))))) (q (q (q (q (q (w 0x1441a6855302a5 0xad2088c11108ba 0x1cc19a81290306 0x4660e0842f0312) (w 0x10a407d8183056d 0x14c0e0842f0752 0x1e402280790232 0x5e407780f08257)) (q (w 0xacc19a8147020a 0x41d783ed01f6 0x4ac010802301b2 0x10bc0e0811900a6) (w 0x4c05080db0222 0x6aa000c15d0056 0xb841b640138406 0xa6c0e9837e81b7))) (q (q (w 0x3dc1b240ef84ce 0x13f41b240f185d6 0xbac27780f081f7 0xac125800081e3) (w 0xae010822e8003 0x124a088c01d0a01 0x466000824b0ace 0x14c088802b0761)) (q (w 0xcd41be81468057 0x31c0ce82c5058e 0xd141a48495091e 0x14401583ff09aa) (w 0xae0e8825d0222 0x104404b81ad0105 0xea407c80f70786 0x4a401080230a1a)))) (q (q (q (w 0xc1c0c48077024e 0x44414c829d0056 0x57408c80a10ae2 0x8407140018002) (w 0x35c0a5402b8176 0x25e0b784688107 0x3e612580d78272 0x9b2017c02f0065)) (q (w 0xce26b836706a6 0x100401981630271 0x74401181f7081a 0xce14e80950532) (w 0x18c0fb80c1005d 0xe3c1dd83bd081e 0x5401c8231011e 0xcc03b807901c2))) (q (q (w 0x25414c81d10056 0xd641c0402b853a 0x57401580d6805f 0x605080f90002) (w 0x118a015c4390611 0x842000c45f0002 0xa9c15a4033867e 0x23e0dd836280c7)) (q (w 0xa7206bc20d0ab9 0xd4c1b140f983e2 0x148406a83248233 0x152c22e40d58566) (w 0xbd412d84b08257 0xa9c17f80d4828b 0x40e081829a81ab 0x40c0e981cf0581))))) (q (q (q (q (w 0x54e07f80bc8207 0x53a016c02d006d 0x7e4151403780a2 0x8620aac27b029f) (w 0x19c25d415d84ae 0x5e60f9829c80cf 0x77a0c4c30106fd 0x834108419d83b2)) (q (w 0x6b62a5846e8357 0x14520d7c1930421 0x2a415041c18142 0xd0c187838683b3) (w 0x7b6053807a83bf 0xcea101c1930429 0x19a105c3130512 0x97414f4067841a))) (q (q (w 0x16c0a4421383d2 0x6461068190845f 0x8620ecc39f03b1 0xdb211bc04d0326) (w 0x70c0e38211067e 0x8e605482a48387 0x6aa0e1c1c50385 0xe441b641c58326)) (q (w 0xc2a11dc35d05e6 0xe4c258426d8216 0x1340ea427b84ae 0x756014807c809b) (w 0x542141c4ad0295 0x42c06741518696 0x79a085c2c1058a 0x73c0cf41e783f6)))) (q (q (q (w 0xa1e298821683f7 0x1e2147c4bd0449 0x83410142918046 0x61608781848407) (w 0xcea160c3c1097d 0x85a162c2fd04ba 0x16c14142178326 0xb1e0b184c88507)) (q (w 0xa92177c03d0965 0xcbc26f41e183c2 0x1312077c0ef039e 0x3d407842f5807a) (w 0x2560dc809481e3 0x13c207ac0b90989 0x2ac2744301854e 0x4c408281590072))) (q (q (w 0x138c0a580dd026a 0x4c2082c0c70242 0x48408280dd01ee 0xc09a40dd818e) (w 0x31c06f812101ba 0x63a06ec0b9054e 0xce207bc40507ee 0xe4c272410587d2)) (q (w 0xc2e204842a860f 0x602100c2010549 0x56c0a34181868e 0x16c03a415b82b2) (w 0xd741a383408627 0xe1e02a8224870b 0xebe02e81290295 0xa821dcc24b06d1)))))))) (q (q (q (q (q (q (q (w 0xcbc0c441e183c2 0xd5c134837e8777 0xe06254838086af 0x131a1dec3ff033d) (w 0x6021dfc26904d6 0x6e414c43c18726 0xe8c1da41b98536 0xcd416143b5804a)) (q (w 0x2e409a43358296 0x98c12f8404826b 0x8be090822e8787 0xf4e20283fd033d) (w 0x51e09080c7028d 0xaf21edc03d0a1d 0x31c27b43dd8326 0xa0a1f0c05b07bf))) (q (q (w 0xdf40a643e3818e 0xfd60cb82ca87d3 0x13fa1dec3b10779 0x8921fcc14b066e) (w 0x155427f43ff80ba 0x2405e440180b6 0x3f408082b2817b 0x66c02f85248807)) (q (w 0x10260ee8438880f 0xac2205c35106c9 0x14f20a9c2b502a6 0x88a064c0c90336) (w 0x7d2206c1cf0776 0x1641d840238046 0x3c1fc41f580aa 0xf221fcc05b0022)))) (q (q (q (w 0xb0a068c0d1075a 0xeb617f851f065a 0x101a07cc24701f1 0x43416143c9819a) (w 0x6407042c38212 0xf02070c19f0022 0x66c113419f84fa 0x14a21e0c1f50762)) (q (w 0x101e135822303ae 0x37a0fdc1fb0445 0xd3c1bf40198032 0x7fc0d4441186e6) (w 0x66406184c68353 0x106e29b84ce8833 0x10961b884f3030d 0x2fa214c17b030d))) (q (q (w 0x2fe05c81210166 0x10ae1ac81590705 0x1204246819f0929 0xaa61548338885b) (w 0x10be1a3817d0a0d 0x62218c1610671 0x3406f40198022 0x5600c8227002a)) (q (w 0x661a3817d0add 0x10ce0598169026d 0x524063837b0209 0x5f41c541058296) (w 0xbfc154437b868e 0x60423a42a986f2 0xde623f839508fe 0x110a1c5c05d0a8d))))) (q (q (q (q (w 0x14bc22e443980ca 0xde61bc847c888b 0x12e2055c0ab0215 0x67c236410b80a2) (w 0x4241f7419f88e2 0x111e02d807287df 0x10841b681c70471 0xc541a183068473)) (q (w 0xc5617e82ca860f 0xa5a0bcc0a502f1 0x2740c341fb83f6 0x664273418782e2) (w 0x65c18a446d8336 0x2fe05b80be862b 0x11be1ba82e10829 0x106e11280510835))) (q (q (w 0xd741c481e30879 0xeae05283aa8713 0x48a148c0a50521 0xb1c209443d8866) (w 0x29c21442c7826e 0x3ae01480ea8853 0x9740c044718892 0x11f605f81308303)) (q (w 0x1082240c01d00ed 0x3aa0e3c36d038e 0x744206448585ae 0x121e0b88146881b) (w 0x8e61af82510471 0xb26235830f0591 0x1ca163c0b9058d 0x164039405580aa)))) (q (q (q (w 0x12260e184aa861f 0xe22245c2d109b5 0x81c25f417d82fa 0x10420fdc29703f6) (w 0xaf21c4c2e1063a 0x55a208c2f7032a 0x132a0abc17b0696 0xf5a1a5c269040e)) (q (w 0x5420b2c16502d2 0x10020a8c45d02f6 0x16c1c082fd07ea 0x3f40ac80d082d3) (w 0xc4c269810907f2 0x484262822f0296 0xc5414740d180b6 0x34218ac4f5045f))) (q (q (w 0x16c09084c50106 0x54415f831308b6 0x99402d83148107 0x20e041844881a3) (w 0x6ca0a8c0b90839 0x11c0414195832a 0xc5602c84808107 0xa3c0eb82070abd)) (q (w 0x99411483ab044a 0x20e041845a83af 0xffa1c0c2070449 0x20c22443ab8412) (w 0x5d406084e28107 0x20c03281568183 0x58c12e842480cb 0x134c057839f03b2)))))) (q (q (q (q (q (w 0x95c032845d08d6 0x652032c083007a 0x95c1cf841f03c2 0x2a40a1820f02ba) (w 0xa92032c08300ca 0x11dc1cf81d90912 0x196032808304ae 0xeac082810903b9)) (q (w 0x82402e83af0716 0x3f409080f5017e 0x15aa02ec4c509a6 0x48402e805f80be) (w 0x8741c682a880bb 0x10ac0a4838b018a 0x1740b9815b005e 0x48426280f5016e))) (q (q (w 0x1760328460805f 0x130a032c163082d 0x2a6054839b04ae 0x108a02ec08300ba) (w 0xb1c20b80c5807a 0x105c177813681fb 0x77401541058172 0x10c025838c8057)) (q (w 0x48426c414982ca 0x56e107838482af 0x60a0aec34702f9 0x8420bec137024a) (w 0x7020cac253041e 0x11620e0c44900b6 0x118c195830108e2 0x8ec258833b031a)))) (q (q (q (w 0x11941298281032a 0x1b40bf820b0366 0x6ca0e0c1450382 0x5fc105845d02b6) (w 0xb220adc1c1028a 0x7661bb81c185a6 0xa407641dd82b6 0x2640f2828a81db)) (q (w 0x16421e40998136 0x1660238073008e 0x105204dc0a1088d 0xccc14340c5818a) (w 0x5bc22d41e5840a 0xf3412981b28423 0x5fc0a2820b0422 0xbdc0d9414588ce))) (q (q (w 0x10840e482188417 0x5220e4c35d0962 0x48406084c500be 0x52604e85028183) (w 0x10b210ec0af094d 0x134c09b819f0172 0xddc1b08449008e 0x116c12b84b502c6)) (q (w 0xd740e3821d096e 0x83c0d7419f84ae 0x87612b827b0416 0xa9411c81c30365) (w 0x7820e1c257015e 0xf8422e4239815e 0x112422c845b08ca 0x95c25b823902ba))))) (q (q (q (q (w 0x72211dc279060e 0x108402d82590292 0x1124222835d04ae 0xd740e384cc8293) (w 0x8e40e141c984ae 0x5c416241c384ae 0x9ee124829c8473 0xec2143c04503e9)) (q (w 0xc3c0d8855f003e 0x153c023807900aa 0x7e132829b0372 0xa640c1824108dd) (w 0x77423540558372 0x1540c180648517 0x79411280150072 0xa6412082c7007a))) (q (q (w 0x11aa00ac0b90372 0xe618d828b028a 0x2e409080c109b1 0x79401b822480ab) (w 0xde05c82c7007a 0x110408f80310059 0xa5c0d980a303d2 0xdc120825304b6)) (q (w 0x5404e845d02f6 0x116a00ac05504ca 0x284224402d809a 0xde14382908063) (w 0x153c081855f0362 0x20c0eb847b054e 0xa6c0dc831b0896 0x136016856704ca)))) (q (q (q (w 0xb42b380a10895 0xe422c8015009a 0xf7200ac46108c6 0x5cc23e403985e6) (w 0x136090805f0756 0x4c402f8035017d 0xd609083ab009a 0x118a00ac0390029)) (q (w 0x116c170816302a2 0x3f4231403988b2 0xcfc22c845b02c6 0xf3a01cc03906da) (w 0x16c0888073008a 0xe60b78038808b 0x118c22d815708b9 0x6cc235816302ba))) (q (q (w 0xeca02ac265009b 0x116c26c81510662 0xa5c026846308ce 0x11640b7816300aa) (w 0xe4120825304b6 0x3141634039802a 0x13409c847e809b 0xdc424a82e1067e)) (q (w 0x130202ac3cd06ea 0xfdc11e406585f2 0x10541aa81b70786 0x19423540c58826) (w 0x15622c805504b6 0x22414c80c50539 0x116a032c1510826 0xdd41708463009a))))))) (q (q (q (q (q (q (w 0x116409c8371067e 0xbe41b7404d8072 0x61c1328383069e 0x90412d82650532) (w 0x5401c8055009a 0xac405d823c8073 0x38426f83330566 0xc7c20283f707fa)) (q (w 0x99414d81b90a9e 0x54233404d81aa 0x17c02583b080ab 0x2ee1d5812109a6) (w 0xbf421784bf08ba 0xb8414d8163064a 0x31614c82450962 0x62a05dc0bb097d))) (q (q (w 0x16422640e1821e 0x574140820a80b3 0x58c070805906f6 0x2ec08984b106ba) (w 0x91414d8163018a 0x11ac0b7845b0532 0xc8c17e856280b3 0x12c0218518818b)) (q (w 0x38609084d300be 0x97c0b180c508ba 0x116c12e835d06f6 0x11ac25882e102de) (w 0xe422c805500b2 0xa740b180e080b3 0x1172062c29904be 0x31410840198032)))) (q (q (q (w 0x11ac14c825d0032 0x116402a80590482 0x51c16183d68033 0x8fc0fd832d06b6) (w 0x22c14b80bb040e 0xe3405984d3010a 0xeac1c783fb0762 0x48402f8131016e)) (q (w 0xc34243833a80b3 0xc8c19482fd020e 0x9741318293086e 0x134c0218059071a) (w 0x48409880b700be 0x10e25882e102c6 0x12b409180170445 0x4cc2198107066e))) (q (q (w 0xa5404583230652 0x844021844480b3 0xdac1ee404388d6 0x15400c80430072) (w 0x614192401988b2 0x10e0bf833b05fa 0xb8402182890365 0xdc412984c105ee)) (q (w 0xe400a846706ba 0x5da00cc46b0032 0x10e267851f02c2 0x133c1d683ef0a3d) (w 0x153c23280558362 0x6e407784670916 0x58c13280350536 0x17e0b7845908b6))))) (q (q (q (q (w 0x4cc17883310311 0x22c02c82450866 0x117202cc2650492 0xd401880858872) (w 0x36a059c16304ca 0x2cc22d40b7869e 0x6402f816f08b2 0xdc202fc0150072)) (q (w 0x64c14c82410066 0x3bc00f403384ca 0x17c019401f8536 0x302019c0390032) (w 0x99401a802f025e 0xbc214845c805f 0x14b422d402f88b2 0x31c1d6402f805e))) (q (q (w 0x119c0178030806b 0xcc02f8019002a 0x6609c845a802b 0x1182017c0c70669) (w 0x2dc29c4015802a 0xfa414140338a3e 0xbe17f802e8073 0x159420d821f051d)) (q (w 0x8cc1f6405f85fe 0x42402d8043019e 0x1484267828f0336 0x9ea059c2ff0aca) (w 0x12c11e40b783de 0x75c01b855e8097 0x6e414d80ef0362 0xde13280a10a9e)))) (q (q (q (w 0xa3405dc39d0029 0x105c02581368183 0xe24209404b8172 0xb402581630126) (w 0x904235840507ee 0x119c0f58463072a 0x6e422c828d002a 0x30414d8299048a)) (q (w 0x24e06084668097 0x22e046808b026d 0x2e426c817d082d 0x18411f82c0818b) (w 0xcc419b8125095a 0x224043813501ea 0x13ac071800f018a 0xa5c03281ef0642))) (q (q (w 0xb4030c0b90116 0x1164036804b0126 0xe54235402d88c6 0xb4032c2650097) (w 0x1152016c28d002a 0x12fa01bc091006e 0x1e4003824503ea 0xc0414c829b00e6)) (q (w 0x115c24c80a1008e 0x3140ac84188113 0x3241d684cf05ce 0x6e42a780d50aca) (w 0x7d2030c06108a6 0x1e425f808b8042 0x11c14d854f00e6 0xdc04480610142)))))) (q (q (q (q (q (w 0x1861b0812d0106 0xd640898115098d 0xe24026837f064a 0xa6c2a7824101de) (w 0xa5a026c1b90532 0x112a044c1ef0492 0x17c23d40c58ace 0x5bc022808308ea)) (q (w 0xa6c2a7804d01de 0x18423580c50142 0xd8401b8089072a 0x1dc00e83ce808b) (w 0x146a026c1f500e6 0x84284405f8042 0x12fc2b38479009a 0x125414d854f01de))) (q (q (w 0x11422883950142 0x861b080370112 0x1cc03b803f0a89 0x2dc0d8805f03ea) (w 0x2441ca84570142 0x994131825f06c2 0x1164060802d0042 0x10a010c28d002a)) (q (w 0xb61d684cf0212 0xde1bf810d0611 0xf941f680350059 0xa64122829b03d6) (w 0x89400b83d28087 0x8140d740178446 0xe542358043002e 0x904122846703d6)))) (q (q (q (w 0x10e03282990536 0xfc00e83c10779 0x7d4113807300ee 0x304021401d80be) (w 0x1164010828d002a 0x99405b80908087 0x541b080430372 0x23402c4043851a)) (q (w 0x5c40408098808b 0x5c11a84af0696 0xa3410d829703d6 0x4ca026c22500a2) (w 0x43401e845b02ca 0xdfc10a853307ce 0x81410383bb094a 0x64c0448337065e))) (q (q (w 0x12841ab805480b3 0x13202ac2ff006a 0xaec168847b008a 0x22404e82ab046e) (w 0x90402640458326 0x12c02c8055008a 0x24c04e83610112 0x541ca802108b2)) (q (w 0x540328043051a 0xc40214015851a 0xe740ad4015802a 0x3b400a402188d6) (w 0x110408d818a8063 0x392021c46b0146 0xa4022c4410236 0x12e23381f30053))))) (q (q (q (q (w 0x28c014404d8536 0xa600a8031009a 0xc608d802701c9 0x116a021c3950085) (w 0xe440ee404d8a4e 0x12c408784ec80ab 0x15423383950316 0x8202cc29d0482)) (q (w 0x861ae839103be 0x974010804b00b1 0x10c00a802904ca 0x13400a802904ca) (w 0x86014826508d6 0xd8404881dd08cd 0x9141e7402986ee 0xa640dc8229039e))) (q (q (w 0x7c413d40438536 0xedc01280430786 0xc01f83a9071e 0x34c039807707f2) (w 0x5422480a100b6 0x8422440258042 0x82402483b48087 0x66c112807300ee)) (q (w 0x7cc22e810b0452 0x54069829b0052 0xa622d8043004a 0x10c014801f08d5) (w 0xfac1ab83d4803f 0x7ac235802d05fe 0x9414d81b9003e 0x20c232845b0052)))) (q (q (q (w 0x604241401f8042 0xfc40554029872a 0x1e411081f5000a 0x6c41e5804700e6) (w 0x2dc12f82630786 0x5406980550052 0xde42358043004a 0x99412e802506c2)) (q (w 0x840418465003e 0xb7426d40158ace 0x1400382b6803f 0x10c05080148043) (w 0x9605684c2802b 0x2ec014c2570736 0x12e11d821c8087 0x30c1ac81150631))) (q (q (w 0xeb428f8033005a 0x15600a8460805b 0x3fc207802301c5 0x6ec20682f107aa) (w 0xbfc1ab8539064e 0x1661cf81c28047 0x802030c1c30891 0xe7c03040658162)) (q (w 0x67a030c04300aa 0x84c1934081802a 0xb2019c2ff0066 0xcc06c80750442) (w 0xbfc2b2843f0a42 0x95c22c808108d6 0x184233841f007a 0x45a019c04300aa))))))))) (q (q (q (q (q (q (q (w 0x67c24a802300ca 0x541b084670066 0x154030825708b2 0x8e02a839f0086) (w 0xa7c12e80350059 0x11ac17f832303d2 0xcfc1b682e10096 0xe7c2338257035e)) (q (w 0x10c22c80550046 0xa402a402388ca 0x112402a80590053 0x974059846a805b) (w 0x34c05682a108ce 0xe7c036814904ae 0xb4011805508c6 0x8241c340298052))) (q (q (w 0x8c00f8028805b 0x722014c4650047 0x54054805d0726 0x159c02a80290106) (w 0x71a00ac0290916 0x9441af81ff035e 0xa6128829f041e 0x5422f403384de)) (q (w 0xe7c1398028806b 0x83402781428053 0x542b3845f0087 0x15613a814e8097) (w 0x96412b81e10365 0x12c0578029073e 0x6cc05680548053 0xce0c8839f0066)))) (q (q (q (w 0xe03b800300e5 0x117a025c03d0135 0x4740734055855a 0x176106834080b3) (w 0xda2030c1a3059d 0x63415782190482 0x1de269845c80cb 0xaf2040c2850365)) (q (w 0x9fc040408385e6 0x8b40d384da8103 0x5ac23484110102 0x1ec03e803d0266) (w 0x136a03dc449014e 0x48403d407d85b2 0x3740ea845880f7 0x1124053807b08c6))) (q (q (w 0x1ee224845f09a2 0x48422483db03d9 0x22615f802308d2 0xf6c063807f08b1) (w 0xafc01184690296 0x1ec04480510242 0x6ca011c449014e 0xa8c127825503f2)) (q (w 0x9540fe407b8542 0x1ec13c82710366 0x8c042407b8732 0x5bc00c40238892) (w 0x8c026407f88b6 0x11cc17d40238892 0x78c06b40858572 0xb941e7406180c2))))) (q (q (q (q (w 0xa6c191846304c2 0x29400f80730006 0x1104066845903e6 0x11740f38335005e) (w 0x8ac116834d00a2 0xc5c01182ff0102 0x7340d0806108ca 0x11ac10681910636)) (q (w 0x7e00a845f0ab2 0x58c04b84d308b5 0xbe41a6837308ba 0xf640e2805d007a) (w 0x7c0d9825306be 0x117c1b0831b0322 0x5ac22d401f802a 0x7c23481630282))) (q (q (w 0x109c026402f807a 0x11642458463005e 0x11240118465090a 0xee2017c01f08d2) (w 0x14ec00f846905c6 0x12ca02ec03d08b6 0x18621d82b70482 0x184097806501f5)) (q (w 0x7c23482e300ba 0x90c08c405d807a 0x81425083c10362 0xbec0da81cb042e) (w 0x117c23282bd05c2 0x104101848b0326 0x10601e84690092 0x64c15e82e10771)))) (q (q (q (w 0x116c09f816308d2 0xbc02e84630082 0xbe00f831b007a 0x7ac25f801d08bd) (w 0xa741978353038a 0x92c05083630396 0x64c15e82e105f6 0xc6c04282dd08b2)) (q (w 0x76231801f08d2 0x74011848b08c9 0x104c026401d88c6 0x8c232848508b2) (w 0x58c1dc40418892 0x14bc2354049827e 0x92c22e853500bb 0x116c00080490096))) (q (q (w 0x10415584590826 0x11a4017801d05c6 0x6c0228049803e 0x14c221845c80c3) (w 0x294039405180a2 0xb8c020805100c2 0x7c234802f003a 0xb8c020805100ea)) (q (w 0x7c234802f003a 0x14f416b846480a3 0x46c007801101d2 0x29400d8441076a) (w 0x3e069807300ea 0xa6c19182430a99 0x1840f980f902f2 0x3c00680710762)))))) (q (q (q (q (q (w 0xb8c020804900a2 0xbc00e801f08d2 0x2940188440801b 0x104006800f80f2) (w 0x11a4017801d05c6 0x3a006c049003e 0x104024800d0042 0x11a4017801d05c6)) (q (w 0x2b413b400d803e 0x340198460801f 0x118a008c01508be 0xd9c120852b038a) (w 0x7e234834f003b 0xd1423583510039 0x76008846902c6 0x83400e801f0681))) (q (q (w 0x124200ec01102c6 0x31c12e84650686 0xd440a5822508d6 0x118a00fc331065e) (w 0xd94170852b07ba 0x4423481630043 0x27c0228458805f 0xc4c223801f0036)) (q (w 0xe64297845d00b6 0xf4017835108d6 0x11842938449027a 0x117c0088469001a) (w 0x82008c139003a 0x54234846b06a2 0x11a4008845b02d6 0x2b403d401d802a)))) (q (q (q (w 0x7600e800d08c2 0x8c232834900cd 0x117c00684610892 0x116c289801f803a) (w 0x10c23440218022 0x1b400684610042 0x7422f8011003e 0x3600e845f0256)) (q (w 0x119a008c32f044d 0x137426c401d801a 0x860528078803f 0xe0a017c03d0a2d) (w 0x4342044031806e 0xd5c25180310856 0x63a018c35104d2 0x1f42334007800e))) (q (q (w 0xc541d44033801a 0x704233403780be 0x9b419e4041801a 0xb2400e40438a7a) (w 0x126041801c808b 0xaa028c0590039 0x148c086831d03a6 0xae2518529052e)) (q (w 0x1660e981d10a51 0x49c01d84310a91 0x54c1e283a70746 0x18c166800901fe) (w 0x22c03c4009854e 0x100c205403b80e6 0x21c26b405f85d6 0x994121834b0532))))) (q (q (q (q (w 0x961d0802480c3 0xa5a001c00308d9 0xa8a032c247011e 0x16c01c4067815a) (w 0x1c60de84fa8073 0x5a005c00b01ed 0x37a00bc265080e 0x15c05f84c500de)) (q (w 0x138c1ef817300a6 0x90400f4053818e 0x5ac12584dc803f 0xe8400740578a22) (w 0x954012400f83fe 0x2b41d0815480df 0x93c01240738366 0x152012c46700e6))) (q (q (w 0xb7c028405585a6 0x119c037802480a3 0x7dc18582ec804b 0x14d414e82910376) (w 0x58c0b6813b007a 0x6b400083670556 0xe94132826700a2 0xddc22d84670142)) (q (w 0xf6234824b06a2 0x994037c54b089d 0x14d4032802a80e7 0x135c0b6816700c2) (w 0x1cc037824b06a2 0x118401e84690872 0xae03f805d004a 0x5ec00a806b08bd)))) (q (q (q (w 0x18c0df8006807b 0x7c082400781e6 0x6000845a803f 0x17618881a50595) (w 0x852030c25f0701 0x4ec22d4065867e 0x13e096804e80d7 0x8a2007c00f0039)) (q (w 0xe419a406f845e 0xdf40374039818e 0xe2039c05b02d2 0x84220403980b6) (w 0xfc01d40218892 0x9ac0ce4037806e 0x119201dc0590606 0x15400e40238046))) (q (q (w 0xba403882cc807f 0xf0c01b81b080b3 0xda414c81bb04c6 0x116414e836706a6) (w 0x201bc24b0142 0x3401240718602 0x1164028801c804b 0xfc232807100a3)) (q (w 0x118c0128461031a 0x112416a80ea807f 0x15401140718046 0x105a01fc01d007e) (w 0x74038845902d6 0x11a4026818d08c6 0x156224803f002a 0x10400b84070061))))))) (q (q (q (q (q (w 0x119408082e90666 0xc0420b8415056a 0x58c01b40178172 0xac22e804b00d6) (w 0x3400a8469002e 0x118402a8463031a 0x144069803f004a 0x9c01040178066)) (q (w 0x5c074801b005e 0x1c401a806d023a 0xb7c0148461003a 0x117200dc469003a) (w 0x540008053007a 0x12400e82d308ca 0x11640148461002e 0x117417a85168043))) (q (q (w 0x13405c803500d2 0x12423180210892 0x6ca010c459002e 0x8c01a805d032a) (w 0x145a012c017003a 0x5401a8001009e 0xa423080170092 0x56224806d08b2)) (q (w 0x9412d81ab0069 0x6c010801500da 0xd200ac469002e 0x11a400a846b0ab2) (w 0x6e16f8458802b 0x1162010c1990075 0xb6c22c4025823a 0xbe16a84588053)))) (q (q (q (w 0x1162013c02708b1 0x9c009403181ce 0xbc01840138036 0x74012806d0046) (w 0x540b5801e8047 0xcc231401f8046 0xaea00fc04d003e 0x15c00a40238052)) (q (w 0x112012c01f0892 0x11aa013c01d005e 0x540b584d704fa 0x5c02782190482) (w 0xdec03b4029803e 0x5ac12084d708d6 0x13c10c8065008e 0x7400a83a10052))) (q (q (w 0xa600f8449002e 0x96014802508c1 0x112400780a108c1 0x9400c4029803e) (w 0x640b182308033 0x740118463012a 0x1184125821b002e 0x660e88015001e)) (q (w 0x112400c80330001 0x3c230821b003e 0xa414c829d004a 0x3c23080150496) (w 0x7fc1d080668003 0x344037846104ba 0x422f801d00b6 0x1172007c01f0892))))) (q (q (q (q (w 0x3400780198056 0x9c00e802f004a 0x8e07b8152801f 0x14013c3130031) (w 0x1124012800d017a 0x16000845f003e 0x18c003800b004d 0xf1c1f98023000a)) (q (w 0x9400683e707a2 0xd4402c82a700be 0x5400784650042 0x7c224800108be) (w 0xb402d815e800b 0xce418282250946 0x14103835704d2 0xa9c012835100be))) (q (q (w 0x7c224800f08ca 0x16000845f002a 0x1e012800d0055 0x1840cb81a908c1) (w 0x1c22e805b09fe 0x422f8017040e 0x7400d801f0892 0x29402c80028043)) (q (w 0x4c22081a908c2 0xcdc09484ff032e 0x7400d80170662 0x5400784650042) (w 0x1124000845f00b6 0x2c0044003803e 0x1184052844701f2 0x66400981a90882)))) (q (q (q (w 0x6c0128017032e 0x32c1e48021003a 0x119402d80030296 0x5400f8449001e) (w 0x10a001c00108be 0x8a40ed805909c2 0x16c001851d0022 0x11940028021001a)) (q (w 0x5400f8449001e 0x3400c800108be 0x1c22e4003804a 0xf8c11c814c800b) (w 0x1e02d80c70a7e 0x7400381d908c9 0x1124000845f0006 0x1e00e8397003e))) (q (q (w 0x119400e82d302d1 0x117c003846b0072 0x7c22480030002 0x7416980728013) (w 0x7c224800108be 0x93429a400b88ca 0xfcc21a400d85d2 0xf4417580f1016a)) (q (w 0x14a4135800d077e 0x5d40b9800b06ae 0x1c23580390012 0x117c00a8003000a) (w 0x118c00f84490002 0x66 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885765 : (runProg 5 (evenMask 217) (s1885765,get4 s1885765 0) p1885765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h52 h58 h59 h64 h78 h79 h81 h92 h96 h100 h106 h108 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s1885765 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u100 Z2055 100),Z3661,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z618,(R u79 Z2424 79),Z4057,Z618⟩,⟨(R u21 Z1085 21),Z2814,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u79 Z1598 79),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z155,Z2188,Z3773,Z155⟩,⟨(R u14 Z790 14),(R Z2484 u108 108),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u57 Z1239 57),Z2875,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z1796 100),(R u96 Z3310 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z462,Z2329,(R u81 Z3899 81),Z462⟩,⟨Z941,(R (R (R Z2615 u52 52) u59 59) u179 179),Z941,Z941⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u37 Z1913 37),Z3430,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R Z533 u15 15),Z2385,(R u81 Z4000 81),(R Z533 u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2753,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u21 Z1462 21),Z3158,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u101 Z1986 101),Z3550,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z2080 57),Z3668,(R u1 Z43 1)⟩,⟨(R u14 Z683 14),(R u79 Z2428 79),Z4125,(R u14 Z683 14)⟩,⟨(R u21 Z1140 21),(R Z2829 u53 53),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u96 Z1656 96),Z3259,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3813,(R u100 Z187 100)⟩,⟨(R u79 Z810 79),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u57 Z1251 57),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u100 Z1865 100) u108 108),Z3321,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩,⟨⟨Z473,(R u14 Z2344 14),(R u81 Z3921 81),Z473⟩,⟨Z946,(R (R Z2642 u83 83) u113 113),Z946,Z946⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z3039 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1937 101),Z3500,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z548,Z2394,(R u81 Z4014 81),Z548⟩,⟨(R (R Z1038 u82 82) u83 83),Z2770,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u14 Z1517 14),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2011,Z3559,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3691,(R u1 Z92 1)⟩,⟨(R u14 Z689 14),Z2439,Z4144,(R u14 Z689 14)⟩,⟨Z1188,Z2838,Z1188,Z1188⟩,⟨(R u106 (R u100 Z1749 100) 106),Z3292,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z2220 u108 108),Z3820,(R u79 Z335 79)⟩,⟨(R u96 Z823 96),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2925 57),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3327,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z512,Z2358,Z3932,Z512⟩,⟨(R Z959 u17 17),(R u100 Z2676 100),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R u57 Z3106 57),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1960 37),Z3519,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z570,Z2411,Z4032,Z570⟩,⟨(R u21 Z1050 21),(R Z2778 u53 53),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1553,(R Z3207 u122 122),Z1553,Z1553⟩,⟨Z2026,Z3613,Z2026,Z2026⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3752,(R u1 Z104 1)⟩,⟨(R u79 Z771 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4153,(R u79 Z771 79)⟩,⟨(R Z1206 u32 32),(R (R Z2855 u87 87) u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1782,(R u96 Z3300 96),Z1782,Z1782⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z2281 37),Z3825,(R u1 Z408 1)⟩,⟨Z898,(R (R (R Z2589 u82 82) u113 113) u122 122),Z898,Z898⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1907 37),Z3373,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z521,Z2369,(R u81 Z3982 81),Z521⟩,⟨Z995,(R u100 Z2685 100),Z995,Z995⟩,⟨(R u21 Z1449 21),(R u57 Z3118 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1971 37),Z3525,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2416,Z4042,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1079 21),(R (R Z2802 u86 86) u117 117),(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R (R Z1577 u15 15) u32 32),Z3225,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u100 Z2042 100),Z3641,(R u100 Z2042 100),(R u100 Z2042 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u100 Z2056 100),Z3663,(R u1 Z37 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2425,Z4061,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1130 21),Z2823,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩⟩,⟨⟨Z158,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3774,Z158⟩,⟨(R u14 Z792 14),(R Z2486 u108 108),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z1799 100),Z3317,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u14 Z465 14),Z2332,Z3910,(R u14 Z465 14)⟩,⟨Z943,(R (R (R Z2616 u52 52) u59 59) u179 179),Z943,Z943⟩,⟨Z1341,(R u121 Z3036 121),Z1341,Z1341⟩,⟨(R u101 Z1932 101),Z3445,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R Z538 u15 15),Z2387,(R u81 Z4002 81),(R Z538 u15 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2764,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1500,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1500,Z1500⟩,⟨(R u101 Z1998 101),Z3551,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2086 u33 33) u42 42),Z3670,(R u1 Z44 1)⟩,⟨(R u14 Z684 14),Z2429,Z4131,(R u14 Z684 14)⟩,⟨(R u21 Z1142 21),(R Z2830 u53 53),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z3260,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩⟩,⟨⟨(R Z270 u5 5),(R Z2217 u108 108),Z3816,(R Z270 u5 5)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2541,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,⟨(R Z1256 u17 17),Z2886,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u100 Z1867 100),Z3322,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨(R u14 Z476 14),(R u14 Z2345 14),Z3923,(R u14 Z476 14)⟩,⟨Z954,(R (R Z2643 u83 83) u113 113),Z954,Z954⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z3040 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1939 101),Z3501,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u79 Z557 79),Z2399,(R u81 Z4016 81),(R u79 Z557 79)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2771,(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u14 Z1519 14),Z3204,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2019,Z3608,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3694,(R u1 Z99 1)⟩,⟨(R u14 Z690 14),Z2444,Z4146,(R u14 Z690 14)⟩,⟨Z1189,Z2840,Z1189,Z1189⟩,⟨(R u106 (R u100 Z1752 100) 106),Z3293,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩⟩,⟨⟨(R Z374 u136 136),(R Z2221 u108 108),Z3821,(R Z374 u136 136)⟩,⟨Z894,(R (R (R Z2563 u52 52) u58 58) u178 178),Z894,Z894⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2926 57),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3328,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z515,(R u106 Z2361 106),Z3933,Z515⟩,⟨Z989,(R u100 Z2679 100),Z989,Z989⟩,⟨(R (R Z1390 u89 89) u92 92),(R u57 Z3111 57),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u37 Z1961 37),Z3521,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z2412 79),Z4033,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2790,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1566,(R Z3209 u122 122),Z1566,Z1566⟩,⟨Z2031,Z3632,Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z141,Z2170,Z3754,Z141⟩,⟨(R u79 Z773 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4163,(R u79 Z773 79)⟩,⟨(R u96 Z1225 96),Z2859,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1785,Z3304,Z1785,Z1785⟩⟩,⟨⟨(R u1 Z415 1),(R u37 Z2287 37),Z3854,(R u1 Z415 1)⟩,⟨Z899,(R (R (R Z2591 u82 82) u113 113) u122 122),Z899,Z899⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u121 Z2935 121),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1908 37),Z3384,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z522,(R u106 Z2372 106),(R u81 Z3984 81),Z522⟩,⟨Z1001,Z2686,Z1001,Z1001⟩,⟨(R u21 Z1452 21),(R u57 Z3124 57),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1972 37),Z3545,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R u79 Z2417 79),Z4043,(R (R Z614 u92 92) u108 108)⟩,⟨(R u21 Z1080 21),(R (R Z2803 u86 86) u117 117),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z3227,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u100 Z2044 100),Z3644,(R u100 Z2044 100),(R u100 Z2044 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2064,Z3665,(R u1 Z38 1)⟩,⟨(R u14 Z672 14),(R u79 Z2426 79),Z4063,(R u14 Z672 14)⟩,⟨(R u21 Z1131 21),Z2824,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810,(R Z164 u36 36)⟩,⟨Z795,(R Z2487 u108 108),Z795,Z795⟩,⟨(R u57 Z1245 57),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1808,Z3318,Z1808,Z1808⟩⟩,⟨⟨(R u14 Z470 14),(R u14 Z2333 14),Z3914,(R u14 Z470 14)⟩,⟨Z944,(R (R (R Z2618 u52 52) u59 59) u179 179),Z944,Z944⟩,⟨Z1358,(R u121 Z3037 121),Z1358,Z1358⟩,⟨(R u101 Z1933 101),Z3488,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u79 Z544 79),Z2388,(R u81 Z4004 81),(R u79 Z544 79)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2765,(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R u14 Z1506 14),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u101 Z1999 101),Z3555,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 (R u106 Z2093 106) 121),Z3689,(R u1 Z90 1)⟩,⟨(R u14 Z687 14),Z2435,Z4133,(R u14 Z687 14)⟩,⟨(R u21 Z1144 21),(R Z2832 u53 53),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1712,Z3261,Z1712,Z1712⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R Z2218 u108 108),Z3817,(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,⟨(R u96 (R u79 Z813 79) 96),Z2548,(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,⟨Z1288,(R u57 Z2923 57),Z1288,Z1288⟩,⟨(R u37 Z1875 37),Z3323,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨(R u106 Z501 106),(R u14 Z2349 14),Z3924,(R u106 Z501 106)⟩,⟨Z956,(R (R Z2644 u83 83) u113 113),Z956,Z956⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z3041 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1958,Z3503,Z1958,Z1958⟩⟩,⟨⟨Z565,(R Z2408 u15 15),Z4018,Z565⟩,⟨(R (R Z1040 u83 83) u92 92),(R Z2776 u53 53),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨(R u14 Z1520 14),(R Z3205 u122 122),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2020,Z3610,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3697,(R u1 Z102 1)⟩,⟨(R (R u14 Z693 14) u142 142),Z2450,Z4147,(R (R u14 Z693 14) u142 142)⟩,⟨Z1195,Z2849,Z1195,Z1195⟩,⟨(R u106 Z1755 106),(R u96 Z3294 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨(R Z375 u136 136),Z2276,Z3823,(R Z375 u136 136)⟩,⟨Z896,(R (R (R Z2565 u52 52) u58 58) u178 178),Z896,Z896⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2927 57),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1905,Z3351,Z1905,Z1905⟩⟩,⟨⟨Z516,(R u106 Z2366 106),Z3936,Z516⟩,⟨Z990,Z2680,Z990,Z990⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R u57 Z3112 57),(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1969 37),Z3522,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2413,Z4034,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),Z2793,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1571,(R Z3210 u122 122),Z1571,Z1571⟩,⟨(R Z2033 u36 36),Z3633,(R Z2033 u36 36),(R Z2033 u36 36)⟩⟩⟩,⟨⟨⟨Z149,Z2183,Z3755,Z149⟩,⟨Z777,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4164,Z777⟩,⟨(R u96 Z1226 96),Z2862,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z1787 u33 33) u36 36),(R u96 Z3305 96),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z459,(R u37 Z2291 37),Z3866,Z459⟩,⟨(R Z904 u17 17),(R (R (R Z2592 u82 82) u113 113) u122 122),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u121 Z2937 121),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1910 37),Z3424,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z528,Z2382,(R u81 Z3986 81),Z528⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z2689 100),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u21 Z1456 21),(R u121 Z3132 121),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1974 37),Z3546,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R u79 Z2418 79),Z4048,(R (R Z616 u92 92) u108 108)⟩,⟨(R u21 Z1081 21),Z2806,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 Z1586 96),Z3231,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u100 Z2048 100),Z3645,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u57 Z2076 57),Z3666,(R u1 Z39 1)⟩,⟨(R u14 Z674 14),(R u79 Z2427 79),Z4064,(R u14 Z674 14)⟩,⟨(R u21 Z1133 21),(R Z2827 u53 53),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u96 (R Z1655 u92 92) 96),Z3258,(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3811,(R u100 Z186 100)⟩,⟨(R u96 (R u79 Z809 79) 96),(R u57 Z2490 57),(R u96 (R u79 Z809 79) 96),(R u96 (R u79 Z809 79) 96)⟩,⟨(R u57 Z1248 57),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z1854 100),Z3319,(R u100 Z1854 100),(R u100 Z1854 100)⟩⟩,⟨⟨(R u14 Z471 14),Z2343,Z3917,(R u14 Z471 14)⟩,⟨Z945,(R (R (R Z2619 u52 52) u59 59) u179 179),Z945,Z945⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z3038 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1934 101),Z3495,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u79 Z545 79),Z2390,(R u81 Z4010 81),(R u79 Z545 79)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2766,(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u14 Z1510 14),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2009,Z3557,Z2009,Z2009⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u121 (R u106 Z2096 106) 121),Z3690,(R u1 Z91 1)⟩,⟨(R u14 Z688 14),Z2437,Z4141,(R u14 Z688 14)⟩,⟨Z1182,Z2837,Z1182,Z1182⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),Z3262,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z2219 u108 108),Z3818,(R (R Z326 u5 5) u15 15)⟩,⟨(R u96 Z822 96),Z2560,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1305,(R u57 Z2924 57),Z1305,Z1305⟩,⟨(R u37 Z1879 37),Z3325,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R u106 Z2356 106),Z3930,(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨(R Z957 u17 17),(R (R Z2646 u83 83) u113 113),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z3105,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1959 37),Z3517,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z567,Z2409,Z4024,Z567⟩,⟨(R u21 Z1046 21),(R Z2777 u53 53),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u96 Z1539 96),(R Z3206 u122 122),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2025,Z3612,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u106 Z2168 106) u122 122),Z3750,(R u1 Z103 1)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4152,(R (R u14 Z695 14) u142 142)⟩,⟨Z1201,(R (R Z2854 u87 87) u117 117),Z1201,Z1201⟩,⟨Z1765,(R u96 Z3299 96),Z1765,Z1765⟩⟩,⟨⟨Z403,(R u37 Z2278 37),Z3824,Z403⟩,⟨Z897,(R (R (R Z2567 u52 52) u58 58) u178 178),Z897,Z897⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2928 57),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1906 37),Z3352,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z520,(R u106 Z2367 106),Z3939,Z520⟩,⟨Z992,(R u100 Z2683 100),Z992,Z992⟩,⟨(R (R Z1393 u83 83) u89 89),(R u57 Z3117 57),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u37 Z1970 37),Z3524,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z2415 79),Z4041,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),Z2796,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1574 u15 15) u32 32),Z3211,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2034 u36 36),Z3635,(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩⟩,⟨⟨⟨Z152,Z2185,Z3756,Z152⟩,⟨(R u14 Z788 14),(R Z2482 u108 108),Z4167,(R u14 Z788 14)⟩,⟨(R u96 Z1228 96),Z2869,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u96 Z3306 96),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u14 Z460 14),(R Z2299 u173 173),Z3868,(R u14 Z460 14)⟩,⟨(R Z906 u17 17),Z2594,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u121 Z2940 121),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u37 Z1911 37),Z3427,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z532,Z2383,(R u81 Z3998 81),Z532⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z2692 100),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u21 Z1458 21),(R u121 Z3137 121),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R Z1983 u167 167),Z3548,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R u79 Z2421 79),Z4049,(R (R Z617 u92 92) u108 108)⟩,⟨(R u21 Z1083 21),Z2811,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u100 Z2054 100),Z3651,(R u100 Z2054 100),(R u100 Z2054 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885765 ok1885765)
