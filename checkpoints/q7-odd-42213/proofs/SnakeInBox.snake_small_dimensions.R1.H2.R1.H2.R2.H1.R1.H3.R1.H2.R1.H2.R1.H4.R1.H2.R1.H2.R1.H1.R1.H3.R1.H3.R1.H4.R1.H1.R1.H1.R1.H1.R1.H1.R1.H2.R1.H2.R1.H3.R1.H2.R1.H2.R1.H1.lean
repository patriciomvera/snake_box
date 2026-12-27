import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2691746 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040583343) (lf 1810637) (lf 3293515)) (node (lf 9731956871) (lf 68723570860085) (lf 9076870068535266394278) (lf 2064508)) (node (lf 101715631349909) (lf 7315529805) (lf 132507192107217) (lf 101715631349909)) (node (lf 56628003282983) (lf 14161584277) (lf 8255168575) (lf 56628003282983))) (node (node (lf 13221568645) (lf 132503030849681) (lf 15101321423) (lf 3309933)) (node (lf 12013723795) (lf 12819316910) (lf 1117024664621465768) (lf 136354877866086)) (node (lf 14832377997) (lf 6376005711) (lf 2056439) (lf 14832377997)) (node (lf 216195324652584968) (lf 51682885550102) (lf 3195139) (lf 216195324652584968))) (node (node (lf 13355786375) (lf 32988906012692) (lf 8302034753247350751392) (lf 131951059927056)) (node (lf 1253525) (lf 5839118407) (lf 139104396091597) (lf 1253525)) (node (lf 6509830169) (lf 14966972559) (lf 141303956185273) (lf 6509830169)) (node (lf 1433773) (lf 1117015867454570648) (lf 3326231) (lf 1433773))) (node (node (lf 84122371432583) (lf 136901614280857) (lf 130307497435301) (lf 125355600674856)) (node (lf 14429659287) (lf 5436399625) (lf 132507192058063) (lf 14429659287)) (node (lf 55528894308389) (lf 132505178595473) (lf 138555311210682) (lf 55528894308389)) (node (lf 15906349229) (lf 1567320846489067610) (lf 3326251) (lf 15906349229)))) (node (node (node (lf 1106053) (lf 7583703087) (lf 53332690034775) (lf 3178845)) (node (lf 13892968591) (lf 68723570810925) (lf 9076870067985174806694) (lf 131955757547606)) (node (lf 7969822186296669536392) (lf 6241755149) (lf 9445818464107210014896) (lf 7969822186296669536392)) (node (lf 1324114368627277863) (lf 120960776290452) (lf 8188051518) (lf 1324114368627277863))) (node (node (lf 13221666949) (lf 1466419) (lf 1843297) (lf 3285391)) (node (lf 29138736029715) (lf 4161241136) (lf 62129722662957) (lf 138555109113976)) (node (lf 990895282853200020) (lf 5302181903) (lf 2056419) (lf 990895282853200020)) (node (lf 26391030824968) (lf 9076770979996205891734) (lf 3293443) (lf 26391030824968))) (node (node (lf 13356032135) (lf 101716973740197) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 12147925125) (lf 6912794631) (lf 130307497500845) (lf 12147925125)) (node (lf 1319057) (lf 6510223439) (lf 1153058410315055288) (lf 1319057)) (node (lf 4094042157) (lf 8255152219) (lf 3326241) (lf 4094042157))) (node (node (lf 92918464454789) (lf 136351858458776) (lf 1062975421309026468) (lf 138549740404776)) (node (lf 1253401) (lf 5369266184) (lf 131957436039342) (lf 1253401)) (node (lf 10773348923201055662084) (lf 132506252353681) (lf 68727664902204) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 139103322218715) (lf 3227955) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 7583703085) (lf 6510338127) (lf 3342685)) (node (lf 7674638256168252850312) (lf 12685058221) (lf 136905372803303) (lf 126458870415456)) (node (lf 155037179535378) (lf 15906513101) (lf 9445818463007429755056) (lf 155037179535378)) (node (lf 127005338443943) (lf 1761367) (lf 141304224686305) (lf 127005338443943))) (node (node (lf 2617319431) (lf 12550840499) (lf 53332622835744) (lf 3219847)) (node (lf 10268876947) (lf 1613893) (lf 68726792429645) (lf 10268876947)) (node (lf 999887088542466190) (lf 14027448519) (lf 1859763) (lf 999887088542466190)) (node (lf 8560118009301034123428) (lf 16711885015) (lf 3244303) (lf 8560118009301034123428))) (node (node (lf 1677795335) (lf 101716973625493) (lf 1876069) (lf 125354526933016)) (node (lf 1237015) (lf 127008023109831) (lf 1957999) (lf 1237015)) (node (lf 15100813457) (lf 53331750395921) (lf 1024123) (lf 15100813457)) (node (lf 7315234853) (lf 16846135515) (lf 3227943) (lf 7315234853))) (node (node (lf 9731940485) (lf 4501284810151336230938) (lf 60480052543558) (lf 131953475846196)) (node (lf 17593863946260) (lf 181425459019852) (lf 62129856946225) (lf 17593863946260)) (node (lf 125906229469349) (lf 6107619411) (lf 141304224768189) (lf 125906229469349)) (node (lf 7449600047) (lf 16980353243) (lf 3227973) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 7583703057) (lf 123710025195735) (lf 3318163)) (node (lf 3422740499) (lf 1135011022429913260) (lf 132506789388457) (lf 131956697071716)) (node (lf 14698111123) (lf 15906611405) (lf 811091) (lf 14698111123)) (node (lf 126455515512999) (lf 52232641372183) (lf 141304157569248) (lf 126455515512999))) (node (node (lf 4765048839) (lf 33538661834789) (lf 141302345490593) (lf 117657408552976)) (node (lf 1220755) (lf 15369609413) (lf 13429788191944442740780) (lf 1220755)) (node (lf 999903581216882830) (lf 14966972615) (lf 16712130775) (lf 999903581216882830)) (node (lf 8560118009301034107016) (lf 136903762043033) (lf 3326229) (lf 8560118009301034107016))) (node (node (lf 2751537157) (lf 846776247694688404) (lf 55531914428452) (lf 138548666662936)) (node (lf 1252047976952643590) (lf 117661570228358) (lf 7584210991) (lf 1252047976952643590)) (node (lf 1351717) (lf 62128917192721) (lf 1007675) (lf 1351717)) (node (lf 12684992677) (lf 1810525) (lf 3195179) (lf 12684992677))) (node (node (lf 13758734477) (lf 9224227824150620029082) (lf 128108608413863) (lf 1867876)) (node (lf 88520954929289) (lf 14631420108) (lf 62129789829168) (lf 88520954929289)) (node (lf 810742502202318980) (lf 1728659) (lf 1153060609606779068) (lf 810742502202318980)) (node (lf 12819226791) (lf 139103322218701) (lf 3162443) (lf 12819226791))))) (node (node (node (node (lf 155653) (lf 1450033) (lf 2072797) (lf 3342667)) (node (lf 11745239183) (lf 4094074925) (lf 8781695141208057757862) (lf 123159664394326)) (node (lf 6789122479188201341064) (lf 6241755205) (lf 141303419363537) (lf 6789122479188201341064)) (node (lf 56627600613383) (lf 14832836805) (lf 7449862207) (lf 56627600613383))) (node (node (lf 11074117765) (lf 132503030833321) (lf 14967070935) (lf 3342701)) (node (lf 12013756563) (lf 4228358177) (lf 1941613) (lf 138553901154406)) (node (lf 14832607393) (lf 7449747535) (lf 2023651) (lf 14832607393)) (node (lf 26391030841380) (lf 9076798002144061571270) (lf 3227907) (lf 26391030841380))) (node (node (lf 13355835527) (lf 29140413874196) (lf 9445746397716005191840) (lf 136349106503696)) (node (lf 99516071190661) (lf 6912860231) (lf 139104396091565) (lf 99516071190661)) (node (lf 6509830161) (lf 16040714383) (lf 141303956054201) (lf 6509830161)) (node (lf 1532079) (lf 1794139) (lf 3195163) (lf 1532079))) (node (node (lf 92918464454791) (lf 136901614182553) (lf 1062977070778040516) (lf 126455112319016)) (node (lf 118207768879239) (lf 5369282628) (lf 132507192058031) (lf 118207768879239)) (node (lf 55528088969221) (lf 132506252353741) (lf 2072701) (lf 55528088969221)) (node (lf 15906218125) (lf 1567320846287716428) (lf 3178801) (lf 15906218125)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 6510338139) (lf 3195229)) (node (lf 6493974569610265067656) (lf 12685107381) (lf 132506789404901) (lf 136353804124246)) (node (lf 7969822190145161576584) (lf 3984911095072614285324) (lf 8892402629997261095088) (lf 7969822190145161576584)) (node (lf 1324114368224616454) (lf 118761350267028) (lf 7382745150) (lf 1324114368224616454))) (node (node (lf 13221798021) (lf 3959857203) (lf 53332690051153) (lf 3342703)) (node (lf 29138736029701) (lf 4161241120) (lf 68727060930637) (lf 29138736029701)) (node (lf 990895282853150860) (lf 7449862223) (lf 2056403) (lf 990895282853150860)) (node (lf 101716168335525) (lf 9076798002144061472918) (lf 3318163) (lf 101716168335525))) (node (node (lf 7305658333200028598407) (lf 103915996995749) (lf 6913040483) (lf 1245208)) (node (lf 1220741) (lf 56630687948871) (lf 1080994217999302828) (lf 1220741)) (node (lf 1843361) (lf 7583965263) (lf 1121531562716496056) (lf 1843361)) (node (lf 3288702989) (lf 6376087579) (lf 3227941) (lf 3288702989))) (node (node (lf 92919001325701) (lf 136351858360472) (lf 1062977070777794724) (lf 1474612)) (node (lf 18143619768341) (lf 647245) (lf 131407076245678) (lf 18143619768341)) (node (lf 99517413531813) (lf 1080987069898670284) (lf 68727664771132) (lf 99517413531813)) (node (lf 7449485359) (lf 15101305051) (lf 3309875) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 3288670225) (lf 6376087639) (lf 3211615)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 132506789404841) (lf 131956428636256)) (node (lf 1269907) (lf 14832738501) (lf 1007715) (lf 1269907)) (node (lf 127004935774343) (lf 52232641470535) (lf 141303956250849) (lf 127004935774343))) (node (node (lf 4764803079) (lf 12148170899) (lf 53332488618016) (lf 83572547584016)) (node (lf 99516071190675) (lf 6778626117) (lf 68726792429613) (lf 99516071190675)) (node (lf 999903581619568790) (lf 14966989007) (lf 1728691) (lf 999903581619568790)) (node (lf 8560081976655523119240) (lf 14564384921) (lf 3326223) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 846777897163571364) (lf 59930162274341) (lf 126454038577176)) (node (lf 47830433718291) (lf 118211393151111) (lf 7584211047) (lf 47830433718291)) (node (lf 10805780625) (lf 7584096337) (lf 8389615707) (lf 10805780625)) (node (lf 7315365933) (lf 16846151899) (lf 3309863) (lf 7315365933))) (node (node (lf 11611021453) (lf 12819341499) (lf 60480052543526) (lf 136351522422836)) (node (lf 13745371906056) (lf 1695949) (lf 62129856716849) (lf 13745371906056)) (node (lf 125905424130181) (lf 5839151123) (lf 141304224653533) (lf 125905424130181)) (node (lf 4058562945784431820814) (lf 15101305037) (lf 3293509) (lf 4058562945784431820814)))) (node (node (node (lf 4630683653) (lf 91882494582086001678942224) (lf 15101321435) (lf 3195235)) (node (lf 5570224147) (lf 1564735) (lf 136904835899561) (lf 136354743648356)) (node (lf 14698373275) (lf 15906480269) (lf 811059) (lf 14698373275)) (node (lf 1384489) (lf 51682885648454) (lf 141303889133792) (lf 1384489))) (node (node (lf 2582715319200744800263) (lf 29140480991253) (lf 141302345474209) (lf 123154966773776)) (node (lf 12147925139) (lf 15369543813) (lf 139104396091621) (lf 12147925139)) (node (lf 1318945) (lf 16040714439) (lf 16577781975) (lf 1318945)) (node (lf 385069) (lf 16711950553) (lf 3211543) (lf 385069))) (node (node (lf 1677860873) (lf 846777897163456660) (lf 59380406452260) (lf 1376296)) (node (lf 10268893331) (lf 126457663250566) (lf 7449927759) (lf 10268893331)) (node (lf 29140078370853) (lf 101553901350691461298487312) (lf 16980599003) (lf 29140078370853)) (node (lf 11611185293) (lf 68725987057755) (lf 3244331) (lf 11611185293))) (node (node (lf 918828891648401540) (lf 1548349) (lf 127008828350631) (lf 1884262)) (node (lf 101715094462601) (lf 1679437) (lf 62129789599792) (lf 101715094462601)) (node (lf 1026915284316102788) (lf 14698602707) (lf 1139548160517701820) (lf 1026915284316102788)) (node (lf 11745419407) (lf 15101305037) (lf 3195211) (lf 11745419407))))) (node (node (node (node (lf 155655) (lf 3288719401) (lf 16980353229) (lf 3178833)) (node (lf 13892722831) (lf 8389107765) (lf 9076843046387410583718) (lf 125358687682646)) (node (lf 7969714099905612644488) (lf 7315497029) (lf 132507057856721) (lf 7969714099905612644488)) (node (lf 56628003266567) (lf 14564237461) (lf 8188182622) (lf 56628003266567))) (node (node (lf 13221601413) (lf 132503030833297) (lf 14967038159) (lf 3211631)) (node (lf 7748434236364146507923) (lf 4228259873) (lf 68727060930661) (lf 136355548954736)) (node (lf 14832607373) (lf 6375989319) (lf 2023635) (lf 14832607373)) (node (lf 22542538801160) (lf 8191327264458147414166) (lf 3252619) (lf 22542538801160))) (node (node (lf 11208417415) (lf 32988905898004) (lf 9445746397716005126304) (lf 138548129792016)) (node (lf 10268876933) (lf 6912925767) (lf 139104127590605) (lf 10268876933)) (node (lf 1297089471455625232) (lf 8781650092566125265038) (lf 1153058410315186392) (lf 1297089471455625232)) (node (lf 12483674284) (lf 6376104027) (lf 3244315) (lf 12483674284))) (node (node (lf 92919001325703) (lf 101716906541208) (lf 1062977070778040484) (lf 131952670539816)) (node (lf 14429642899) (lf 4698177544) (lf 132507191861423) (lf 14429642899)) (node (lf 55528894341157) (lf 123709085556881) (lf 68726792364093) (lf 55528894341157)) (node (lf 1433647) (lf 1567320846489067596) (lf 3211569) (lf 1433647)))) (node (node (node (lf 1204359) (lf 62125695672361) (lf 53332690001999) (lf 3277149)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 136904835916005) (lf 138552827412566)) (node (lf 7969822190145161560200) (lf 14027432133) (lf 9445818464107209818288) (lf 7969822190145161560200)) (node (lf 1324114368627269638) (lf 120960373522580) (lf 141304224751857) (lf 1324114368627269638))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 53332622934096) (lf 3252619)) (node (lf 1243006692703223812) (lf 4161142816) (lf 68727060930605) (lf 1243006692703223812)) (node (lf 10403111055) (lf 7449731087) (lf 2056371) (lf 10403111055)) (node (lf 101716705222823) (lf 9076798001593970114710) (lf 3326211) (lf 101716705222823))) (node (node (lf 1122313) (lf 103916265447589) (lf 194620404039779) (lf 117657945423896)) (node (lf 1482901) (lf 56630687883271) (lf 1135039063399170220) (lf 1482901)) (node (lf 10805780625) (lf 6510223437) (lf 1153058409375531192) (lf 10805780625)) (node (lf 7315267629) (lf 4501428942933745877018) (lf 3309861) (lf 7315267629))) (node (node (lf 92919001391241) (lf 4228358203) (lf 1892455) (lf 123157382692916)) (node (lf 13745439023113) (lf 745549) (lf 1974385) (lf 13745439023113)) (node (lf 125905692598437) (lf 1080978823360118928) (lf 68726725247036) (lf 125905692598437)) (node (lf 4228243495) (lf 16980353243) (lf 3350935) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 7583703081) (lf 6376054863) (lf 3244383)) (node (lf 1204243) (lf 16980091061) (lf 136904835915945) (lf 136354475212896)) (node (lf 1532059) (lf 15906480325) (lf 1007699) (lf 1532059)) (node (lf 127005338427527) (lf 52232641470487) (lf 141304157634800) (lf 127005338427527))) (node (node (lf 2617434119) (lf 102266662445202) (lf 141302345490653) (lf 98965710602256)) (node (lf 10268876947) (lf 6778560517) (lf 13429734148748914294828) (lf 10268876947)) (node (lf 999903581619568782) (lf 16040730831) (lf 1126035161941164210) (lf 999903581619568782)) (node (lf 8560118005452542083208) (lf 136904298930391) (lf 3178773) (lf 8560118005452542083208))) (node (node (lf 22541666164741) (lf 846777897163571348) (lf 59380406698052) (lf 131951596797976)) (node (lf 47830433718279) (lf 127007486173319) (lf 62129856897103) (lf 47830433718279)) (node (lf 15100813465) (lf 6510223377) (lf 8389615675) (lf 15100813465)) (node (lf 3984766962290204639244) (lf 14967070875) (lf 3326247) (lf 3984766962290204639244))) (node (node (lf 13758505101) (lf 12685107355) (lf 56631426072614) (lf 1753174)) (node (lf 17593863946248) (lf 1794253) (lf 62129722499121) (lf 17593863946248)) (node (lf 125906229502117) (lf 1761491) (lf 139104127525053) (lf 125906229502117)) (node (lf 11879702695) (lf 16980386013) (lf 3342661) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 97318524493969) (lf 123710025162959) (lf 3309923)) (node (lf 10134659219) (lf 516155) (lf 136905372803241) (lf 138553766936676)) (node (lf 12684845197) (lf 8707854109071898083468) (lf 679987) (lf 12684845197)) (node (lf 22542605918217) (lf 51682885648406) (lf 3162371) (lf 22542605918217))) (node (node (lf 10134560903) (lf 33538661720085) (lf 141302345441489) (lf 125353990062096)) (node (lf 10268876933) (lf 125358017388676) (lf 132507057823949) (lf 10268876933)) (node (lf 2214797329) (lf 13893165199) (lf 2039929) (lf 2214797329)) (node (lf 483373) (lf 15101272217) (lf 3277079) (lf 483373))) (node (node (lf 2751602697) (lf 101716973658265) (lf 130307766132933) (lf 117659019165736)) (node (lf 118207768879251) (lf 5436399685) (lf 7449927727) (lf 118207768879251)) (node (lf 55528357437477) (lf 132506252353743) (lf 16980598971) (lf 55528357437477)) (node (lf 15906218149) (lf 68725987057741) (lf 3260715) (lf 15906218149))) (node (node (lf 1216014781417381894) (lf 4094124085) (lf 131407143297191) (lf 1966192)) (node (lf 119307280507017) (lf 5436448837) (lf 62129655382064) (lf 119307280507017)) (node (lf 1026919682631049348) (lf 14430134419) (lf 1153060608667254972) (lf 1026919682631049348)) (node (lf 16040452263) (lf 16980386013) (lf 3244363) (lf 16040452263))))) (node (node (node (node (lf 141838207991812) (lf 62125695688745) (lf 1826911) (lf 3293521)) (node (lf 13892706439) (lf 8389107757) (lf 9076870068535266164902) (lf 126458199326806)) (node (lf 7969822190145161576596) (lf 7315628109) (lf 132507057660081) (lf 7969822190145161576596)) (node (lf 1324083581899038726) (lf 120960776290500) (lf 8188182590) (lf 1324083581899038726))) (node (node (lf 11074183301) (lf 132503030800529) (lf 1008928926708973774) (lf 3244399)) (node (lf 1220629) (lf 4094042145) (lf 62129722662989) (lf 138554572243056)) (node (lf 990879889287708812) (lf 7449731143) (lf 2023603) (lf 990879889287708812)) (node (lf 26391030841352) (lf 9076798002144061571222) (lf 3260675) (lf 26391030841352))) (node (node (lf 13355901063) (lf 103916265447603) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 12147957909) (lf 5839052807) (lf 139104127590573) (lf 12147957909)) (node (lf 1319065) (lf 1712209) (lf 1153058410315186360) (lf 1319065)) (node (lf 3288703013) (lf 6241869907) (lf 3293467) (lf 3288703013))) (node (node (lf 84122371432581) (lf 136351858458792) (lf 1044961022799544484) (lf 136350717116456)) (node (lf 14429642887) (lf 5369282568) (lf 131407143362735) (lf 14429642887)) (node (lf 55528894275589) (lf 132505178579089) (lf 68727664902236) (lf 55528894275589)) (node (lf 3288719399) (lf 15101305051) (lf 3195187) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 3288702993) (lf 6510338135) (lf 3293533)) (node (lf 7674638256168252850316) (lf 16980091067) (lf 128108608659625) (lf 125359358771296)) (node (lf 155035032051730) (lf 14832771277) (lf 9445818464106941382832) (lf 155035032051730)) (node (lf 96218610196615) (lf 120960776175764) (lf 141304224751841) (lf 96218610196615))) (node (node (lf 1543577607) (lf 1378133375302656018) (lf 53332622934048) (lf 3187075)) (node (lf 1243022085866012676) (lf 4026925088) (lf 62129722466349) (lf 1243022085866012676)) (node (lf 855771900466610318) (lf 4058707078566841466894) (lf 1859795) (lf 855771900466610318)) (node (lf 128105521160359) (lf 15101272279) (lf 3350935) (lf 128105521160359))) (node (node (lf 22541666164743) (lf 103916265447573) (lf 15504023779) (lf 123155503644696)) (node (lf 12147925125) (lf 12027736550504854511622) (lf 1135037413527748780) (lf 12147925125)) (node (lf 15100813465) (lf 7583965261) (lf 2056315) (lf 15100813465)) (node (lf 4094009381) (lf 14967087323) (lf 3211559) (lf 4094009381))) (node (node (lf 756688309476966532) (lf 4228341811) (lf 61029808136231) (lf 126455917625396)) (node (lf 18143619751945) (lf 745551) (lf 62129856946257) (lf 18143619751945)) (node (lf 99517145063557) (lf 1728595) (lf 141304224768237) (lf 99517145063557)) (node (lf 7449468967) (lf 1810651) (lf 3178821) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 62125695639569) (lf 12913153249393756520526) (lf 3293535)) (node (lf 1543675923) (lf 16980091053) (lf 136905372803301) (lf 126459138850916)) (node (lf 1794203) (lf 13758931085) (lf 1007667) (lf 1794203)) (node (lf 95668787273862) (lf 47834326425623) (lf 141304157634784) (lf 95668787273862))) (node (node (lf 4764917767) (lf 1482805) (lf 123710025179297) (lf 1179664)) (node (lf 12147925139) (lf 1459221259950268420) (lf 13429788193594314162220) (lf 12147925139)) (node (lf 999903581619536014) (lf 14027448463) (lf 16712130791) (lf 999903581619536014)) (node (lf 8560118009301034123400) (lf 123709622509721) (lf 3277077) (lf 8560118009301034123400))) (node (node (lf 1677795333) (lf 828761849185206420) (lf 59380406698020) (lf 136349643374616)) (node (lf 1252013892092182534) (lf 127008023044231) (lf 7584211023) (lf 1252013892092182534)) (node (lf 15100813457) (lf 7583965201) (lf 1007707) (lf 15100813457)) (node (lf 12685025453) (lf 9224371956933029675162) (lf 3162411) (lf 12685025453))) (node (node (lf 11610988677) (lf 12819325083) (lf 60480052314150) (lf 1835104)) (node (lf 17593863929864) (lf 1794255) (lf 62129789829200) (lf 17593863929864)) (node (lf 125906229436549) (lf 1794259) (lf 1153060609606910172) (lf 125906229436549)) (node (lf 16040468655) (lf 1843421) (lf 3293511) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 132503030849705) (lf 15101321431) (lf 3178861)) (node (lf 12013707411) (lf 516143) (lf 1080992019110461608) (lf 131956831289446)) (node (lf 12684894357) (lf 5436465223) (lf 67076786634802) (lf 12684894357)) (node (lf 26940786647049) (lf 47834259308566) (lf 3187075) (lf 26940786647049))) (node (node (lf 11208302727) (lf 32988906012708) (lf 9445746397716005191888) (lf 126453501706256)) (node (lf 12147957909) (lf 1630279) (lf 132507057823917) (lf 12147957909)) (node (lf 53328528744465) (lf 16040845519) (lf 136905775325369) (lf 53328528744465)) (node (lf 163831125229612) (lf 16711884953) (lf 3293463) (lf 163831125229612))) (node (node (lf 2751668233) (lf 136901614280873) (lf 128108474179749) (lf 123156577386536)) (node (lf 10268893319) (lf 4765294601) (lf 13503521126143398363182) (lf 10268893319)) (node (lf 29139809902597) (lf 123709085573265) (lf 16846119099) (lf 29139809902597)) (node (lf 12684992653) (lf 1567305453124927564) (lf 3309867) (lf 12684992653))) (node (node (lf 1216014783430656015) (lf 8389107771) (lf 9076870068535266394310) (lf 2031736)) (node (lf 119309428007063) (lf 6241787981) (lf 141303419363565) (lf 119309428007063)) (node (lf 1368103) (lf 14698569875) (lf 8255299647) (lf 1368103)) (node (lf 12819226767) (lf 16980353229) (lf 3260747) (lf 12819226767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ea355c2c50735 0x5bc12d46ad8806 0x15442c446af8192 0x1ace28a85888d63) (w 0xe8203dc31700f5 0xf7421746b5858a 0x149c29884808d6f 0x1aee26985868d73)) (q (w 0xe2425d80290579 0xddc2ad8577070e 0x1afe02d80f48d7b 0x1084360c41b05f1) (w 0x1b1628e839c8d87 0xa4363c0b9001d 0xe22364c3870712 0x1b362bb86cb8a56))) (q (q (w 0x1b3e06d80df001d 0xe961d285250755 0x11c21d5c5210aed 0x31c1c446d18896) (w 0x1b5631885fa8da7 0xe9a36bc14f0209 0x14542c246d9883e 0x170a36ec39b0db7)) (q (w 0x1b7e30985c38c62 0x40a2ddc5bb01ad 0x51c09846e1828e 0x1b96063866a8dc7) (w 0x15f2373c0c70ce5 0x16ac2df46e98976 0x177c30c86008b57 0x9522dfc1bf05e2)))) (q (q (q (w 0x3a375c0bb0466 0xcb436e46ed8176 0x16bc2f043298652 0xdd41c4432d837e) (w 0x1b76359839a8bc3 0x15e2377c51b08b1 0x51c08246f1852a 0x1bd620183888de7)) (q (w 0x1bde1f7840105f1 0x1be6335825d0cb5 0x35c2e0c5af0b81 0x1014260857c8df7) (w 0x1bfe251857c8dfb 0x1622380c41f0749 0x177c0df47038aae 0x1c16269858a8bbf))) (q (q (w 0xf3c383c31305f1 0xdfc08c83d68e13 0xdfe359839c8233 0x912364c6f70d91) (w 0x33c376470b82c2 0x1b261ba86c88ddb 0x314386c0b5001d 0x1c461ba83a68e1f)) (q (w 0x1c3c1c587090711 0x1c4e2a8856a8e13 0x1c261ba8709074d 0x192c38ac2610cd5) (w 0x1c660b0823e8e2f 0xce41eac3d5084d 0xaba213c137025e 0x29c122471b8286))))) (q (q (q (q (w 0x1c7e28b856a8e3b 0x10c2390c40f0735 0x1c96207872386a6 0x1c9e17886d50c49) (w 0xac4171472989be 0x1cb60a184308e57 0x168a397c13b0861 0x1cc600385db0c5a)) (q (w 0x68a149c2930389 0xf641c6473382c2 0xa3614682928e6b 0x13f2149c2850ad1) (w 0xfc41eb4737842a 0xa5c0e243f1822e 0x58422c4739851e 0x4c413b82a08e77))) (q (q (w 0x16bc2d64131826e 0x19e4252867c84ef 0x16b61a984328543 0xaaa2d7c3b10a89) (w 0x65a39ec141050a 0xaba39fc1f5035a 0x8540d34741850a 0xb9a3a2c05f0e87)) (q (w 0xb9a3a3c05f06a6 0xafc3a3474980be 0x143c33e474b8cb6 0x1d2c3a6c2d90662) (w 0x1d2e024819703ea 0xaba3a7c4ad0ad1 0x11f43a547518406 0x504391475388f2)))) (q (q (q (w 0x1d343abc40f0eab 0x12433a8753035a 0x14dc2d7847908fa 0x3d20d6c64b08f2) (w 0xd64218474d81a2 0x14dc0d6854686b3 0x168c00341ad88f2 0x17c17245a38b4a)) (q (w 0x1d4e196862a8b4b 0x3a3acc3050acd 0x1abe12a86af0466 0x6fa3adc1910389) (w 0x84c0d047318e62 0x68602f87430c82 0x6fa3aec3550865 0x144c22a45db8bb6))) (q (q (w 0x17f62fe82f08ebf 0x1d86148828b0389 0xf5a357c25f0d5e 0x7c0374763822e) (w 0x1d9e0ec82548ecb 0x10c2051c0a30469 0x131c23242358282 0x1dae28b85888ed3)) (q (w 0x16762cf859d000d 0x1a222cfc6af032d 0x143c344c65d0e8a 0xb62357c33105a2) (w 0xe443a547458b5e 0x137c14e87528e97 0x1d4e2c2858903e2 0x19d23b6c0ab01ed)))))) (q (q (q (q (q (w 0xfb417c476f881e 0xe2c1c483130ee3 0xe1c1ff87708ee7 0x1dcc04e800f0052) (w 0xb441d88375074e 0x101c3b780490a6e 0x1dbe391867c87ff 0xffc2c687718282)) (q (w 0x167a0d6c64b035a 0xffe02486ed0322 0x196a2cfc40f0741 0x6b42b0477387fe) (w 0x1dd602482d905ee 0x1a223bbc2bb08cd 0x133c28585990e96 0x14d41bc800f0eee))) (q (q (w 0x14dc123824d0eea 0x11ec23e847902fe 0x10a40d683ff0c96 0xbcc0fa81c30382) (w 0x91e02482d90662 0x936267850b0b31 0x1a26119800f0eee 0xbcc376842904ae)) (q (w 0x1dd62a382d90662 0x3c126c1770499 0xbcc29a83790ef3 0x92c2a382d90662) (w 0x7040fa82470eea 0x11f423d81ad0852 0x158429b804908f2 0xb6417b81c3035a)))) (q (q (q (w 0xec436442478092 0x124123877585a2 0x1dd60248774848f 0x5fc2a1874b0d5d) (w 0x12416c847d08f2 0xac00746af8c96 0x14cc1bc82590e97 0x1dee3768389071e)) (q (w 0x14cc119874b0719 0x1dec357825504b6 0x7d41ff80490dda 0x1de23bdc775048e) (w 0x151c12a825b0466 0x92612486888ef3 0x68404881210119 0xde41c584610a16))) (q (q (w 0x1d94126800f02f6 0x1514124825902b2 0x14dc3bd87790d5e 0x11ec23e847902fe) (w 0x6b41ff86ed0c96 0x7ec0e087730852 0xcc4179824703ea 0x236024877505b2)) (q (w 0x65a090c05f01e9 0x23602483ff011a 0xb620d0c1610349 0x28c29a42478092) (w 0xce409c81150ac2 0xa6c12382f7067a 0xe84358836f01a2 0x1a0433a840f0e42))))) (q (q (q (q (w 0x11ec29b82bf0eea 0x902046c08d035a 0x147439040a38e3e 0x6b6207842e8273) (w 0x1cb2123c3550861 0xaec1c7424986aa 0xbde10a82ae849b 0x6821ffc05f01ed)) (q (w 0x103c32e447b80be 0x15861b8872088fb 0x902344c1130149 0x1d41b546af8a2e) (w 0x1bb60a9808b0122 0x98c396c3bf0a95 0x1dce2c6850e8ecb 0x15123bac3790de9))) (q (q (w 0x45c0944779877e 0x1df60a381068ef7 0x7ec0fc8147026d 0x1243968263032e) (w 0xb641dc870883f7 0x14dc0fd83390092 0x167a0fdc08d08f2 0x11e633a80d1057e)) (q (w 0xefc23c82d10d91 0x2360fd808d0092 0x7ee25682890ad1 0x184a23cc213055d) (w 0xa622cfc2f10daa 0x9842a5427584ea 0x184e29b85448533 0x69a364c3bb0a89)))) (q (q (q (w 0xac41c746d580be 0x1dfe1ba838a8e13 0x115a3c0c13b0555 0x1e1612187838a36) (w 0x15223c3c3b10a95 0x146423847898776 0x2423c6c39f0f17 0x134c2c2478f8106)) (q (w 0x123422784848f23 0xdd41d447938a6e 0x1e5e22584728f2b 0x1e6626d84dd0b7d) (w 0x95a3cdc51908e9 0x30e061810d003e 0x16123cec0c704ad 0xd74223479f8aa2))) (q (q (w 0xd7420e84468f43 0x1e8e1f58442888f 0x12223d2c4a50ad1 0x841c547a7857e) (w 0x14dc246854a8f53 0x1eb606382548f57 0x1ebe02e835705d1 0x15f213cc11504f1)) (q (w 0xebc38847b187ea 0x1ece15884588e23 0x12123dac1150251 0x31c1c547b78082) (w 0x1eee269879e8f73 0x95a3dec53104a5 0xdd43dc47bf8a62 0x9de13b80068f83))))))) (q (q (q (q (q (q (w 0x12123e1c5510acd 0x1f16227848b0a76 0x95a3e3c05d05d1 0x134c27c47678ece) (w 0x1f2e1ab84fc8f93 0x11d23e6c0230255 0x1f4616287cf8896 0x11fa3e9c3f50711)) (q (w 0x15442c347d5889e 0x15dc29484688faf 0x8c0ed817a8fb3 0x1ee012807a8fb7) (w 0x1e1a2d7c5390b5d 0xecc3e047878a72 0xca620a83288f83 0x1a2d4c5a9000d))) (q (q (w 0x169c00345a18b42 0x169e2eb81be800f 0x6fa2ebc5d9037d 0x17a411741bf8bba) (w 0x17762f3822e8bb3 0xbc2117c5eb045d 0x17ec17845e78bf2 0x17ae2ff82f08bd3)) (q (w 0xbc22fcc60105e1 0x186c22642f18c06 0x113630e844c8bf7 0x179a2d3c62f0b4d) (w 0x18c430545e78c5e 0x168631885a08bff 0x17722ebc6310bad 0x18c42f445dd8c62)))) (q (q (q (w 0x17ee31885fa8bd3 0x17422e5c62d0b95 0x18b42f845d18c5a 0x176631685d88be3) (w 0x6fa003c629000d 0x18a42f541bf8c52 0x171e30c85c68bd7 0x17da2f9c6190be5)) (q (w 0x186430345f78c32 0x180e30c860e8c03 0x16a2303c6190c2d 0x18642fc45a98c32) (w 0x16ce2f685b28bf3 0x16e22eac5ed0ba9 0x17b42e445b98bda 0xbd617a86bc8b93))) (q (q (w 0x116a2f6c1610f09 0x1bbc11f460b82c2 0x8ac398460f82c2 0x9040af8617845a) (w 0x1e0c11f4619848a 0x132c0f085788c37 0xe3c18a852b0c3b 0xfd4314c6cd0712)) (q (w 0x86425287ca8c5b 0x73418285be8c5f 0x19ba318c45708b2 0xb1c2d146bd858a) (w 0x1e0e1ce83a106e6 0x3a30ec61d0aed 0x1f2e369878586f2 0x1c623eec2b10719))))) (q (q (q (q (w 0x161a3efc7a50a2e 0x14a42a7848909a2 0x1f8e0a085ac8fc3 0x4aa3f2c0d10751) (w 0x77426547e78fb6 0x14e41d885488fd3 0x6040c187308fd7 0x1c0e20587028fdb)) (q (w 0xf323f7c4a705e1 0x15fc28f47f18aae 0x1fd62c184308fe7 0x156c211837b07e1) (w 0xdf407280a487e3 0x29605b81130466 0x1e06c80070b79 0x1fde2fc86210971))) (q (q (w 0xf8a3fcc4d109f5 0x6a23fdc5e70c12 0x3341c447fd80be 0xbe2400c4030fff) (w 0x11c2401c4250846 0x13f2402c44b09a6 0xd4c17481a908a6 0x29c39a480780be)) (q (w 0xba407b84330562 0x3d239ac05f06a6 0x15443d247e58fca 0xc5c01282bc9013) (w 0xc5e066812b071a 0x1cd22aac5550ad5 0xc5a39ac3750282 0x4ac3ed82590a66)))) (q (q (q (w 0x201e10a88068fb7 0x161a39ac7350d0a 0x3da0f4c1e903d6 0x9ac12d480b814e) (w 0x3d401a81a4901b 0x187c25b480f809e 0x204e0e688118bce 0x12da302c5e70c09)) (q (w 0x16dc0574815839a 0x3642e082f08b6f 0xa7419645c1901e 0x9ec10282ab05e2) (w 0x17040ac81c7101a 0x3dc07a80a7012e 0x66c074805f069a 0x176a2e0c40b0642))) (q (q (w 0x10ba137c26f0bb2 0x17060a084330b82 0x1552407c4df0b0d 0x564406455584fe) (w 0x20660a0842e902f 0x1e5a40dc03708e9 0x115a40ec1eb03ce 0xcac238481f8896)) (q (w 0xd440d4821864a 0x208e00d84589037 0x116a412c44b08a9 0x15e2413c303060e) (w 0x204a414c2590a5a 0x6fc2db482b860e 0x1c01b82e6837f 0x58c07a80f7012e)))))) (q (q (q (q (q (w 0x16de2158141033e 0x17a414e8625101d 0x115c40f85130b7e 0x20ac2db880f904e) (w 0x170439a83c50822 0x188a2dbc20b040a 0x205640a882d865a 0x9ec155829d037d)) (q (w 0x3dc0538097101a 0x5640cf816301ea 0x8140cd823701d2 0x1c0a0dfc1410416) (w 0x20ae40a882b053a 0x207c417c5130ea5 0x115a415c82b08ae 0x161414e8513102a))) (q (q (w 0xbfc41583230b16 0x1cd42db8431037e 0x82c10281410b82 0xa742ac8588837f) (w 0x20ae225881a8b6f 0x15da418c3750719 0xc8c2c248338946 0x15a241ac4110862)) (q (w 0x16d241bc4b30392 0x3dc04b80af0bce 0x2be0cf816301ea 0x15940cfc29d0555) (w 0x20d4057880f0b7e 0xf6c1ee82370282 0x2be2a8883703d2 0x6fa2b2c34905cd)))) (q (q (q (w 0x2be39a85c1015e 0x19e20dfc35505d1 0x1540d440af815e 0xa7c15645c182c6) (w 0x6a405388168e6b 0x3341c6480f81ee 0x1f9c406481786ea 0x66c074880e8fcf)) (q (w 0x203e31384de901b 0x23a41bc5590b0d 0xd1241cc08506c2 0x2141b084e105a2) (w 0x17c406483b884a 0x2bc0a082af04f6 0x17e431084b4815f 0x203631584de8c43))) (q (q (w 0x177a0cfc27f033d 0x1f6a41ec2050416 0x17c174483f819a 0x16fa421c2b11083) (w 0x14ac1c348458b6e 0x212615a82e4908f 0x159a425c2b305e1 0x7f40e2484d8602)) (q (w 0x14a42ae848508fe 0x213e2be85790986 0xe241c583130579 0x2e00580bb10a3) (w 0xe9a429c4e3090d 0x14e41ba83b10e9a 0x10ba42ac0af00be 0xe2a42bc38707b2))))) (q (q (q (q (w 0x17e2383c3890e0e 0x17f242cc4110816 0x10c242dc4110816 0xec442b485d8692) (w 0xec41c4485786ea 0x29c1ec885f86ea 0x169415f87e490c3 0xdd41d888570562)) (q (w 0x17c20380af0a72 0x101c21840af90aa 0x2156198836a8fcb 0x95a1a8c3510865) (w 0x50405748578a5a 0x218e2a98566815f 0x65a432c287055d 0x65e242847f03fa))) (q (q (w 0x3a0fec0bb0715 0xd5411a486786fa 0x21ae03a812a90d3 0x21b61108083011d) (w 0x21be066876104a9 0x6fa057c0af0ce9 0x14407a41bf80b6 0x21ce18a82bc90e3)) (q (w 0x21d6191831f08e1 0x15aa107c20f055d 0x11841c648778a2a 0x21ee2c8857690f3) (w 0x15da43ec3f5071d 0x14cc3dc487f8976 0x1b62440c0c30042 0x1eda36cc3b701c2)))) (q (q (q (w 0x128c22a47b7807e 0x22162c685489107 0xea41d3833905b5 0x42a16dc53906fa) (w 0xf4086488781c6 0x1efc2334889820e 0x1d9e3b3817a9117 0x1aaa446c4c70af5)) (q (w 0x5d4232479b8f36 0x234240488f897e 0x113c232489188fe 0x225624b85469127) (w 0x225e05e80670205 0x2266246844f08c5 0x224244dc58d1129 0x227629b848d089e))) (q (q (w 0x227e06980d504ed 0x22862fe82f10f06 0xb04194c329065d 0xeac44d432f89ae) (w 0xac41c3489b8976 0x22961d785e09147 0x229e1ed8409085d 0xe9a3efc2850fbd)) (q (w 0xa41c448a98762 0x8cc3a548ab870e 0x1d2e1c6825b04aa 0x1b4a456c3bf0a91) (w 0x54422046d3877a 0x16441b48444915f 0x9740b8825a9163 0x22d619b81369167)))))))) (q (q (q (q (q (q (q (w 0xea245bc53b0751 0x22a245cc3a70672 0xeec3e948a98a72 0x53403681029177) (w 0xe24189838a917b 0x2306142823e917f 0x151236cc3750db1 0x184a461c5370922)) (q (w 0xfcc1c748c5891a 0x23261ba83a2918f 0x11e1d18047074d 0x232e07382d30749) (w 0x14e41ba83b1008d 0x233e07383ac919b 0x14e41da85930a89 0x234625d8464876b))) (q (q (w 0x10fa264c4c902f1 0x11742a248d38842 0x2356366887d0a4a 0x235e25d84c10579) (w 0x1bd2169c2d30759 0xdd41d988d98182 0x23761bc838891b7 0x119a46fc1e30999)) (q (w 0x14ac2bb48e1889e 0xc34188838711c7 0x239e0a7844891cb 0x13ea3a7c2870e9d) (w 0x133210cc21906ae 0xdec02348e983c2 0x23ae24a854a808f 0x13ea187c30f11c9)))) (q (q (q (w 0x30442f48e5842a 0xd9c03a809291db 0x23be14a86e88127 0x412478c4e50a11) (w 0xecc2f048f381c2 0xdec1d348f5818e 0x53c060810691ef 0x23ee2c886e891f3)) (q (w 0x1cb22a3c58d0a8d 0xfd41c348fd8922 0x84014810891ff 0x42624885468053) (w 0x151e0b880b304ad 0x119a480c1db02f1 0xb5c4334903870a 0x219e29d83a5074e))) (q (q (w 0x94a274c1f709d1 0x1422129c1710462 0x15f439c84e3043e 0x64410f81b6920b) (w 0x120c29d82d8920f 0xf1417849098902 0xac0bc490b860e 0x243e23181d9121b)) (q (w 0x11c423a81ef030d 0x58414284b89223 0x9ce13981c48973 0x1bca30bc6170481) (w 0x2d41c5491381be 0x245e144856a922b 0xa2411f81d10ad9 0x246e207839c9233))))) (q (q (q (q (w 0xe323dcc3bf0f71 0x128c22b47b38f66 0x247e36d839c923b 0x15ea490c53304ad) (w 0x2496251892384f6 0x1e72493c30505c5 0x1612494c72d0a4e 0x22f2495c551081e)) (q (w 0x64442948bd84ba 0x120c198890890a7 0x23f629b88fc9213 0x132a37fc27b0dfd) (w 0x1d1a496c31b03c6 0x14ac1c6492f858a 0x24ce05387089263 0x11223c7c21d0f1d))) (q (q (w 0xbfc1f149358666 0x20662078818926f 0x20d418f85150e41 0x24ee0a082ae9273) (w 0x24f626083630a21 0x24fe1ba83af0fa5 0x22a246fc31b11bd 0x14dc44848a986ea)) (q (w 0x226e2c6889a9123 0x151a483c493120d 0x984494454784ba 0x214e24988529253) (w 0xb6a17ac3ed05e9 0x73c25c400d801a 0xfb629087e085b7 0x2412197c415065d)))) (q (q (q (w 0x148c24344b98926 0x8cc2a344838906 0x2e1bc800a890f 0x1cea197c34b065d) (w 0xff447745478896 0x20a429588788e77 0xa5420185790afa 0xac43947e1819a)) (q (w 0x20a42be852b071a 0x100c06682950de2 0x20a6496812a8de3 0x59c12148798afa) (w 0x241618a857c91df 0xb141b980d3073d 0xac22f82bc925b 0x2506162847088bf))) (q (q (w 0xdbc3ee49438896 0x61a4a2c39b05c6 0x34c1ce49478062 0x252e162839e9293) (w 0x146415984a708a9 0x31c3b3879c929b 0x253e20786b48ecf 0x110a4a8c2bd0719)) (q (w 0xff42bd4935926a 0xd8c1fd844492a7 0x79c0f784fa92ab 0x255e1d788fe83df) (w 0x83a4acc2870ad5 0x77c139420f827a 0x1b8c093812903fe 0x1041d241338266)))))) (q (q (q (q (q (w 0x104c2c2403d807a 0x10542df41df8aae 0xd7c17c41ff8826 0x14bc1c6427386ca) (w 0x10c417f842e86cb 0x14e42c685448dc7 0x25761a485be92b7 0x1a2a442c5391109)) (q (w 0x1932345c6570766 0x1a2e34583b1077e 0x183649b85eb0c19 0x206c2d485d3030d) (w 0x168c313495f812e 0x1c8419382c709be 0x16a42e649618d56 0x17440c345cd82d2))) (q (q (w 0x10542c549638bb6 0x259e13b82f092cb 0x25a61a482c105c5 0x90a189c3131209) (w 0x7c0d8490582c2 0x784095401f836e 0x1d6c24141e383c6 0x179c30483de92d7)) (q (w 0x90400c85cc92db 0xc8427b45cd847e 0xe6a4b7c4d70b0a 0x16ea4b8c4150582) (w 0x59411f45bb8b42 0x64c16b848492e7 0x10242fe49758a76 0x7ac26f4977881a)))) (q (q (q (w 0x25ee067838c92f3 0x1ac24bec5510d75 0x10416c497f881e 0x233e16b88ce9303) (w 0xb8a4c1c4ad0b7d 0xafc2414985858a 0x262613d8808930f 0x2436232890d08c5)) (q (w 0x262e03882bb0059 0x255a4c6c2bb08d1 0xdd4455495786ea 0xa0c4b9498f87ea) (w 0x115a4c8c96312e7 0x1aaa4c9c1cf03a6 0x103c11a49958d66 0x8ac11687ec846b))) (q (q (w 0x26660a082ac932f 0x266e142815f047d 0x1e6a4cec2870b7d 0x8f4157479b858a) (w 0x26862a88568933f 0x174a4d1c2851011 0x56412249a58b52 0x26a61628804934f)) (q (w 0x26ae35585191281 0x8fa4d6c51d0d55 0x5e2114c5350452 0xf6c21649af804e) (w 0x26ce05588ee9363 0x16124dac0a912cd 0xada4dbc41109b6 0x11024dcc2770bea))))) (q (q (q (q (w 0xfdc4ddc41f075e 0xdc4209839a937b 0x8b400349bf858a 0x270e4b687129383) (w 0x27160ae820b0351 0x1f3a302c60506b5 0x10ca3e7c183059a 0x271e1a682e90606)) (q (w 0x15c02885a10bc9 0xa7441b49c98436 0x13ec0e684f69397 0x159c17f84f6939b) (w 0xa742ef45678956 0x32c12649cf853e 0x274e1fb838e93a3 0xd424eac51308e5))) (q (q (w 0x16d4056435187ba 0x7c423945b58b3a 0xecc08349d783da 0x13c06a80f293b3) (w 0x27761e4851e93b7 0xe6c4efc3270f3d 0x12cc2b449e1882a 0x6a40f3818c93c7)) (q (w 0xe40d249e5834a 0x27a6290848493cf 0x8ba4f5c1cf0351 0x594122422f8b52) (w 0xa1c4f149ed8506 0x4c00c81a893c7 0x27be2e789e48027 0x27c60ad82830489)))) (q (q (q (w 0x17b412281d3096d 0x20402544b782c2 0x156413685888097 0x83410385da93e7) (w 0xbc42ea818c840f 0x1f62106c2c1058a 0x12ec374827b134e 0x269e01989e68fb3)) (q (w 0xe7c01a802f0349 0x8c48049a7934e 0x240649182408047 0x248e163805305c9) (w 0x19f24f3c52908c5 0x118a4fac6770b22 0x16ea4fbc44f0916 0x13cc17449f9812e))) (q (q (w 0xc6c0f184ca89e7 0x22c433e431b8af6 0xc6c09549fb8c6e 0x5c424c888a8637) (w 0x5b425f84649117 0xbc17349fd8932 0x280640d891093ff 0x8fa501c0710059)) (q (w 0x123c4704a058a2e 0x9f414185de91c3 0x2826502856a940f 0x15ec03980750995) (w 0x1dc00744cb8256 0x4a408a8113038a 0x129422d40778256 0x23860b888e09417))))))) (q (q (q (q (q (q (w 0x4b439c821d0115 0x4b603881270256 0x283610f82230389 0x71203bc73900ed) (w 0x4ac0948073022a 0x7642be4a0f8e72 0x284e08981329423 0x1ed639c87b50389)) (q (w 0x284a50ac09d001d 0x13642c34a1381b6 0x64c24781b4942f 0x286e17f82e89433) (w 0x1de0c8819300ed 0x8fa50ec5010905 0x13c41544a1f83a2 0x15a40fd89cf0b0e))) (q (q (w 0xaa2510c551050a 0x11124bcc58712f2 0xaa2511c59106ba 0x136427c4a2583d2) (w 0x126425d89e6944f 0x73c0b449e790fe 0xb8a0b4c2430482 0x26040db41cf85fe)) (q (w 0x28a60b6876885ff 0x1d72515c4e30901 0xda42244a2d8286 0x10845114a2f8b22) (w 0x28ce2c8887e9463 0x71251ac4c70389 0xa3412987bd0ed2 0x94e0da81b903ea)))) (q (q (q (w 0x133251bc4070d55 0x96a51cc465062a 0x239a05fc0bf0ec2 0x239e30e85770622) (w 0x6c2129c17104a5 0x23aa51dc191043a 0x5ac0e248eb8a6e 0x1d8412a825b0462)) (q (w 0x260e2558982947b 0xbe251fc00902f9 0x4f435f43fb87f6 0x1ac032800e8d7f) (w 0x121c24c82531483 0x7143ad8a2a84a7 0x289614f8a249487 0x259a513c209144d))) (q (q (w 0x168c30a4a45858e 0x291e46f812a8c2b 0x12d2524c49b0a95 0xd8c224482d905a) (w 0x29362d489ce9497 0x293e1f483f905f1 0xb8a1acc14306b1 0x2f40964a51858e)) (q (w 0x213a096c06d0d9e 0x13f2427c8530e72 0x10c16c4a53854e 0xcfc1a181308087) (w 0x125c34b434389ce 0x58422b4a558922 0x6a42e8820694af 0x1bfc2f6420793ca))))) (q (q (q (q (w 0x11424245ed848a 0x224427181c4808b 0x1bfe26185290aba 0xf5a52cc4c30389) (w 0xa743cc411b8236 0x68252dc5890b0a 0x122c4494a5d82fe 0x297e2d48a069127)) (q (w 0x15da51ac55d1469 0x2432202c4c5080a 0x1862262c5770a52 0xdc4fc490d853e) (w 0x298e02780f494c3 0x1872532c14107fd 0x28d42be4a678622 0x15da51ac7390af2))) (q (q (w 0x28443b44a6794ce 0x76423444c7898e 0x28462c184fa8ed3 0x28d2534c209140d) (w 0x56c11f4a6b87fa 0x29be0ad85de94db 0x24f24c7c3af131d 0x52c4de493d8b22)) (q (w 0x20560e68814937b 0x1bfa129c25d04a5 0x51c099425d8922 0x836163820c8267) (w 0x213a096c1490259 0x2443946ff8926 0x14cc1c684610e96 0x100c12a852d0af6)))) (q (q (q (w 0x1d2e14a80cd04b6 0x153422e88ab0579 0xeec2928387062a 0x1e2429083f50aee) (w 0x1f84378484f8b1e 0x2c60588a128de3 0x2962084c5370211 0x1ce42bc857d0aba)) (q (w 0x284e02d80f68fc3 0x4243384a59827a 0x74c27c4a718cde 0x29d60af824294e7) (w 0x111253bc0670209 0xd7c2224a798296 0x293c36187a086bf 0xd8c36143f987f2))) (q (q (w 0xfe43d0c4490886 0x230e2c688c287f3 0x110a357c2a30d5d 0x224a1f4c3e90836) (w 0x12e2487c44f121e 0x293e2c884bb07fa 0x138c483898112d5 0x27143a941c38386)) (q (w 0x17b60b085ec920f 0x26624b5c22d0485 0x9f4141883d139e 0x13c02a85a894f7) (w 0x25ac38580f714f6 0xab253dc14102c2 0xde43444a7d939e 0x9140b386168d13)))))) (q (q (q (q (q (w 0xaac14f8a7f93da 0x2a0e06a839c9503 0xbe2542c58f0d91 0x112449a830f07d2) (w 0x6321f4c3f50276 0x243c47d4a878062 0x1fe247dc48b0976 0x1fe644e821506a6)) (q (w 0x143a3bac0b90ee9 0x9c1c74a8989c6 0x29f641e8a7c9517 0xd2417085611141) (w 0x24e42184a8d80ae 0x2a3e1ff865a9273 0x2a46103822b0485 0x16ea547c141151d))) (q (q (w 0x2a3c3254a93934e 0xaac53482ac951f 0x32c0954a69939e 0x17c32d4a9580e2) (w 0x281c0af85a8952f 0x19f40f28a910c32 0x17b433c88fb14d6 0x19ac4f883f508da)) (q (w 0xc0416d4a998cb6 0x6341548a2703de 0x16a431185cf139e 0x69c0af889f0b42) (w 0x2a644fa82151522 0x27c454b80f301a6 0x196c335867713b6 0x2420afc46d151e)))) (q (q (q (w 0x21409b89db8666 0x57e0af864a951f 0x6c400f81dd02f9 0x144412e8578803f) (w 0x18dc1a383d9044e 0x12544348431085e 0x29fc33c417d8282 0x12e43f084bb03ca)) (q (w 0x19ac3aa867d0806 0x1d5433e817d04f6 0x50407880d5081e 0x7761048a7e82fb) (w 0x163412ec40f0ee1 0x57c33f867702fa 0x14461a784f682fb 0x24c23b8c0570ed9))) (q (q (w 0x20a4095857b004a 0x961fa814b0196 0x19fc29b84951509 0x273a0bec15f02fa) (w 0x5cc3bb4a918422 0xc140ff4a97889e 0x1dac50b845908ae 0x115e28b851b0472)) (q (w 0x289c4b281df0fdd 0x227c2d185db09b2 0x27b413e845711de 0xaa23f7c0d501a6) (w 0x77606a87ef03ba 0x914121822b08ad 0x89c1b48a8888af 0xb8a3f7c5910fc2))))) (q (q (q (q (w 0xf14206889f1096 0x281c53f43998732 0x82426c81f29097 0x16c40c5807d1096) (w 0x1f62d485a30ba6 0xa9c1f6892509f9 0xe7c12082bf05c2 0x14403e8373045a)) (q (w 0x115c07880f3002a 0xa8c53f401583ba 0x11b400a418b853e 0x5619789ed14b2) (w 0x7ce1558a91055d 0x144222bc3710fe1 0x129e0ef82f1094e 0x59c47782b50ddd))) (q (q (w 0x185c26c84a68a23 0x914116816504ee 0x25342fe45b18482 0x1fc61ce878306e2) (w 0x3a477c30d0579 0x64c03b80950196 0x1440c5801500fa 0x66c23680f101e6)) (q (w 0x54419786790a22 0x123c1fa8a590c6e 0x772492c4930cfa 0x249406980d5149a) (w 0x27b428884930cfa 0x1c8a492c48f0cf2 0x1f8c1a980f10732 0x19f449286770282)))) (q (q (q (w 0x123c33c85110926 0x254012800e8733 0x5403e827b0326 0x144197818b0b62) (w 0x3cc0cd846d00ae 0x18dc3f786790cfa 0xe641fa80f1027a 0x8b450b8a5e802b)) (q (w 0x91412182a30a2e 0x3c05c87b480fb 0x1f40ac8a3b1432 0x542278a29152e) (w 0x1fbc33e805700a2 0x4ec09e804d0c6e 0xfd41cc80f101e6 0x106c49e82f8802b))) (q (q (w 0x19f44fd8a31044e 0x16a40a889cf03ba 0xfd452c85110c6e 0x1f64f680d501a6) (w 0x19e204ac01708b1 0x13a417f407d80fa 0x77624084850686 0x7fc1f2810f08ad)) (q (w 0xd3c2e386030bf2 0x128c51384fd140e 0xa0c13e82a70af6 0x1b1a121c56304f6) (w 0x28ec0da87b500c6 0x1484121824502b2 0x6d633e839103ba 0x6d40c986c700ed))))))))) (q (q (q (q (q (q (q (q (w 0x7cc0dd8a068327 0x7762d481b594d2 0x5440c980f700ae 0x10a452c832f0c6e) (w 0x28a406a80d301a2 0xfd403e8a97089e 0x293c33e8399002a 0x19ac1cc801500fa)) (q (w 0x10c43718a8c802b 0x19dc0a080f7081e 0x5f429e8269002a 0x8ac120401582be) (w 0x5600a864a80fb 0x2a120afc7a70735 0x71c157417d8a6e 0x1cda0c9c283048a))) (q (q (w 0x1642d142ff86a6 0xaa407784f28733 0x128c22d823d0556 0xdb222bc2b10f62) (w 0x9ce186833104e6 0x52c3ad844507da 0xe342c38457052e 0x14ac2a7855d0ab6)) (q (w 0x11121f6c3f5014e 0x187413d83110f02 0xfd41f685790aee 0xcb425343ed88a2) (w 0xc4453c4457882a 0x115a253c5770c3a 0xfb414f8583053a 0xb1c2d043ed880e)))) (q (q (q (w 0x4f410d82e70bca 0x2ac15582a901de 0xacc52844578152 0xa744e785bf0b52) (w 0x1ce41a381e508ae 0x52c43c844504f6 0x2ac053897307da 0x104c203819b0152)) (q (w 0xfb622883f5082a 0x1f8222bc4e70911 0x260424144e98322 0x288c28385010366) (w 0x24f2279c493088a 0x120427082f9141a 0x1484294855d0ab6 0x52c27945018926))) (q (q (w 0x15dc13d823f02b2 0xfb427485010af2 0xfb61fa84070722 0xfd4053852b0f65) (w 0xbe419a84888a0f 0xa5c18682730eb6 0x129a139c879088a 0x11441fa84070a0e)) (q (w 0x13cc51f82d88a0f 0x124c2228a1d1446 0x15dc0f0814b05b3 0x141c27485010af2) (w 0xe441f6851b0476 0xfb622883f5080e 0x14ac2ad82730719 0x21e4533828f0a52))))) (q (q (q (q (w 0x9ce0a583f5088a 0xae4242833105f1 0x15742ad838d0eb6 0x123c22785210a56) (w 0x9a402081b689e7 0x134410184831212 0x1d6c33e84f709fa 0x15e42bb84a3051e)) (q (w 0x131c222834709e6 0x13ce24783f5089e 0x1214240833b05f1 0x156c1c6875b0572) (w 0x113c290852b0aba 0x52c2794485891e 0x293c33c44f38cf2 0x101c00a80a709e6))) (q (q (w 0x18a21f6c01507da 0xfb433b45078806 0x129c290827287db 0xdc40af427387ea) (w 0xbec2c288a109a2 0x19f421082f9065e 0x1484294854f0ab6 0x3ac2d481f282bf)) (q (w 0xdbc33e839d01aa 0x15dc30e8315071a 0xa5c147875b02be 0x9cc21b887904f6) (w 0x18b41fa80a90156 0x7ce228815f814e 0x13cc24284050d85 0x123c1fa844f098e)))) (q (q (q (w 0x5405381f302be 0x7ce1fa848482bf 0x52c51886c105b1 0x15dc2608579052e) (w 0x293c1c883f50a02 0x19dc1fa815f09d2 0x52c43c415f87da 0x183c32d427387ea)) (q (w 0xac433c827304f6 0x129c139c52b071a 0x210432d42d987ea 0x52c222834707db) (w 0xfd4295838d0562 0x176c0f28738886f 0x8ec0ad851f0ab2 0x168c2e7844d13ca))) (q (q (w 0x17c16385a10b52 0x11b41b7865b0e92 0x129e22880a90156 0x129c1c682b107d9) (w 0xd1c05384370af2 0xfd4203814b088a 0xb6620380a705b2 0xbe21f6c1511161)) (q (w 0x58430d44378ab6 0x128c33c865b094f 0x10dc2bc857704f6 0xfd40a589551462) (w 0x13ce10981a8898f 0x131e1fa88fb098d 0xb6600a840705b2 0x81a139c3f504e5)))))) (q (q (q (q (q (w 0x35407685b702c2 0xdbc1ce867d0cf2 0x15dc30e8315071a 0xfd4236865b04e6) (w 0x156453e4207814e 0x8ec0ad80eb0a3e 0x11341b789e5073a 0x16842d4838d0b9e)) (q (w 0x251442082c70562 0x2ac053846d00be 0x196c22283470152 0x9ce22883f50296) (w 0xbe2226c2b905f1 0x11341c6852b080a 0x9cc1fa84210836 0x183a103c207014e))) (q (q (w 0x14ac1c686790562 0x130437e857704f6 0x108420d865b05f2 0x5405384c707ea) (w 0xb6410383f511f6 0x13c0ee4207802a 0x13e05480ab01de 0x57e0af82070ced)) (q (w 0x13a425d821f003d 0x9a420184b90fc2 0x7e0af825d0926 0x19e2103c1410555) (w 0xac425184bb0c16 0x196c1e0838f0d9a 0x97421483910806 0x57c00a80a7003e)))) (q (q (q (w 0x10f438482e8803f 0x3ac0ee415f868e 0x97605480ab01aa 0xba417382b31489) (w 0x3d402885a884e7 0xaf449842d9836a 0x4ac03c8953087b 0x1ce43da80251052)) (q (w 0xb1c01d40258296 0x175413b807f0312 0x9cc1a782f10b66 0x66c0f2878f0c7a) (w 0x2ac12e82d88077 0xc9c40740798152 0x1fe1d0891f0f06 0x3c03a837912a1))) (q (q (w 0x8740318069011e 0x57c31b803b0106 0x1e401280ef027a 0xfd405480ab014e) (w 0x1054209814b04ba 0xafc1a240258cfa 0x4d417c839f0402 0x8fc08981190a3a)) (q (w 0x23c0ac800f00ea 0x1e3c10e8a3b00c6 0x90c0af86370106 0x2a405380ef027a) (w 0x1054203814b07ea 0x28a40f987b505b2 0x94227848f152e 0x2a405580a708da))))) (q (q (q (q (w 0x52c33e825d07ea 0x19e42478482804b 0x247c3f882bf09a2 0x1dc012832f0742) (w 0x9a433e825d0296 0x166c1fa80ab014e 0x13e2012c015003e 0x248c2c181ff060a)) (q (w 0x273c2ed85a90f06 0x56c154829f053a 0x85402781a9047a 0x2ac33e865b04ba) (w 0x9601280150152 0x27d201dc16113c9 0x9600f802509da 0x120439c84ff0af5))) (q (q (w 0x13e295852f1456 0x13c31b814900ed 0xf0437a88690a4a 0x13e20184930852) (w 0x77c381829f12c1 0xd24450837100f3 0xdbc03c87fa811f 0xe441e083890692)) (q (w 0x10a405480ab014e 0x103c37188190862 0x13b42b184030282 0x23a03cc4290b36) (w 0x1e4012408f881e 0x27ba00fc015003e 0x17bc15b40258b42 0x46606a8a6280f3)))) (q (q (q (w 0x19aa09ac0d510e1 0x7c4359401f803e 0x57e03f891f073a 0x100c2ad83770ec5) (w 0x12540be86768313 0x50416381dc82fb 0x103c1d0867d03bb 0x97433e417d82fa)) (q (w 0x5405480ab02fa 0x243a2417d803e 0x1dcc1b28331057a 0x87c51584c10976) (w 0x12e437f84e30013 0x5f42c684e90fc2 0x5429b80a70806 0x18b20bec01f092a))) (q (q (w 0x7ce2c783bb118a 0x19da121c99f0351 0x7c00a80a703e6 0x9a6158888284bb) (w 0x974084c2650211 0x199212ec17d003e 0x50409041dd83ba 0xe8405480ab03ba)) (q (w 0x3ac3924121881e 0x271c047843083bb 0x23e05580a9081e 0x48407580ed03ba) (w 0x48612e817d002a 0x4820eec05f011d 0x4260be801f0212 0x12e437f81910011))))))) (q (q (q (q (q (q (w 0x1f8427184910a6e 0x26132858d0806 0x4861dd88c303e5 0x29c09087570cd9) (w 0x7ce15885a482fb 0x11b453880a70011 0x7c00a817d0ce2 0xa7441e40098212)) (q (w 0x10f200ac2af0556 0x4ac54a84cb00ea 0x854121401f8806 0x11fa084c05f0282) (w 0xe320bec489035e 0x6be186831111c6 0xe72004c0090c95 0xe6a121c41306e2))) (q (q (w 0x104c1b8815f14c2 0x9ce0a48a0e84bb 0x1d0a16cc51d047d 0xb1c02983a1006a) (w 0x27e41b9839c858f 0x103c16383118b6a 0xaa2193c2150026 0x221b2c9f1121a)) (q (w 0x153c480443d8182 0x1b5a263c5890ed6 0x1b5a265c3bd00d6 0xde4265800f00ca) (w 0x10f400483bd0fa6 0x241de88f904ce 0xcd40be8266887b 0x3c01082f9021a)))) (q (q (q (w 0x101c15f8441061a 0xfd40a7839d073e 0xdbc292887d01a2 0x1f4c1bb83790a5e) (w 0x37c00483bd0182 0x5f633b843d0012 0xbe2186c27b0c1d 0xef41fc433586c6)) (q (w 0x10f60a7839f8b22 0x15dc34784a3094d 0x29c3ee44cb90fe 0x259a274c5ed0c1e) (w 0xacc12e8971134e 0x91428e822d0036 0x9760b087190c1e 0x58430789330489))) (q (q (w 0x1406196880c89f3 0x23fa2d8c4bb1125 0xc3c29585b3857a 0x404246844911ce) (w 0x2a141fa858f018a 0x230c29b8121109e 0x5f433b8101877e 0x100c43c417d8012)) (q (w 0x14a422b45b58182 0x299c42a86ed0a42 0x1e3c10e8083035e 0x18dc3ad806d04e6) (w 0x16d414782970cb6 0x166c1ac80c10806 0xa3e33e840f0852 0xdac42a84e70905))))) (q (q (q (q (w 0x1b4139878f035e 0x196c31b848f00ee 0x10a41ac80c10806 0x166c147867d081e) (w 0x122c48741af8852 0x14641cd428f8976 0xdae1aa863e86b3 0x115e1b785190f65)) (q (w 0x2a3c09783d5026d 0x16c32143d58106 0x22ac43983868b6b 0xe0c23145c78aee) (w 0x171a2f7c4bb1136 0x14fe29085250a7e 0x21fc4f3855b0899 0x11342ad887e8b8f))) (q (q (w 0x227444c84e10706 0x132a1c1c8c30976 0x182a265c4e90a56 0x14ac251838d0562) (w 0x9ec2bc857d0c37 0x132e2f680a70996 0x14ac28d891d10f5 0x5841fa84e90e32)) (q (w 0x1ec430d85788c3b 0x17b4053861d04f6 0x29c3ec461b87ea 0x26bc1c6461d871a) (w 0x23c40e2462988d2 0x14a42ae8a29141a 0xbe231ec4990976 0x18fe17a86cd0982)))) (q (q (q (w 0x156c1bb841b0ec5 0x22ac2d946c187ea 0x18f42e345b387ea 0x65416a84888b8f) (w 0x14ac2d9419589ce 0x139e29588fe8913 0x18f63d8857910e6 0x992361c24f019e)) (q (w 0x21f236bc84f087a 0x9a61fa86cd04d2 0x130428288d305f1 0x1ec217ac2f507ea) (w 0xfe413482f5023e 0xfd429f85450896 0x198a134c3bb109e 0xeec46182690c36))) (q (q (w 0xd7451b843e84d3 0xfd445d863f06de 0xd7446942f58776 0x10fe1fa86c287f3) (w 0xfa402f880b05e9 0x151452a843d0ca2 0xeec42783f50a7e 0xc3c24442f58cc2)) (q (w 0x2a121f4c3f514ce 0x235445d45058a42 0x139a31fc3bb07ea 0xfd43d8857908ba) (w 0xeec1fa85790a0a 0xacc4c9881088bb 0x5842a38719103e 0x1bc433644e78896)))))) (q (q (q (q (q (w 0x1b0e0be86908a0b 0x14741b884db09cd 0x2642273c6ab1286 0x1374366c82b0a3a) (w 0x1f444a186b50d56 0x158c20784e70b6e 0x16ac50344e789da 0x77212ec25d01ae)) (q (w 0xe7404b825d0282 0x29c0f28457134e 0x13b420185ed0fc2 0x139c32d8161081e) (w 0x197c20184ca83bb 0xab20eec67903ba 0x1bc43354205840a 0x13ca0eec1dd04bb))) (q (q (w 0x29c49844cb80ba 0x207a273c5ed0aee 0xabc53f88150476 0x4e00983108477) (w 0x812279c0551389 0x67416c4205853e 0x14320cec79b0d56 0x10c415783470406)) (q (w 0x18cc367813685b3 0x4de19b833306c2 0x143451a82210c6d 0x4ec0a08143026e) (w 0x161414d84d105b2 0xaec226840f0b12 0x153c29584bb0c3a 0x1ba413d887f0ab6)))) (q (q (q (w 0x77420186f10cd6 0xb6611081c4826f 0x2140a6809103ae 0x17c02e864f0c76) (w 0xb8c1728347009a 0x1874158844d058a 0x197c11b828f0d22 0x156c2ae852b026e)) (q (w 0x4dc28281dd10fe 0x100c37441378806 0x2a4a09bc1dd026e 0x8b436280eb0036) (w 0x58438c82450a3a 0x128c17f41d78c1e 0x1aaa0eec4030afa 0x22147c7910a2a))) (q (q (w 0x211c2bc42ff8de2 0x141609b867c866f 0xa3c331450d8e4a 0x14f4323840f035e) (w 0xb1c19383648abb 0x5042ae840f042a 0x141409b850d0276 0xb1e378866b04f6)) (q (w 0xb1c28281dd0cb5 0xb1e063838c83bb 0x1f2425184a10989 0x20ca193c53d08da) (w 0xd9627484a70a56 0x1a3c0be83270d21 0x1bc414b866d06ca 0x4dc349821504f6))))) (q (q (q (q (w 0xa5e20181dd0cbe 0x85425187c90d85 0x77411b865f0d26 0x1bc42be866d026e) (w 0x4de14b81dd0806 0x1d4c0b286ef12e5 0x18408141dd85ba 0xc6e201831a852f)) (q (w 0x1db2193c055113d 0xb2c368405580aa 0x1704409845a86cb 0x129e45082b502c6) (w 0x1ccc0d480310025 0x1f6a009c161096e 0x30433582950806 0x4ec2db883d0026))) (q (q (w 0x179c2fc842f0c3e 0x3a432d85630ff6 0x175454344b789da 0x5744e2862b0346) (w 0x8ba262c75309be 0x147c0d1809902c6 0x75c262844b08de 0xe6c01b82a50546)) (q (w 0x241a04cc29f073a 0x10c40ebc6ab05c2 0x155c38181df0132 0x12dc1b8839b0b6e) (w 0x1d4a117c4ed0cb6 0x12de0ae85130896 0xc1c413830308aa 0x115425b845a898b)))) (q (q (q (w 0x1314216830105fa 0x8be276865b045e 0x116e16080c11289 0x116a25bc2950fb5) (w 0x116e117842d07b2 0xc7c19186db0e41 0x14f42cd822f08b6 0x8be2078429026e)) (q (w 0x4c32480cd096d 0x16dc201813b107a 0x1fec2fc861f085e 0x196c2b184a70bce) (w 0x262009c4ed045e 0xf242c285890b6e 0x116e1b88431085a 0x116c1b881d70735))) (q (q (w 0x10bc1e4865b09da 0x2640ef41d78026 0x75c2db85570e06 0x13b432d801306e2) (w 0x1f9a04cc9390027 0x75e20180cd052a 0x2432984db06c9 0x26409d814103ae)) (q (w 0x4e117853d0026 0x192418082fd0c15 0x50426281d7085a 0x4c17586e30276) (w 0x13b4117865b0a7a 0x4dc29e859b081e 0x24e2009c6790852 0x54c18d4099881e)))))))) (q (q (q (q (q (q (q (w 0x7c426f41d78182 0x1454359822f8b0a 0x11ac22784a086cb 0xac4251815908d2) (w 0x1743e384fd0352 0xe5c03f405d842e 0xba44a28059058a 0x1acc28a858503e2)) (q (w 0x1fe1b7838d0562 0xb141b788a305c9 0x28041d042178d56 0x116e35582c50a32) (w 0x1d4c10589eb055d 0xe6c35582e10cb6 0xd2430683710792 0x10c421786e30ac6))) (q (q (w 0x13b42cd446b881e 0x4dc29e846b0943 0x14c2ce446b8852 0xe6c173801706e6) (w 0xf8c16089690c12 0x30403f40538ff6 0x1ab414a826680ff 0x96433543e38976)) (q (w 0x7544f88159094f 0x1d4c15282a30622 0x14b42a785710b12 0xe74068810307c6) (w 0x13402c80c100fe 0x248c17182e9058a 0xbac18383090606 0x14f42b1842d00a6)))) (q (q (q (w 0x196c23581410276 0x14e21481370026 0xdac13981e50419 0x69c0d481591126) (w 0xb1417085b7107a 0x166060834d0976 0xac4491839905c9 0xe6c1b78373071a)) (q (w 0x17e42fe80c100b2 0x196c0298349069a 0x224c33d40538026 0x17540c681a302b2) (w 0xa7c15284df0c56 0xbbc25d85890b0a 0xe6c1ce80370d56 0x4c029855706e2))) (q (q (w 0x166c201865b08d6 0x14e21481370a7a 0x10a409b853d0941 0x654329405380a6) (w 0x14bc1bb82f90d56 0xe2415c852506de 0x27440078273071e 0x67202cc7750806)) (q (w 0x194c10b84c70546 0x29c06680090c92 0x14f41c883c100b2 0x100c0a186330852) (w 0x191c2cd84bb0282 0x10a409b853d00a6 0x103c23581410026 0x14e26981de8027))))) (q (q (q (q (w 0xd1c28189871289 0x174c2d580d680b3 0x116c35a803506e6 0x24da03fc79b0d56) (w 0x116c1b885cf0bfe 0x7741cd41378d56 0x4dc1b885570cf2 0x10c421786e30c1a)) (q (w 0x636276819b1272 0xdc42e889b70bf9 0x676355845b0a2a 0x59428d882313f1) (w 0x1d4c01b897313da 0xdc42ab839d0736 0x1624408875e83ab 0x35c04b818b13da))) (q (q (w 0xe741cd803705ba 0x16f4216862506ca 0x7542f587fb0bd2 0xdcc01785ba81af) (w 0x25c41d082e7056a 0x35c1a482c112d2 0x13b40cd819d0cf2 0x59441740d7831a)) (q (w 0xb1433c882708aa 0x10b4183830305c6 0x3a406b82eb069a 0x1b9445e40d789da) (w 0x3440c6c66b0c6e 0xd543068371073a 0x24e4218842f0dc6 0x1b3c008815e83ab)))) (q (q (q (w 0x1fc276818d01a2 0x158c06b81d50286 0x4607480130336 0x5343c780c104e5) (w 0x1c8c1aa864100da 0x10c41a380110026 0x18da03fc42f07b2 0x37c09940d782a6)) (q (w 0x1c408e80b1001e 0x874376808b0666 0x9cc00f878f0106 0x100c060864100da) (w 0x7e09d84290286 0x66c29e81af0cf5 0x4ec4a282c50026 0x3041a9842d07b2))) (q (q (w 0x1fc0088013003e 0xa0c3a8850a8023 0xf240ef875309a2 0xd2409b866b0ff6) (w 0x10c421786e3068e 0x12ec24c819b0ac6 0x251200fc4ed04a6 0x1c6162819d069a)) (q (w 0x12e40c880590f1d 0x18dc33d806d04e6 0x30403880c10806 0x12ec24c819b0806) (w 0x4c00f813b0286 0x8041ea401f8022 0x9cc0968483043a 0x18dc247807700da)))))) (q (q (q (q (q (w 0xafc16280c10cf6 0x10b41ec80c1128a 0x4ec0a1867d06a6 0x10a41c8801f0ede) (w 0xada008c0110026 0x7e17382e3002e 0x16600f85f112ed 0x9da008c40f0021)) (q (w 0x11c2038c0ab0152 0x192a03bc5190726 0x1b8c0ce407f8022 0x1db40b380948117) (w 0x66c09b842e812b 0x2c62b184310026 0x10c4546808f01ed 0x2c433787570dc6))) (q (q (w 0x103c008800900fe 0x2c620780b0811f 0x19f437880cd009d 0x44009853d0722) (w 0x1fc058867b011e 0x13b42cd86f08023 0x23c214853d0022 0x4603f8141081e)) (q (w 0x19ac32d861b0cf1 0x4e00886770b22 0x1bc2027c0110ced 0x4c027807f8b22) (w 0x23e518844c8027 0x10f430e81f30c95 0x196c33d866b058a 0x12ec43d852b0b22)))) (q (q (q (w 0x2c602783f50026 0x2c208ec2c50b49 0x4c02785910e76 0x2c63b486288027) (w 0x4ce33e89a90cf1 0xc042f441378026 0x8442e787c909f6 0xa7414f8963030e)) (q (w 0x77c28980350d76 0x134c4a0878d08ee 0x59e1628665065e 0xd3c0c1801d1371) (w 0x4743a486d50352 0x636162892d00be 0x17240e98145055d 0x239418082f10fee))) (q (q (w 0x1f240c6821903be 0x19f410a832f09a6 0x1144008856302ce 0x4e33d8013026e) (w 0x194209bc0c10711 0x160c35a41458182 0x8b42d041679286 0x16040c3851f0b9e)) (q (w 0x28040b3418d93ae 0x192a0cec44b058a 0x6be099804f087a 0x161416685171321) (w 0xa7c14e87970da2 0xe84366839a83ab 0x2ac4f641dd88de 0x1dc166818d12c6))))) (q (q (q (q (w 0x112c2c187970da2 0x1cc203bc29f053a 0x13744b9882b01a6 0x162c2db876b06fe) (w 0x29320c6c76b1366 0xe74362837312e6 0x207c182823a83e7 0x212c0b280eb08b2)) (q (w 0x16a428f89cf140e 0xb340f980d3072e 0x7542bf81dd08ea 0x34e14f829d0896) (w 0x404a80ab0315 0x13b4225807701a6 0x29644af80f480ef 0x3c204ac13d00b6))) (q (q (w 0x8e411e851f072a 0x9f42bc86310a9e 0xab4155881d04f6 0x62417c40d38896) (w 0x4ec511844506c6 0x101c20a841301a6 0x1dc2c883f5031a 0x20ac4d240778ac6)) (q (w 0x34e4968167033a 0xb1406980571091 0x6c17240d38336 0x18d402d8a59012a) (w 0x1f4426e840707da 0x112c35e8943132a 0x34c1fa85910de2 0x6bc027819b00ee)))) (q (q (q (w 0xe8200dc6790026 0x252203bc0d5059a 0x6c099409586e6 0xfd42e38a328037) (w 0x12bc3e440d38b22 0x258c2e782110bd2 0x1e3423b8035030e 0x134c0ef82c5065e)) (q (w 0x144c35d829f053a 0x66c33e84d31282 0x4c00d804f01a6 0x14ac18b40138cf6) (w 0x1d2a00dc14b0636 0x4a099c53d04d6 0x962008c01102fa 0x420b2c57b0fd2))) (q (q (w 0x15ea03fc04f00fe 0x6a0b2c165062a 0x44027829507ea 0x6e00880cd00fe) (w 0x15ec03fc46104b1 0x3c0ca828c82cf 0xddc15d844d02ce 0x1494295853306f2)) (q (w 0xef406386d310fa 0x6c09983f5089e 0x4ce02780110026 0x6ca0bec1771319) (w 0x7143db86b903ee 0xa540b341898eb6 0x8c40c4800e82cf 0x59a0c4c5270466))))))) (q (q (q (q (q (q (w 0x62402783f5090a 0x28a4008817111c2 0x113c099848f152e 0x4406680130036) (w 0x11f414786648023 0x4e1c8865f0cc6 0xac4251840309cd 0x112c22c881f0037)) (q (w 0x115c390404f82c2 0x58416284030182 0x1a6c33386a10ce6 0x6a099c0110d2a) (w 0x19f422c881f0b1a 0x112c0b0840f051e 0x19ec335865b0cf2 0xa3a00dc1330cee))) (q (q (w 0x59e33e8133881e 0x62610d85a70bc5 0x191c23e81410115 0x1942045c3910cc6) (w 0x15842fe404f809e 0x10c42d18349069a 0x103c05480ab0306 0xb1433c8a650fa2)) (q (w 0xea027c04f0282 0x57c06a85a90ba6 0x103c02f80a90156 0x13c34b865314ca) (w 0x195201dc4ed0116 0x42453d404f8266 0x1a5c329808b8d3e 0x19dc01d801302ce)))) (q (q (q (w 0x1634027403b8036 0x163433f404f8cae 0x273a084c01101ab 0x2ac4ca85a9138a) (w 0x60c532840f0152 0x1d1c34c805f0fa2 0xb1402781090026 0x4e01d801b0022)) (q (w 0x198c329858d0115 0x4400986a10d2e 0x19ac33b803b0036 0x6e4d486a48027) (w 0x13e2c7803b8d36 0xeec427853f0a89 0x199c13486608117 0x1a6a084c5910022))) (q (q (w 0x57e2c880110c36 0x57c2c8861b05e9 0xea084c0130212 0x13c1fa808b0022) (w 0x4c0088109093e 0x2a14134849e8077 0x1a5c2c7884f0a7e 0xfd4008803b0d42)) (q (w 0x1b5c24f403b8026 0x163c427853f150a 0x4c1fa803b0ce6 0x354009c6f10022) (w 0x26a4349403b8022 0x19ec01d81670d1e 0x1a6c00d86a08077 0xec009858f0b22))))) (q (q (q (q (w 0x4433f40138022 0x12443bc82fe8037 0x6c01dc5370b1a 0xbfc009404f8026) (w 0xefc06085068117 0x22e027801b0116 0xe3c295853302c9 0x1d2c14a85431002)) (q (w 0x2406ac403019a 0x1cbc08341098026 0xd4c207891b01a2 0x224426888e482bf) (w 0xdbc1a9815f0a82 0xc340eb415f8a5e 0x1a6433882490c82 0x236429580d502be))) (q (q (w 0x304201838f0562 0x4c32d840f077e 0x22c02786770212 0x404004401b8036) (w 0xeec4278121087e 0x19fc00d80130b1e 0xebc1d140138022 0x13843ea401b86ea)) (q (w 0x22e2c68382809f 0x22a2080c4a30525 0x1102084c0e1083e 0xd62090c421116a) (w 0xa4a0afc8750642 0x149c13c41658aa2 0x15c4e0418b8a42 0x3c407b8241005e)))) (q (q (q (w 0x6761058864831b 0x9fc0ff41af8282 0xa2453641d5850e 0x5dc3df877683af) (w 0x7ce1ed82f083bb 0x3d4018803308e9 0x33445240319056 0x1761ab805c83ef)) (q (w 0x11e2100c48d08cd 0x133c285420d827a 0x207c0e681a2842f 0xfdc1c3415d82ba) (w 0x73e18181ce8433 0x8e625284f5003d 0x105a11dc30712d9 0x22fc15e423d8b3e))) (q (q (w 0x9a61ed886284a7 0xfa4224811f0c79 0x7da13cc3f50c5a 0x104c54141f787ee) (w 0x2a41ef85a906e2 0x1b62146c6030156 0xebc13c42a58a76 0xedc070870084f3)) (q (w 0x6e20f801a859b 0xe1a16ec3b10715 0xeec10c42eb875e 0xbbe1ec87e28433) (w 0xbd61a984090859 0x168217fc3bd13a5 0x117c1c543098152 0xc4612d830d917e)))))) (q (q (q (q (q (w 0x11e218dc71f0e31 0x18fc31643338286 0x94c3dc43498776 0xf742194253877e) (w 0xb440274359869a 0xd8e05383fe809f 0xe821b2c02b1515 0xdd416e436b881a)) (q (w 0xac01382dc86df 0xce4226402786ea 0xdd443383a9079e 0xcfc1d142dd8a76) (w 0x3d219cc53b08fe 0x65a19fc051006a 0xfcc5254045808a 0x74c0e682ae832f))) (q (q (w 0x7f61bc81fc83a7 0x9d609382750255 0x8021bcc2fd056d 0xee414c4201889e) (w 0xdfe1f783888533 0x12a17fc0c105fd 0x20421383d503ea 0x7240e3824483eb)) (q (w 0xe2401087848707 0xfdc17f8889021a 0xae4463439382aa 0x299c1878436872b) (w 0x13aa187c449126a 0x38413243979072 0xcd61ae83348733 0x9e62c7898f04f1)))) (q (q (q (w 0xcd21aec41f0885 0xcd622184490832 0xf9c19a844707f5 0x207a19ac3af066a) (w 0xe7625487c9038e 0x1cfa1d1c35309ed 0x12623f84810092 0x27c1d383d30a69)) (q (w 0x28429a409d813a 0xe241c583d105ba 0x113c29d8375013a 0x13e29d804e813b) (w 0x28622684bd13ed 0xb7602b80510b45 0x14e41dc80e111ed 0x14e41d888c88753))) (q (q (w 0x7e2f8801e876f 0xe9607088030749 0x1622027c48b009d 0xcc167422f845e) (w 0x22da167c2e305d2 0x3143d443c985ae 0xac448a800e87a3 0xf415f82e507a2)) (q (w 0xecc1ba8803074a 0x178201ec401009a 0xf61d9803d0182 0x38401e80c10de5) (w 0x32c363403d8766 0x233450a88a8874b 0xf8e15c880287a7 0x26721f4c0e70791))))) (q (q (q (q (w 0x16243cf81f113e6 0x72415643ed8aa2 0xfee15d883087e7 0xec445583d310bd) (w 0x39c16943d386ea 0x2074018873081cf 0x98c32c42d38896 0x2ac18444378cd2)) (q (w 0x57e18f815e8613 0x70c1798331042d 0x14c4437821f10a6 0x97c24e87871122) (w 0xbb41f041c38a6e 0x2ec12c421787ca 0xb6064802c8177 0x80212cc44d08c5))) (q (q (w 0x113c22682590992 0xf1439442ed891a 0x161c0f584f10656 0xa4c18382a90b12) (w 0xc7e14287130aa2 0x15a44bc83070e4d 0x15ac1e285510e26 0x1f5c358832b0aa2)) (q (w 0xa5e06f82968657 0x10bc21883db12b9 0xad417143318dc6 0x17e41978323096a) (w 0x1f0c1808926856b 0x27fc2d143e1839e 0xdcc2df82b50646 0x1e7c1d0839b06e2)))) (q (q (q (w 0xcb42ed81ff0c46 0x7c43cf42b58bbe 0x123c54b43a18d62 0xa6629c829887cb) (w 0x18fa1d4c4230751 0x163c22e443f8b1e 0x33e06781dc8887 0x262a0eec58f0691)) (q (w 0xb4419c43498196 0x31e06382528673 0x25aa129c2c106d5 0x66c02e436b8152) (w 0x9d40ec812a80bb 0x78c13a40238046 0x106c53c41e391be 0xf142b5427587d6))) (q (q (w 0x16443d843c58aa6 0x2e605c88dc888b 0x277a223c4970769 0xc843cf4325864a) (w 0x7c423b43218646 0xde417241ed83da 0x9842a441f185ce 0xc8e20d87a284c3)) (w 0xf5a1bcc2b10a8d 0x1d9a08bc11707d6 0x31e3d580c70a66 0xf5e1bb83e70da5)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,387322213545590788),(4,1139537711398584407),(5,125358822563987),(6,9187514495383337353363),(8,16979533911),(9,139103523110999),(10,222105375678496),(13,135255031472326),(15,1787984033016807494),(17,76170444013854373186896020),(18,30829121195326570865147908),(19,136903627415685),(20,7969880750134456926341),(22,7231938918596048126085),(24,3800484196624749502471),(29,1139547611097522263),(30,1761433),(33,117661570228367),(34,74357498236005667501834391),(35,9076798003793396162695),(36,74357719601440902302081201),(37,7305658333200229924999),(39,1085494519158989007),(41,62129319927895),(42,238713322386694149),(44,30226724586605827746005062),(46,9150666050372171538449),(56,1842001386330562566),(59,463922444504342535),(60,1747451636101980164),(61,108313439240333),(62,32989308690452),(63,71637304308265030409142420),(69,9335174030110903541857),(70,1121523314164293729),(71,626470506108656417142776307872),(73,8892253978219376681096),(74,51682885181459),(76,53332153065504),(78,69823915677937673893470340),(80,8892371100950639263949),(81,563000534983155732),(82,14429888659),(87,8412530502476195242009),(88,4787215711312213245700122248380584),(92,14765719699),(93,846776247694688403),(95,828761848916770969),(97,65288783476258500376731781),(99,616563963000024323425643470980),(103,1044961019980849285),(105,1139543212245655721),(106,9482766001497739919541),(107,10805780496),(115,9076798001593970188423),(128,130300517498933),(132,136904298913945),(139,1126023616800710866),(140,391835709717291015),(141,9224371956933029675195),(142,463918594938707993),(144,68010194893606654997430422),(150,9335043386134056067217),(152,999894785526513806),(153,62129319977047),(154,47830903496711),(155,120960776290457),(156,53332152991795),(162,125354325606424),(174,463926289976598566),(175,56630687965263),(178,8389492789),(179,131948308340823),(180,88255274419400942389723140),(190,1062975421308903557),(196,33852062992223840661471248),(197,135802438254779),(198,3173110225794890932244),(201,29140078297108),(202,9076838540037728886919),(203,9445818456959042035872),(206,68722496970784),(207,8389091360),(208,454892702174330888),(214,53332488675360),(215,563003282755493913),(218,222108932546592),(223,53330877554705),(225,41875732783975197807648530487873708129),(231,6241755206),(233,7315234848),(234,4612113908225844682798),(235,562979093835259945),(238,1139547611030364308),(239,7382720599),(241,76171182140351088638034068),(244,8187682863),(246,56629546967087),(247,62127776063527),(248,1459221259547115524),(249,15053106167432971141196),(250,4543789646985221830500938738106503),(251,15101255861),(253,563017031214342189),(254,118760410620051),(255,3505273228957730586668),(256,1121523316177797284),(258,3154452512),(259,53330475188249),(262,32988100501521),(263,32988368936977),(267,191323345518685),(268,136904298873028),(276,75566940541927557052145700),(279,13503566162689428013134),(282,53332153073689),(284,97927603583770076916531249),(285,490945142183379022),(286,3542202753600629358668),(289,6107619350),(291,53332622442513),(292,6510329873),(294,1031445275443626117),(297,53332153065494),(300,8707908163813708087502),(302,17181941812),(304,9445854497300932894873),(308,68726725288027),(311,2324523968508660645906),(313,1139531663681945745),(314,140752589643984),(315,224851335888900),(316,9335174029560946368727),(326,1002760449472315026431040233493),(327,62129319952471),(329,68727664902197),(331,6789122479188067098759),(332,1121523864993964185),(336,131956697178221),(338,127008694263961),(346,309517956260005348253733601324),(355,990907379897245849),(358,123709488152729),(359,12027736550504988786756),(361,2089338270595290063989420543066116),(364,1085469776657350801),(365,110016271317446433922424869),(366,218254735982601),(373,1013430876867543236),(374,5050891988826462662457761843183748),(375,121503618965529),(376,224306412503116),(378,508960090381574231),(379,62126433837088),(383,15101100185),(388,1769943792292634630),(390,1049457474527338644),(391,633901773527669425849100861600),(392,70427898931851280143261844),(393,1153060606586691772),(395,8412706204990915911840),(397,4612140932571314167849),(399,68726322348085),(400,8389271631),(401,1153045214363582624),(402,8389255239),(403,15089828488003660734473),(404,4058707082415199346758),(405,563011532918079548),(406,224854020571180),(407,7584014415),(408,37782510954677715259981856),(409,53330340814865),(410,1153054010859249824),(411,9445872497405791338684),(412,70126220951342823417462991),(415,21442624430087),(417,1076487318427402390),(420,1031414484353220741),(424,563003284902903825),(428,68725986926624),(430,9445746396616225120416),(431,77379554490089513927573649),(433,81916367994905),(434,120960775921797),(437,29139474259987),(439,136903627669652),(444,887265758219247657),(447,120411020476564),(449,29140346839060),(457,1013428675763445908),(458,1031448024223162516),(459,596759340739570269703627743372),(460,968375636791197847),(462,62129320009773),(463,1139543211976687769),(464,8389378095),(465,62129789829217),(466,1220742),(468,136903896260761),(469,1153060609405583580),(474,1121528813937500375),(475,136904097587398),(482,68725852823612),(484,8523368657784918950023),(488,972892978501722245),(489,136904097628375),(490,4543789646985258791548578461524104),(491,123709756448921),(496,8389238854),(497,125909048418501),(498,127008962322565),(500,1040450275608510599),(502,4612109406275619094589),(504,16980336855),(505,34088954470432),(508,9445818456959310561487),(509,1031445275376517253),(511,22542136057876),(514,1153060609606852813),(531,67707742001203571661652110),(539,9298280511169976664088),(542,139104395993241),(543,1139547610292166804),(545,1139547610292166844),(546,1139543212715417788),(547,1121528813736173783),(550,125908712800453),(557,1324114921604702248),(573,454892702174330905),(577,1071984270166769830),(579,1031423831812808851),(580,9335183030162929942732),(595,846774597487591476),(613,2751758353),(633,454888304127713285),(636,8117540225481078906921),(640,33854018585804027250196524),(648,55528894136325),(675,463926291520200745),(682,8389361723),(690,53331616120840),(691,563017031214809165),(721,218254266122244),(722,38487470710809),(724,222652312633348),(725,3318039),(726,62128917282848),(727,140754200363223),(728,1139543212379906212),(729,9335079445721628950732),(730,1116971880478351369),(731,770107),(732,3350805),(733,108099036648620036),(735,3320765255823988736044),(736,454889953395154949),(737,3219739),(741,3252517),(742,247606143699950350403966746630),(744,3252519),(746,3350823),(747,216057927548972),(748,1787960941393371154),(749,217707194990636),(750,1769946542883889170),(751,222105241501740),(755,213861052039244),(759,626472924403049034315885912248),(761,3318085),(763,3318087),(764,222657145061452),(765,216060880781411),(766,217709342736460),(768,3318097),(769,3318109),(770,33853465129440271045066768),(771,3318111),(777,1153058409375654104),(778,192965498683396),(779,18135842856281024290144260),(780,18135842856281025699545094),(784,33853944789827131569438764),(791,68727060865041),(792,250093509938992619872183500836),(836,97866602414227),(837,119305065381912),(853,56631157776466),(854,139105000063164),(855,553977392339886100),(856,8389378110),(858,56631157776406),(859,563003286044123168),(860,1071984270166614182),(861,67077793439806),(863,1677901841),(864,16980386011),(866,51682885394454),(867,10000318596),(868,1153058410315186401),(869,138003475005588),(871,10268893316),(872,60480052568134),(873,1013430876531761305),(874,26391030841369),(878,51682885550142),(879,2875675),(880,828746454143238280),(881,53332622811168),(882,10268876852),(883,1116976830227611700),(884,9445872508951536042172),(885,103366442524819),(891,1810638),(892,101715093651496),(893,1841985443277717510),(897,6510305342),(898,62129319952446),(899,981903480117117076),(901,454896551270359060),(902,84122639843460),(903,10268876934),(904,1108009218291196054),(905,8389361724),(906,136901614051380),(907,136901613223960),(908,454896551270432809),(909,53330340872209),(910,81917643235364),(912,53332153090118),(913,62128917299232),(916,33854018585810625662386222),(917,13221101638),(918,1121531562716233881),(922,3221610528),(923,62129655382057),(926,563003283896442905),(928,68723033899040),(932,43985163067417),(933,16980050101),(934,83015275585544),(935,68727664943149),(937,4501510013224797978668),(938,62128917299225),(939,62128917241881),(940,563017029805252677),(942,53332488224785),(944,12685058222),(946,1121531562716111001),(952,29139205824517),(954,16980312211),(955,1044961022799282309),(957,990912327162527892),(958,972878684850667668),(959,118761685811348),(963,136904768676024),(964,1153058410315129016),(965,60480052420678),(969,1121523316177813670),(970,1108004270018969750),(971,60480052568102),(972,4095641104608263618604),(973,56631157776422),(974,828761849185206425),(975,8389509214),(976,9445818456959310561440),(978,563017031214735420),(981,1121523316177961144),(982,846777897163571353),(983,62126970707985),(989,68727060881502),(990,1022420481855627428),(991,1022418282630906004),(992,118210654806169),(993,8389492828),(994,8892371100950437871782),(995,43985028849681),(996,62129655570480),(997,8117540269467785805956),(998,8117414159882596286597),(999,463926292795170823),(1001,1139534415280095380),(1003,8389509182),(1007,563012082606710825),(1008,1153060609002799278),(1009,62128917282841),(1010,122602056712224),(1013,140754200223928),(1014,31131979875570177766735876),(1017,499953440211329074),(1018,499952890321297440),(1020,9187519006122944765993),(1021,558497487125069900),(1022,26391030824985),(1023,120960776290485),(1024,139102718148789),(1025,14967038156),(1026,62129320009798),(1027,508962289739964441),(1028,68727060865084),(1035,120960709066933),(1036,53332488675353),(1037,56631425687559),(1039,59380540940324),(1040,56631426277455),(1042,59380540940356),(1045,56631627014151),(1046,33853944789819433645621292),(1048,120960709066900),(1050,67076719501344),(1051,7382483003),(1053,1085494518219399313),(1055,8412706192895818137760),(1056,43985028849689),(1057,108307264380953),(1058,3468393252709913182252),(1062,563017029805285453),(1063,139104932864184),(1064,1026939476390346884),(1067,1130504673687797908),(1068,222657614962764),(1069,217709812637772),(1070,53332622827552),(1071,136903963369620),(1072,136903626825749),(1077,8117490733720645304465),(1078,8892267488468502978700),(1079,101167217918126),(1083,68725651431484),(1086,1139534415279980692),(1087,9445872513900143747292),(1088,65288783476248604302188677),(1090,9335174030109896794296),(1091,65289927187891973176492167),(1093,72846230123373860933148820),(1094,9335178527112722612397),(1095,8892375604550803300525),(1096,9187550532977523703905),(1097,1085497268072390820),(1098,9445854497302611009720),(1099,6789122479188201316485),(1103,1842020078028251140),(1104,28413077566733106960080900),(1106,123709823836308),(1107,563003285842878496),(1109,120960776290437),(1110,1153058410314793113),(1111,8302034753247350751377),(1113,8449455562006065258644),(1116,9076770979996205965462),(1119,118761350340756),(1120,68723033915428),(1121,1139547611097522392),(1122,1153058409308528856),(1125,999917878962151559),(1126,136904097587335),(1127,9076838537839242788999),(1128,9335137996365948010660),(1131,1139543212782297220),(1132,139102718148761),(1133,16980304025),(1138,62129789599785),(1140,1135039063399170237),(1141,1121523315305283753),(1142,136903963369625),(1143,125358352932996),(1145,7969961801733610045576),(1146,120960708944025),(1150,1121528813870055577),(1153,8560320698775277699221),(1154,454892702778335252),(1157,1837528577726980174),(1160,10847149439983603220486),(1161,972861642084778119),(1163,563017029805056045),(1164,563000534513369133),(1168,950360688592978068),(1172,1121523862712123545),(1173,68726859505751),(1174,56630687506451),(1175,4169428084752130580505),(1176,138003474841748),(1178,9445746396616225054880),(1181,53330340872217),(1183,139103322169492),(1185,60480052568151),(1186,8117233976859939176518),(1187,1324083581899038729),(1189,56630687973398),(1191,56631359102998),(1195,139103322169540),(1196,68727664771117),(1197,9335174030110970544343),(1201,2140029502325107515398),(1206,432396697558696012),(1207,67077793480783),(1208,5839142991),(1210,8560329705974398263431),(1213,990907379897245829),(1214,68727060881470),(1215,68725987008574),(1217,37783101318059662709833774),(1218,56630687957060),(1220,103912238358629),(1223,139103322169477),(1225,55531914371117),(1226,56631157776446),(1227,31131795439656287464644612),(1228,53330475089945),(1229,562979093835227141),(1232,8389492796),(1233,68727060865077),(1237,60480052510807),(1238,56631157776435),(1240,563003286044237904),(1242,222852783928994738480156295172),(1243,67077122302031),(1245,1013430876867526816),(1246,15101255888),(1247,6912958551),(1249,4612118413474873835580),(1251,53331481591816),(1252,2271751207637107473953484406128649),(1253,901179),(1254,62129789599789),(1255,27112497196),(1256,125908847100037),(1258,67627347927078),(1260,7932928701997742473364),(1261,67405252188283597323616392),(1262,441403896880578610),(1264,68725315878991),(1265,68727664844845),(1268,9261310487124506099878),(1270,55528894341140),(1275,1085497268072390852),(1276,108099036849946628),(1278,1085493419445690537),(1281,7231862348606625349765),(1282,67623992074276),(1283,222105442885678),(1284,563000534983155748),(1285,563012082606833700),(1288,508958990064410672),(1289,17593863929873),(1291,67077793103919),(1293,51132458631176),(1295,490925348289396781),(1296,222109738344501),(1298,8187772975),(1300,9335097462319832473769),(1301,74357830281905344559308966),(1302,6510313489),(1303,76473450434699700238286993),(1304,9335137992517053178016),(1306,1153060608197492910),(1308,623994323909329235073576566948),(1310,828761848916811924),(1312,92919001399433),(1313,609139345669368582630597296297),(1315,76171182140351089174904980),(1316,9187586560124268249257),(1321,508966136889974817),(1323,486444291670319145),(1324,1677885457),(1325,4501469476429836681260),(1326,752156666665181192),(1330,53329065615380),(1333,1153060608197533870),(1335,14905230449475850674213),(1337,508967235126427693),(1338,238718270792957957),(1339,65287897906426778783719557),(1343,3726512548007116963846),(1344,3726512548006177439750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691746,get4 s2691746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205a1f5c14d052d 0xc9c07b44558806 0x264c4d0432781e2 0x103c1d044578966) (w 0x11662c986c88743 0xb6222ec2c10ac9 0x134449542d9844a 0x2174422445f9122)) (q (w 0x9de09a827688d7 0x268223cc1d31341 0x29da11dc7130476 0x7544e140bd817a) (w 0x79c0f5847683ab 0x10b223ec1ed055a 0x6a2216c3dd109a 0x290a0d4c017003a))) (q (q (w 0x11fe227855f13fa 0x15a2242c3f7115d 0x12861a784ab14a6 0x223a254c3030eb1) (w 0x96a257c44f0916 0x99a25ac7bd1206 0x12de082810700da 0xc721f7c3ef0ef5)) (q (w 0x16ca18ec3670982 0xf2225cc375075e 0x3e444044bd81c6 0x106c08b40f981fa) (w 0x45e00886a481fb 0x91218dc3d90635 0x106e14489a103a2 0x1a0a260c6e30ff5)))) (q (q (q (w 0x4434244c58022 0x11942518164898f 0x113c514868102da 0x1eac12f866b091a) (w 0x113c51c820082cb 0x1c741c44201891a 0x16640ac83e706ee 0x97c3358285118a)) (q (w 0x9621f3c6810f56 0x1a042a883e70202 0x1e4c19d825f0cd6 0x12343d581ab0902) (w 0x3a080c44f0a6e 0x2433a89750eea 0x98c246844f0202 0x4061f287ab04be))) (q (q (w 0x217c007809f0a69 0x2433a897506ea 0x1194100856f0ae6 0x113c29b83e50202) (w 0x97c13188c5091a 0x8a2004c1650f56 0x9640ac847f06ee 0x224427f84e108ca)) (q (w 0x164c3408677050a 0x97c33580090b1a 0x2314246844f0a6e 0x117c33b40098f56) (w 0x1a0433a848d089e 0x78c0118464813f 0x9940aa83f70182 0x1234227809f0b26))))) (q (q (q (q (w 0x8e00487ab118a 0x21c21080450261 0xddc17c82d5032a 0x274405c8389001e) (w 0x52c06683f7072a 0x113c29b87f90cee 0x19f4004865b091a 0xddc12c40878046)) (q (w 0x11941ec82510712 0x50427f84e1085e 0x164c33b840f1122 0x8c11b8717010e) (w 0x1eac246844f0cea 0x1141e44023918a 0x7f4176404585ae 0x3c04e82f9089a))) (q (q (w 0x241ba80450672 0x11629b844f091a 0x113c02280270eed 0x19da011c023091a) (w 0x16342c7867d0ff2 0x2314004865b0046 0xd4c11a864a8013 0x19d404580238cfa)) (q (w 0x11600483bf0762 0x114043c3bb0ced 0x12428740458012 0x21e04380088093) (w 0x19d2045c0ab1369 0x24ac33a409d8762 0x11434080090762 0x113c043889109a2)))) (q (q (q (w 0x281c00a4009891a 0x1162d48015840a 0xa4a043c0a714c9 0x2a413b409f8a2e) (w 0x94c17880f10156 0x5963b2864a8203 0x2720f1c8590369 0x14dc33b87650046)) (q (w 0xf4a0fec3bb092a 0x1d9432581410fca 0x19dc1a98537092a 0x19f4011867505de) (w 0x14dc24a87650c96 0x268c34040238cee 0x184c12f858f0cd6 0x2433c849511d6))) (q (q (w 0x8e01181fd0cfa 0x196c2528a570cd5 0x52c4c4883e83fb 0x19dc100c3f70cf2) (w 0x196c33c81fd100e 0x20fc13d87a483fb 0xac43d7863702ae 0x196c06683f7071e)) (q (w 0x201c33b83bb0cf2 0x99432d80090cf2 0x3a401181fd0a26 0xc4a0abc0090cfa) (w 0x77425c8957049e 0x19d405786770b1e 0x8c32d801304ca 0x55c34080e90012)))))) (q (q (q (q (q (w 0x1f7c009868082af 0x19e4011865b0cfa 0x236c34041fd8012 0x19e432d87df0453) (w 0x1c5c0fe86750012 0x8c33e81570c96 0xdd4386885082af 0xa4062836e83fb)) (q (w 0xefc00483c903fa 0xa60ab80e106ea 0xf443d780d70219 0x35e1c588510562) (w 0x1eb4061812306c9 0x1f7c33580c70f3a 0x1a0406080d70a66 0xefc01486750026))) (q (q (w 0x8c32d80090cf2 0x19e2014c1570cfa 0xa4325865b100e 0x24011867d0cee) (w 0x1f7c100866a8053 0x1a04011865b0cfa 0x19e40ab8029109e 0xa1c19640238012)) (q (w 0x27e04f82408053 0x30e142831b09f1 0x19aa063c5990fd5 0x1d8409540d7815e) (w 0x14dc22c86768247 0x192a0abc0230922 0x2be33a8299015e 0x17c15f8a5d0905)))) (q (q (q (w 0x19e401184910e42 0x24ac26881570012 0xefc061420182ae 0x2433c82010c96) (w 0x1c1c06281fc8187 0xe641d483c91172 0x1e1c1d8837504ca 0x14dc11b80c30cea)) (q (w 0x66c01184910012 0x2be057866a8187 0x1adc1ed88351089 0x103c40c820513c6) (w 0x23f20fec1410aa2 0x7f4100c64b0e2e 0x8c24880c3015e 0x30e004867902ae))) (q (q (w 0x11aa0fec2010045 0x278c20782050d6e 0x2bc1b881fd0282 0x19e40ab80230922) (w 0x2be06185150012 0x584061851d1181 0x2be05780090cf2 0x8c248853702c9)) (q (w 0x2a02061c0af0cb6 0x273c39e4165850a 0x59405580a90b52 0x5964f18141026a) (w 0x7f62a887870cea 0x28f40e084e30385 0x12440fe866b019a 0x2433c85630046))))) (q (q (q (q (w 0x55c06180af0cb6 0x240b286788387 0x97c33581570186 0x1544057865b0386) (w 0xfa4363885082cb 0x1a40d941c386ea 0xedc31b808d044e 0x10bc219840706aa)) (q (w 0x70c455802707b2 0x59433a83b106ea 0x2bc32d80c30282 0x240ab80230922) (w 0x1a0401d80228013 0x1a04461809d0012 0x92004c0230012 0x8e02f81a1067e))) (q (q (w 0x9e3a982c10569 0x3dc05480ab0045 0x8e02f814102c2 0x2ea01dc20d0c71) (w 0x354335408d8466 0x2f4030800e813b 0xec41c340af820a 0x33433540bb86ea)) (q (w 0x30e1fa830e817b 0x1fa06ac37706fd 0x8f203fc5330702 0x1d8433541578aae) (w 0x68620489b082cb 0x1e20e1c4d71305 0x287c2b440798bce 0x97c33541fd8512)))) (q (q (q (w 0x83620f86848403 0xe9a11ac3f70171 0x1512072c37d01ca 0xa14389423d8b1e) (w 0x19e4150882484a3 0x108c08d42538cf6 0x11341c3411b86f6 0x9de20080ba84bf)) (q (w 0x273a14cc0c113b1 0x7dc33542b588f2 0x8ce119866a83ef 0x48a16bc3db085d) (w 0x7a427d40cd819a 0x2844156412389b2 0x7460e887c885db 0xabc14981c71409))) (q (q (w 0x19aa177c28303a6 0x5ac33542918522 0x95e12b866a82d7 0x19aa12ac2550cd5) (w 0x324335425b84b6 0x2de05b866a8193 0x19aa059c0b30cd5 0x5bc335424f849e)) (q (w 0x92e125866a82df 0x19aa118c2310cd5 0x5c4335428b8516 0x5d60ba866a82e3) (w 0x9920bbc1770cd5 0x8dc1334265846e 0x5e611b817884cf 0x19aa14ac2950cd5))))))) (q (q (q (q (q (q (w 0x1efc335430f8f82 0xce6400866a8637 0x19aa052c0a50cd5 0xc5c335433b8f96) (w 0x2e005866a862f 0x19aa1b2c86f0cd5 0x1b4c335436f9166 0xdf647a866a86f7)) (q (w 0x19aa1bfc4870cd5 0x25ec33543819252 0xe2e445866a870f 0x19aa1ccc6eb0cd5) (w 0x1d2c33540bf817e 0x2c611b80b0876f 0x19aa0bec17d0cd5 0xc4433540cf819e))) (q (q (w 0xb1e163866a8623 0x19aa016c02d0cd5 0x215c33543c987ae 0xf5e22a866a87a3) (w 0x12da1f2c9210cd5 0x12d43354237846e 0x236046866a87cf 0x19aa07cc0f90cd5)) (q (w 0x98433543e9895e 0x1fe03f866a84c3 0x19aa204c7ff0cd5 0xc9417340cd819a) (w 0x1ff432e44558642 0x964234848f02b2 0x13c434382b9089e 0x1e7c3dd84a30d0a)))) (q (q (q (w 0x116617c89a11012 0x129a22fc0ab14e9 0x97a235c2310516 0x119a12fc3af06ea) (w 0xc6423444798636 0xae4299824b071a 0xc661de83928497 0x932014c27f0051)) (q (w 0x235c4ab40c5818a 0x17f2126c445131e 0x2ac07585a30dc6 0xe4e293825684ff) (w 0x16fa234c8590661 0xe4c130447f906a 0x149418644818e2a 0x134c472430d8902))) (q (q (w 0x8cc344448186a6 0x1b9400786cf090f 0x5dc0338348891b 0xfac265863880cf) (w 0xe640ac8177001e 0x18e21a4c6e504b6 0x53c0a686830666 0xd2413d86e5020e)) (q (w 0x53414b848c8733 0xef434183330c72 0x1b940bb86cf0732 0x1a0a14bc34904f6) (w 0x1a0a199c3bd0e36 0x4ec0a783d90eba 0x84c19981070712 0x1b3c00783eb0c72))))) (q (q (q (q (w 0xf64389868c8667 0xaec0be83870aea 0xf9412b82330666 0xd2413d82970636) (w 0x15d426642978dca 0x5f41c3838b03c2 0x95c12583e50576 0x1b820bec1710636)) (q (w 0xdfc520817d0d9e 0x1b9414b865d06de 0x7861fa84c482fb 0xfb2125c37705f1) (w 0xa1404f4297885a 0xc9c08c8070813f 0xb2c3c5839a864f 0xaaa199c40d09aa))) (q (q (w 0x65c17c42b5856a 0x92e1258388832f 0x11fa0bac175094d 0xf741ed81cd033e) (w 0xa4c0a08a25055e 0x7362a882850e26 0x21aa16bc40b05ad 0xfdc20443498802)) (q (w 0xe601c896286df 0x27521bbc27d00f9 0x7be269812303de 0x27521bfc3f30555) (w 0x1f5a0f3c1e903ce 0x145c48c438789ba 0xd7e210835e8713 0x1222058c44d0161)))) (q (q (q (w 0xfd419b85790626 0xcde14d86dc8627 0x7fa022c0550089 0x1eec2b389cb053e) (w 0x15443a784d312fa 0x17f4302801e80ab 0x136c20a8328803f 0x166c12e43298642)) (q (w 0xe6605e893f0717 0x9721f6c037000d 0xec32643f38b1a 0x1ba413d843d02a2) (w 0x2c201dc59107ea 0x4f431c825d06be 0x1934294852b0ab6 0xfd4069839f10fe))) (q (q (w 0x24c2058c4bb0b22 0x156c1ff80a7011e 0xe7c43f865b0c9a 0x2c42c883f501a6) (w 0x34c01d865a811f 0xee25d8445011e 0xad401481e90e69 0xd4416b85f905e2)) (q (w 0x196a047c5510286 0x5c432d40b18372 0x2cc119825681a7 0x5c6524865a8167) (w 0x6e620a83211289 0x32032c0650cb5 0x361dc800901ba 0xc6206ec1330cf5)))))) (q (q (q (q (q (w 0x9b441b42b58182 0xc6614f8a1684db 0x209200cc01913f1 0x6e2190c4b10952) (w 0x4433a41b98582 0xb041df867e8583 0x184060891311b6 0xaec0968012873f)) (q (w 0x2e41c780af001e 0xb04060867f077e 0x236c1cf81530cea 0x20d416b88448027) (w 0x46e2af811a8173 0x225a096c4251195 0x3ec07c42d782a6 0x28617980a081f3))) (q (q (w 0x97207dc15106bd 0x7ac0f3409d813a 0x70e26c81c282a3 0x2ba0f3c5511449) (w 0xb2c19440af82a6 0x7ae255823882a7 0x196a018c44b0061 0x127432d423984c6)) (q (w 0x88e111865a84bb 0x196a0b5c16b0cb5 0x126432d42638936 0xbce247865a8597) (w 0x196a194c4930cb5 0x87c32d4227844e 0x87610e865a843f 0x196a036c06d0cb5)))) (q (q (q (w 0x1a432d406b80d6 0x18e031865a80d3 0x196a0b7c16f0cb5 0x64432d418f831e) (w 0x5b60b6865a8323 0x196a0b9c1730cb5 0x80432d41ab8356 0x6c60d8865a8403)) (q (w 0x196a0dbc1b70cb5 0x66c0cc41b38366 0x5ee0cd817a8333 0x9aa0bcc19b02f1) (w 0x66c24f426b8336 0x1be0cd806e86bf 0x99a132c19b04c9 0x13b402e419b8336))) (q (q (w 0x99e060870680bb 0x6221cfc2850145 0x12fc449418983d2 0x10ac09185be83d3) (w 0x48e2a883dd0822 0xbaa206c4db0da1 0x17d40f842eb86ea 0xe361f2838c8843)) (q (w 0x8b44cb80350049 0x584482851101e6 0x3ca012c47b00be 0x1dda019c033006e) (w 0xd6179844f02e6 0x9da0b9c2bb0efd 0xc3a13bc8030572 0xc342a6443d8576))))) (q (q (q (q (w 0x98638a82610dca 0x256c442826504b9 0x8cc0698256861b 0x1df2005c6f90016) (w 0x88c05844458d9e 0x11fe17e86048447 0x113c24583610091 0x1f6140807c8093)) (q (w 0x185a140c29f070d 0x1da002c0050152 0x5ac0584077881e 0xfe0c7803f038a) (w 0xe1e19481911455 0x6c2244c02b02f1 0x117c450403f807e 0x6c6355851d06e2))) (q (q (w 0x3a0b6c16d03d1 0x196032806b80d6 0x192a0f4c51b02d1 0xf1c4ee445f8282) (w 0xfc03580b0878f 0x30405f846b043e 0x34c37c80b30596 0x2c637c817c80d7)) (q (w 0x27a042c08505f1 0x88a05fc07d105a 0x36c032417d82d6 0x6440db40db821a) (w 0x23a20dbc329043e 0x206c0034223862a 0x68c0ac846a862b 0x68e0bf81f9038a)))) (q (q (q (w 0x32606487cd094d 0x27220bac29102e9 0x1a4007405b80b6 0x44c00741f980c6) (w 0x18c03481270227 0x89c049840100ea 0x34c16581b2824f 0x4fe09f8a128523)) (q (w 0x17d2200c26b076d 0x14f4200448d8b72 0x12462268830891f 0xdd41d986e5117d) (w 0x168c04b81688927 0x24c0428090892b 0xd8417c40858292 0x2461138093010a))) (q (q (w 0x4e34080130c6d 0x24e2c286af0b15 0x75e0eb87191059 0x18dc02681490121) (w 0xeb2048ca5901ee 0x20ec16885b50e9a 0x14ec1f8880305f2 0x91c321422785f6)) (q (w 0xb4612e85ae848f 0x1c8a17dc67f0b1a 0x236c3258141080e 0x19fc17d83d30cfa) (w 0x1a2c09b42fb87b2 0x4de1ba83910cae 0x11921d6c33f08e9 0x1134129447585e6)))))))) (q (q (q (q (q (q (q (w 0xf4c00484250846 0x94e1ec80bb0562 0x1a9c3aa8437018d 0xf641e9840704a6) (w 0x94e33f82fb0852 0x29c0a084230121 0x217c3c382390c96 0x19fc1ec825d07a6)) (q (w 0x82c234425384a6 0x67c1578015040a 0x5609b82850282 0xf7400a808710bd) (w 0x194a09bc3d904a6 0xf8c0a242fb8182 0x217c15882fb0a8e 0x4dc00483d30176))) (q (q (w 0x94c1ec83dd002a 0x29c4368272802b 0x3dc0a4807506ce 0x50417b86a5048e) (w 0xd8c1a4413780be 0x9ec12381458292 0x101c0a08803026e 0xf6412980150d52)) (q (w 0xd4c421883085ef 0x5121b1c6a5074a 0x20ec17c813704f6 0xfc41b18141048e) (w 0x4de29d8375119e 0x102c20882270ff5 0xbdc4678363026e 0x94c1ec86a10a76)))) (q (q (q (w 0x5435483750282 0xd14020806e826f 0x2241b084e5010a 0x9cc24883fb0442) (w 0x151c34d404187e2 0x21c41880410562 0xf6412387230d4a 0xbdc354814101d2)) (q (w 0x1061298015026e 0x10443fd83031081 0x94c020840b0856 0x236c3544041802a) (w 0x1060208657002a 0x1be1f582d7001d 0x217c0538a6505f5 0x10412983d90012))) (q (q (w 0x11619f8044810b 0x1962043c8610081 0x22642f80c114ca 0x241af82650f0d) (w 0xf4c05d88db07c6 0x94c04383d90112 0x118a043c041002a 0x21fc29488d10912)) (q (w 0x4de1bc80ba8113 0x214129804107b2 0xf4c1f180ba810b 0xc320a2c3d90d3a) (w 0x10404381450762 0xf644768085002a 0x12ec04440158082 0x932020c58d092e))))) (q (q (q (q (w 0x1a3c49f8335023e 0x1f840e08041026e 0x19ec2c682d10b1a 0xf8c34740418012) (w 0x21e13c8676810b 0x1041e980bb07c6 0x832020c01507b2 0x1c2c1c88085088e)) (q (w 0xf4c05d885f014e 0xed433b4085850a 0x1a4a042c08504ba 0x1a0400486910f76) (w 0x2141e9841f080e 0x541ec80410d02 0x10e40328886802b 0x22ac45680b5001e))) (q (q (w 0x14e41ba83d310be 0xcd2020c2390772 0x24fc1268591023e 0x5600a867e810b) (w 0x22616182c90115 0x276a00ec01d056d 0x107412f408b8682 0x543f140bb8832)) (q (w 0x41c05a8064826f 0x5440d340b58216 0xec433f410b8302 0x6061318544828b) (w 0x4de32581370cf9 0x3a065c0cb02e5 0x8f433b412d825a 0x19fc043853904c6)))) (q (q (q (w 0x1a02043c137028a 0x54043813784a2 0x3c1d28172810f 0x14e413b88cd01ca) (w 0x152a072c67f028a 0x14e4072835f04ca 0x19fc0048087028a 0xee41ba88d8810f)) (q (w 0x8e4063867f010e 0x432063c67f010e 0x10d421d88cd0e1e 0xee429c87890082) (w 0x31c00680650472 0x22e2006c0870cfe 0x19ea020c00f01c6 0x42433b80090902))) (q (q (w 0x19f433f8087001a 0x19620585be801b 0x19fc1d8830d0019 0x3400a8136801b) (w 0xdd445c8266801b 0xea407083b90a72 0x1132006c67f001a 0x113c23a401581fa)) (q (w 0x4043b8889e810f 0x6b44db83dd05e2 0x31e45381410aa2 0xd34178807107fd) (w 0x103c09a8431137e 0x10a071c1410132 0x2652021c427067a 0xcdc02140e5881e)))))) (q (q (q (q (q (w 0xd1c4724101857e 0x1a8a084c4070882 0x2434686a70266 0xcbc029823a826f) (w 0x28d410e81b280a7 0x36c05a414584c6 0x2433d40b5828e 0x4cc0b9c67f01b7)) (q (w 0x69e00686770cea 0x19f20d9c4c1085d 0x8e405a41a7834e 0x47c06140b58182) (w 0x7e40a240c38626 0x101410c836d08c2 0x14941d589350892 0x60408f818f0a42))) (q (q (w 0xff4061844314d6 0xe941dd87750b1e 0x30413240c383ba 0x1a0442781dd0186) (w 0x19d2061c67f034e 0x4cc329411f801a 0x10a402941338012 0x69c142811f01b6)) (q (w 0xa3a029c0c30cfe 0xfdc0a584d30212 0x14c33e40c38776 0x52c1fb87a080a7) (w 0x44a06dc5930776 0xf54097806900c6 0x52404180e50536 0x3c409f80d10c6e)))) (q (q (q (w 0x2433d8141001a 0x87c08f86770cfe 0x61c3cd408380a6 0x79404183090b9e) (w 0x14c09a84030fc2 0x19fc0a080090cf6 0x1a0408f8677081e 0x19ec063811e8107)) (q (w 0x20c33f81410012 0xfe40cb40838cee 0x14941fb814b01fa 0x97436480e58a42) (w 0x20c029867f0776 0x1a0406386768107 0x14c041858d0b26 0x31e0b9867f023e))) (q (q (w 0x164c06381410ced 0x20e33f80530106 0x1e22063c0e30cf5 0x19dc2c983bb01ca) (w 0x99400480c700a6 0x19fc08f80e90106 0x1cc1cb85088107 0x1ce0e08225097e)) (q (w 0x1532063c89f0841 0x38e44a85230bde 0x19fc32583bf0169 0x20c32540b58106) (w 0x344a7867481cb 0x4264cd85ba81fb 0xdcc08481830f35 0x19d4162840f0e42))))) (q (q (q (q (w 0x4e407e800d0106 0x1a0420180128107 0x3433a840f0492 0x2d40b982c50106) (w 0x36072800d0cea 0x14a009c42b00b1 0x3433f867701b6 0x14e0e48a72801b)) (q (w 0x10442fb8303059d 0x1d5c39181b503c6 0x19f40a083530fc6 0xb2402882e680b3) (w 0xe8c18381e28107 0x50426987e30e46 0x192c33b80590cfa 0x2d61ed82f480b3))) (q (q (w 0x1a02072c53b0cf5 0x26f207ec0a7127e 0xafc00d4109868e 0x1a044ab82b105c6) (w 0x164084805901ca 0xafc3ca401b8cea 0xac407985a501a2 0xebc49f8957014e)) (q (w 0x42633a853b00be 0xebc0a583f706b9 0x158c006853d0b2a 0xc94485879e8227) (w 0x17cc0f584f1065a 0x1d040cf81e70e26 0x7ec1428a210526 0x3ec22c411f8aa2)))) (q (q (q (w 0xf7c1ec83c3078a 0x165438986390c06 0xa1409e8a210942 0x14f40898551023e) (w 0x1642b1800d0852 0x1e5c24a401b8036 0x174416e8187045a 0x15c13685db0b96)) (q (w 0x3dc078818d00a2 0x632089c0fd09a6 0x134c089805301fa 0xd3c0ab87048227) (w 0x7bc14f83190696 0x44e2148113025f 0x3dc02880570c2d 0xe0c0e88244826b))) (q (q (w 0xfdc05d84848273 0x29c49f869d0c8a 0x14c1a383570272 0xebc26989cd073a) (w 0x16408986748177 0xe423941138036 0xa8c35d403988e2 0xe428d85130482)) (q (w 0x4bc01cc4d31396 0x2ee05d80fd0852 0x16a4164880503e1 0xe405580a901de) (w 0x134c4e585df0be6 0x16405d86748073 0x4e205dc1130036 0xa0401c405380a6))))))) (q (q (q (q (q (q (w 0x2ec08f855103f6 0x60c23b40398036 0x134c02940bb8592 0x1f241a782da80a7) (w 0x3641b5821511ca 0x177c19685ab0c46 0x3cc029861904da 0x4bc26980bb00be)) (q (w 0x29bc3fe40538852 0x2a42d482151396 0x10a409780530156 0x6c02c84d30176) (w 0x44340401b8072 0x14e006801b0073 0x77c16e84ef05d1 0x180c2ed801d07be))) (q (q (w 0xa1451081e70be6 0x8b425584a5095a 0x27c1cf8241048a 0x14c03e8429050a) (w 0x1c4a00ec01b00b2 0x288408f84a1051a 0x1642148551050a 0x6e00d801d00a6)) (q (w 0x7633d80870cf1 0x19f2029c0ed018d 0x7b43eb401b8036 0xf8420d87990b7e) (w 0x1f41628153137e 0x6e00d864a80b3 0x27e1f8812705f1 0x2460a083f10121)))) (q (q (q (w 0x18dc0a4883b013d 0x100c41882b1037e 0x1a0433d8091014e 0x24600d86770cea) (w 0x19d4042c0850d01 0xb92048c01b0122 0xbe204fc0f507da 0x1bdc0e2811b0142)) (q (w 0xe404840a1870e 0x5040224091801a 0x11623d816106d6 0x16940bf82bf0f89) (w 0x27dc0ac82b1034a 0x2ee02f84bb0b62 0x24433b80450cf1 0x19ec048801b0176))) (q (q (w 0x223415f89e8808b 0x100c2d2817f03b2 0xac15881a502f2 0x16c424589f702b2) (w 0x2ee02f844f0976 0x131405d80230d09 0x24400d800d008a 0x24433d81090cf6)) (q (w 0xe400640238d02 0x5b405040238046 0x11629d804f089e 0x13e14484b31341) (w 0x246313885b045d 0x8c050c1cd0ced 0x34435f86368177 0x107c4de871106d2))))) (q (q (q (q (w 0x2ec33a80e50036 0x29fc01982e48177 0x20b4116845305ba 0x106c12082450bb6) (w 0x1544149830703ce 0x8ea019c2850e26 0x3ac28e824312e2 0xa344e782ef03fa)) (q (w 0xc1c18f829d0066 0x154414982850e26 0x2ec27680a10852 0x2662011c0230036) (w 0x86c22587970fe6 0x258c2e585e502d2 0x2662050c5db0bae 0x28205dc151053e))) (q (q (w 0x1c13e822d0136 0x64c0788a59026a 0x50407b805700a2 0x7a440d40578176) (w 0x3cc06c80011056 0x19da04dc5cb05ba 0x28613d8681049a 0x16ac04d8003000a)) (q (w 0x8c00d85df0bb6 0xa7c05082a88007 0x6c276805702a2 0x13b402b80030046) (w 0xe01183770036 0x49c03a83850639 0xda407d827505f2 0x16440a583fd145e)))) (q (q (q (w 0xc34686830c72 0x6c276805714b2 0x21433b40038046 0xec26340058036) (w 0x27b4002868d0d06 0x8c02b800d0006 0xada001c01b09da 0x271c04f82d30be6)) (q (w 0x81c02d829d139e 0x50405480ab1276 0xc40f8403b8176 0x17cc2d482dd0592) (w 0x9f450380318bb6 0x50405480ab0076 0xb843fa403b8176 0x173c0c3891108e6))) (q (q (w 0x3d2028c0510612 0x8fc28d8051062a 0xa0c1bf893b038e 0x50405480ab0076) (w 0xb240f8403b8176 0xb4c028c5f30b52 0xa7c14e89cf00b6 0x44202bc2ab055e)) (q (w 0x16dc2ac82710796 0x17942e185d70456 0xd6a02dc2a90436 0xb940f882b3081a) (w 0x18042d482c90106 0x54402d40758be6 0x3bc03a89cf0552 0x2a40558057027a)))))) (q (q (q (q (q (w 0xc601885de80b7 0xc601881510e69 0x20840c28615082d 0x161c289855713aa) (w 0x1d450384dd0b16 0xc409e80ef0546 0x2a4055805b04fa 0x9f4018405b8076)) (q (w 0xc2c1e680888063 0x11cc16f82e10b06 0x85c4a38911021e 0x18442e785c501ea) (w 0x1c418485a3000e 0xeb2003c0a90156 0x146c28e80070592 0x71c0e5823f0a2e))) (q (q (w 0x6f41bf82af03a6 0xbe2003c2830376 0x78436081271462 0x4ec00286830c72) (w 0xa0c1078681000e 0xec053800d00b6 0x6c27680230006 0x1603e80328007)) (q (w 0x19d405388a50ced 0xa1438983d9039a 0x6c2768003000a 0x1ad426d827e8007) (w 0x24b420780771356 0xb043404005937e 0x341c88059000f 0xc601880568067)))) (q (q (q (w 0x207c28e80531295 0x74c15781c7047e 0x2ac49680310506 0x105423f4031858a) (w 0x3bc35a82e505ce 0x14018813d01d6 0xb1427689bf0066 0xe011801b0006)) (q (w 0x160ad83830ff9 0x24c2c38557082d 0xa9c30386d508de 0xb0c30c8a070546) (w 0x42c00283ff0592 0x206a018ca6500be 0xce30c82410a36 0xa9c2f981a903e1))) (q (q (w 0xffc01885a5140e 0x140858033004a 0xc011805f01e6 0x177c23d8050800b) (w 0x2a4055805f0fda 0x105c36f8110804b 0x81c13884db0796 0x16dc14e85591396)) (q (w 0x1ff2018c27d0456 0xc4012815b0416 0x14054805f0216 0xc9a002c0030046) (w 0x103c1788605027a 0xbf40d884ed137e 0xb143a4815f023a 0x6c0118003000a))))) (q (q (q (q (w 0x7fc01340038c96 0x73c00940058aa2 0xb1435a894b10ee 0x4e00989ac8037) (w 0x8e16280a30482 0x642e680131411 0x6c0118097058a 0xb8c182856c804b)) (q (w 0x8ea013c34d07ba 0xc61428153137e 0x79c14e83070009 0xce19589a10e26) (w 0xfec1f180e7001d 0x7ca01dc375089a 0xe2448b405187ba 0x15e20d80be80a7))) (q (q (w 0x19ec33a82a50005 0x16e070800280b3 0xca02cc0590ced 0x1641428679009e) (w 0x3402c80110d02 0xa1415089a080e3 0x164008868109da 0x92a038c071001a)) (q (w 0x15c09082b9014e 0xc1c0a786cf13ee 0xa6c14f82930946 0xa14389831f07b2) (w 0x11441c880070aa2 0x13b40068003077a 0x1c401a80590cee 0xc8c49a825880af)))) (q (q (q (w 0x26841ec84a3029e 0xe4400382850e26 0x442ca8003077a 0xbcc02b800d0a7a) (w 0x16433b8071089e 0x53411b40578cf6 0xe9c20382490c6e 0xdd425e870f01c2)) (q (w 0x14f433a853b0766 0x11b402b800d0006 0x120c0d5846480b3 0x40425180c10206) (w 0x51c4d084d100da 0x924142892b0c6e 0xbcc20780070d9e 0x10a40018035089e))) (q (q (w 0x16423680570722 0x268c0194035801a 0x19e40038285009e 0x1642368391006a) (w 0x641204035801a 0x6600180e9047e 0x2b2027c0350cf5 0x401781f1091a)) (q (w 0x4c0294001812e 0x8c00080250032 0x3a4162801b004e 0x26fc2df40018006) (w 0x16dc00081530966 0x10b4142804f0526 0x62a8840f0742 0x15a009c41312d9))))))))) (q (q (q (q (q (q (q (w 0x3400380010062 0x8dc31b40018cea 0x23c07081470182 0x14f42a8867b136e) (w 0x401a80030766 0x40018229001a 0xd1c39582ea8033 0xb340a789bb057e)) (q (w 0x19dc38983d90037 0x8e0008003050a 0x1a0433b83f50035 0x400180190046) (w 0xc0a382988003 0x402d853d0336 0x340038019801a 0xdc37d80508037))) (q (q (w 0x8b4362872113c2 0xf6c0e181d70a3a 0x1c4c4d0842d053a 0x15444bf892b081e) (w 0x400180e90742 0x6c00c8675050a 0x6415a86768033 0x429e80030336)) (q (w 0xd2417c4001801a 0x354226400387de 0x250c4df8798801b 0x2c1c980408033) (w 0xecc37280d30df2 0x2e000843d06ea 0xe2a00dc229000d 0x9600080238852)))) (q (q (q (w 0xbe00082950d59 0x4017829500fd 0x16341df82608063 0xde33f80358002) (w 0x19f2011c0010046 0xdc011800901ba 0x1b2c01840238cea 0xef41fa887d0fa6)) (q (w 0x437280230cee 0x6e34082290036 0xb2c4688529005d 0x8e00080d30976) (w 0x8c000853d0731 0x18c14840238d02 0xc6000821f031e 0xa5419c8533094d))) (q (q (w 0x1a01bc001017a 0x424740078046 0x129c293803a8047 0xfc420180bd07ae) (w 0x8a01dc001011a 0x1e00386810036 0x8e20186cb005d 0x106000820102e1)) (q (w 0x1a0400080d30075 0xee0008681052a 0xec340801b0801 0xec419c403b8002) (w 0x434083750076 0x1e003867e8077 0x8e00080bd0045 0x163424b871701c5))))) (q (q (q (q (w 0x93c221404f8002 0x14e000843f109e 0x19d402781330ca9 0x1c02986770036) (w 0xfca00dc03b0d02 0x1d5434f404f8002 0x15e004840f02ce 0x19d400d804f0cee)) (q (w 0x1a0400380530076 0x3c1e78046800f 0x10f41c980b305f2 0x1be400583b306fa) (w 0x2c4326400b8dca 0x34c005401b8002 0x2e00084930002 0xad201dc00100d5))) (q (q (w 0x121a023c0010df2 0x68c0c540538002 0xb5410182d90906 0xc1a180490116) (w 0x126000848b07d2 0xbcc043822308cd 0x406980070ac6 0xaec0348a0280b3)) (q (w 0x1cc0e28031001e 0x2f4052846b0292 0xc600082cb01a6 0x16e11980b704ad) (w 0x113c0438059148d 0x2f406980070ac6 0x402d40638002 0x25b42548a1a80b7)))) (q (q (q (w 0xc04254884080d3 0x15443e189590c42 0x2e005864a80d7 0xf6c2ea845b0e51) (w 0x10bc04c83a100a2 0x1544207892b085a 0x9c00b807880e3 0x2d416282e7130a)) (q (w 0x19f433d83530666 0x19dc13d803b00b2 0x1be4023825b0636 0x34c00384510dca) (w 0x2c00d864b0002 0x34052812c8017 0x1b94187843d0766 0x3600086750c96))) (q (q (w 0x4c40b280490331 0x18404081f50096 0x40a380430dca 0x6e0008066802f) (w 0x2d426b89830e6d 0x3c00b867d06a6 0x92402986370036 0x103c2cb829b053a)) (q (w 0x1b9449583a112fe 0x192c00583910cee 0x40038563001a 0xf645168636802f) (w 0x1b3c07f80c50036 0x5e33b864b002e 0xd440d081a900f1 0xd5410981430f8e)))))) (q (q (q (q (q (w 0x13422e806f0c6e 0x51c37280530206 0x494163401b8002 0xaec016825b07ca) (w 0x6c367817701f2 0x2c3728677002e 0x1c00684510c96 0x65433d400b8002)) (q (w 0x1ec17280cd058a 0x1b9408280af009a 0x429785250562 0xcec299817501be) (w 0xfdc11a82bb06f6 0xe5417c815505fe 0x41e483bd0dca 0x2e006864b0016))) (q (q (w 0x26fc1f0819f0b7d 0x36162847d02a6 0x1c8c3a783db0245 0xc200bc5510b5a) (w 0x5c33e401b808a 0x20d404786370036 0x158c2cb845f033e 0x19d42a8867701d2)) (q (w 0x1c200bc00b000e 0x3a422f840f0e46 0x5c00386770037 0x19419840178016) (w 0xd640ce8205033e 0x5c02f845508be 0x1c00580e90cee 0x5c0fb8674802f)))) (q (q (q (w 0xa1c11d40278002 0x129a006c9bf001a 0x644271827b0d72 0x5b425181c51342) (w 0x1c228867b003a 0xb2c06980bd08d6 0x4f400f401d8002 0x26fc162800d07c2)) (q (w 0x1c228867d003a 0x154031867a801b 0x6e40a5800d09da 0xfdc05e80070852) (w 0x5c00580270002 0x17c034806a801b 0x17741e3401d8aa2 0x1d4c31289590bf6))) (q (q (w 0x104c04a85b7045e 0x15440dc801d137e 0x2f4003842908a2 0x7600084ed07ee) (w 0xf441f280150719 0x16543fe80fb02b2 0x3a42b1821504d6 0x2f4003800b001a)) (q (w 0x433e801707ee 0x7433e805d0c6e 0x9c0058017001a 0x29409686f68017) (w 0x32c00083750812 0xe4a006c00b0762 0x34c1008041017a 0x119200ac0010016))))) (q (q (q (q (w 0x11e418d82b911d2 0x2f400080070ac6 0x360068674802f 0x594145821f007d) (w 0x3c00a83e70002 0x98c06780d300b6 0x5c000800b0402 0x804131801507ce)) (q (w 0x3e000800b01a6 0x111200ac00106dd 0x1b9438b8497019e 0x4005864b077e) (w 0x158c2148598802f 0x192c1df8261000e 0x5e00080170016 0x41c08680f90d9d))) (q (q (w 0xefc00b8677029e 0x2c32587170dca 0x6bc4e740178002 0x17e417880290556) (w 0x26dc453835909ba 0x762a881411256 0x19ec00e80db0ced 0x3c00680070012)) (q (w 0x32003c0170016 0x2433d800f125e 0x1c33e80170016 0x5c0618676802f) (w 0x3c33d80070cfa 0x1e006800b0012 0x129a005c00104a9 0x405e400d8002)))) (q (q (q (w 0x5e000824e801f 0xa5200ec0010461 0x4373401f8002 0xa60008716804f) (w 0xce2016c001061d 0x42ec40318002 0xfe00083168077 0x35a020c00104dd)) (q (w 0x41b240438002 0x11e000837c808b 0x7da024c0010701 0x404e404b8002) (w 0x14e0008310809b 0xf9202ac00107ad 0x420440598002 0x17600083b680b7))) (q (q (w 0x1c5202fc0010dc9 0x410040618002 0x19600086f880c7 0x5aa033c00102dd) (w 0x40be40698002 0x1be00080c880d7 0x712000c0010925 0xf4325401d803a)) (q (w 0x11a44e7403d8cea 0x23c0c482ad053e 0xd640cf89e3106a 0x6fc31b40738aa2) (w 0x15401f82b10292 0x1c1ba8403003e 0x10c33c80730d02 0x177a02ac0070282))))))) (q (q (q (q (q (q (w 0xf2039c35908d2 0xfa01ec67500aa 0x156003801f0806 0x23ca01ec03d0ced) (w 0xaf421980210276 0x41d983d906a6 0x192c02f8047005a 0x1ca000c007007a)) (q (w 0x8240128681033e 0xd4c39182ed0422 0xf427680010282 0x712000c6770cea) (w 0xac0bd402180d2 0x9740318786804b 0x1faa015c6750002 0xac2cc867500c6))) (q (q (w 0x4031805d0002 0x184021864a8057 0xae003802b0002 0x14c13d87130d01) (w 0x16c1ec802b0f0e 0xec41ba800f0062 0x633a86770002 0x6dc035801d0089)) (q (w 0xe433f401d8652 0x1c33c402b8002 0x115c2168018805b 0x103c22586b1053a) (w 0xc601680198aa2 0x1b431b814300e1 0x19f4032867b003a 0x401580310c96)))) (q (q (q (w 0x7400d8000803b 0x174340401b8056 0x214200ec01b00c6 0x1cb4024852500ce) (w 0x1c03183bf00be 0x116a018c25d0c96 0x19ec4db80510baa 0x240d68551081e)) (q (w 0x19f400080310282 0x5ea00dc01d0036 0x130c012401d8986 0x100c0118037071e) (w 0x1bc00e4023800e 0x14ac299802f001a 0x1c00f840300aa 0x4401386a5028e))) (q (q (w 0x1a0400886570002 0x102008c0010036 0xf1c1cd846f02ba 0x103c1b8870303be) (w 0x5040d9401d8896 0x140427985a2803f 0x155c0ef801d0122 0x26440c86e3003e)) (q (w 0x81408c80950b6e 0x1c0a0840f0d3a 0x3c1e08022803b 0x40748391003a) (w 0x4008801d022e 0x67405c40118036 0x103c2a8842d0742 0x644f18004803b))))) (q (q (q (q (w 0x7415186791342 0xe8435885b7085a 0x1c2a88001081e 0x4600880058036) (w 0x1a0432580350cf9 0x13c02b40198022 0x4400080190d02 0x9a414b4005800a)) (q (w 0x1544207896f1012 0x14000802d094a 0x13409b40118056 0x1427680010722) (w 0x19ea00cc0070022 0x64004840f0f76 0x600080050022 0x170428f83710c61))) (q (q (w 0x162d4803b02c6 0x12c000c0010ced 0x75452d40098cea 0x10a41908281137e) (w 0x15444f180090002 0xe1c0104011805a 0x14cc2978115001a 0x9ec01f81290a4a)) (q (w 0x6e400880330cf6 0x4007814b07ee 0xb42a889e30012 0x19fc0048039000e) (w 0x9ec007800a8033 0x7601c80088037 0x9ec220806f11dd 0x443a98033080e)))) (q (q (q (w 0xfdc00a81b90a66 0xb42a889e305fe 0x2402f8001077a 0x4135814f000e) (w 0x192a008c019003a 0x44000801f856a 0x7fc04a80048023 0xb4225832102a6)) (q (w 0x177c2ed80090aa2 0x16dc0098554800b 0xa041908153000a 0x278c00084290f9e) (w 0x16004802d0aa2 0x9ec0058533007d 0x52c1fb800f0066 0x242a889e30002))) (q (q (w 0x9ac0028007005a 0x6400e801101d2 0x340ed817a800b 0x1c007812b00de) (w 0x16002867e8013 0x12004c5330011 0xc4a002c00101b6 0x1433e400b802e)) (q (w 0x18dc07d8002800b 0x9ec007814b0c5e 0xa843e189a107b2 0x13b42ca80010cf2) (w 0x14f400e8563000a 0x18c33f4003800e 0x4602e800d8006 0x282a001c0030cfd)))))) (q (q (q (w 0xe3c02c82b102b2 0x141fb800f002a 0x3400180010776 0x3601680110d02) (w 0x40018029003d 0x7742c7800a8007 0x14276826b0776 0x3402e80070002)) (q (w 0x22005c00301d2 0xfdc00a827b0296 0xeec34080051012 0x34005802d0002) (w 0xfdc0a5803e8013 0x202413d801b0a66 0x2c340800904d6 0xb4006800301d2))) (w 0x380050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h91 h96 h100 h106 h122 h127 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691746 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1170 85),(R u106 (R u78 Z2373 78) 106),Z3668⟩,⟨(R u79 Z331 79),Z1507,Z2642,(R (R Z4063 u27 27) u91 91)⟩,⟨Z603,(R u37 Z1908 37),Z2888,Z603⟩,⟨Z943,(R u106 Z2152 106),(R u63 Z3227 63),Z943⟩⟩,⟨⟨(R u65 Z65 65),Z1218,(R u79 Z2417 79),Z3816⟩,⟨(R u65 Z446 65),(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2698 u100 100),Z4151⟩,⟨(R u78 Z712 78),(R u37 Z1960 37),(R u121 Z2935 121),(R u78 Z712 78)⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2483,Z3914⟩,⟨(R u106 (R u78 Z498 78) 106),(R u36 Z1770 36),Z2793,(R u106 (R u78 Z498 78) 106)⟩,⟨(R u32 Z796 32),(R u101 Z1999 101),Z3096,(R u32 Z796 32)⟩,⟨(R u85 Z1060 85),(R Z2274 u100 100),Z3430,(R u85 Z1060 85)⟩⟩,⟨⟨Z172,Z1436,Z2586,Z4026⟩,⟨(R u79 Z545 79),(R u36 Z1825 36),Z2838,(R u79 Z545 79)⟩,⟨Z898,Z2047,(R (R Z3155 u117 117) u127 127),Z898⟩,⟨(R u85 Z1111 85),(R (R Z2352 u14 14) u42 42),Z3525,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1191 32),Z2383,Z3742⟩,⟨(R u79 Z346 79),Z1518,Z2646,Z4129⟩,⟨Z615,(R u37 Z1914 37),Z2907,Z615⟩,⟨(R (R Z958 u17 17) u27 27),(R (R u106 Z2166 106) u122 122),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R Z958 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2435,Z3823⟩,⟨Z462,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2766,Z4165⟩,⟨(R u78 Z720 78),(R u37 Z1971 37),(R u121 Z2939 121),(R u78 Z720 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2220,Z3325,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),Z1316,Z2487,Z3923⟩,⟨(R u78 Z502 78),(R u36 Z1775 36),Z2798,(R u78 Z502 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z2016 36),(R Z3101 u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1078 21),(R u37 Z2284 37),Z3475,(R u21 Z1078 21)⟩⟩,⟨⟨Z179,(R (R Z1443 u91 91) u96 96),(R Z2592 u122 122),Z4032⟩,⟨Z565,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u127 127),Z565⟩,⟨(R Z906 u17 17),Z2057,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),Z2358,Z3557,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1197 32),(R u63 Z2390 63),Z3749⟩,⟨Z404,(R u78 Z1543 78),Z2678,Z4134⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1934 101),Z2911,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z969,Z2170,Z3304,Z969⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u78 Z486 78),Z1712,Z2770,(R u78 Z486 78)⟩,⟨(R u79 Z772 79),(R u101 Z1985 101),(R u121 Z2943 121),(R u79 Z772 79)⟩,⟨Z1037,(R u106 Z2252 106),Z3385,Z1037⟩⟩,⟨⟨(R u36 Z150 36),Z1328,Z2541,Z3932⟩,⟨Z512,Z1808,Z2806,Z512⟩,⟨(R u79 Z812 79),Z2026,(R u63 (R u57 Z3106 57) 63),(R u79 Z812 79)⟩,⟨(R u21 Z1083 21),(R u101 Z2310 101),Z3501,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1470 u157 157),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4046⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2863,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z924,(R u57 Z2076 57),Z3188,Z924⟩,⟨(R u21 Z1144 21),(R u78 Z2365 78),Z3635,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1202 32),Z2409,Z3756⟩,⟨(R u1 Z420 1),(R Z1548 u96 96),Z2686,Z4144⟩,⟨(R u78 Z651 78),(R u101 Z1939 101),(R u57 Z2926 57),(R u78 Z651 78)⟩,⟨(R (R Z984 u81 81) u91 91),Z2188,(R (R Z3314 u96 96) u127 127),(R (R Z984 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z104 1),Z1293,Z2471,Z3908⟩,⟨(R u106 (R u78 Z492 78) 106),(R u106 Z1755 106),(R Z2778 u53 53),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u79 Z776 79),(R u101 Z1995 101),(R u121 Z3028 121),(R u79 Z776 79)⟩,⟨Z1041,Z2259,Z3420,Z1041⟩⟩,⟨⟨(R u36 Z157 36),(R Z1339 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3938⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1813 u97 97) u100 100),(R u63 Z2815 63),(R (R Z538 u15 15) u27 27)⟩,⟨Z883,Z2031,(R u63 (R u57 Z3118 57) 63),Z883⟩,⟨(R u85 Z1107 85),Z2329,Z3519,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1496,Z2630,(R (R Z4057 u27 27) u91 91)⟩,⟨Z596,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2881 u52 52) u64 64) u184 184),Z596⟩,⟨(R Z930 u81 81),(R u121 (R u106 Z2100 106) 121),(R Z3207 u122 122),(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2369,Z3661,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1182,(R u106 (R u78 Z2374 78) 106),Z3670⟩,⟨(R u79 Z334 79),(R u32 Z1511 32),Z2643,Z4124⟩,⟨Z612,(R u37 Z1910 37),Z2893,Z612⟩,⟨Z946,(R u106 Z2154 106),(R u63 Z3231 63),Z946⟩⟩,⟨⟨(R u65 Z67 65),Z1221,(R u79 Z2421 79),Z3817⟩,⟨(R u65 Z449 65),(R u32 Z1609 32),Z2753,Z4152⟩,⟨(R u78 Z713 78),(R u37 Z1961 37),(R u121 Z2936 121),(R u78 Z713 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2217,Z3321,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2484,Z3915⟩,⟨Z499,(R u36 Z1771 36),Z2794,Z499⟩,⟨(R u32 Z797 32),(R u101 Z2000 101),Z3097,(R u32 Z797 32)⟩,⟨(R u85 Z1066 85),Z2276,Z3443,(R u85 Z1066 85)⟩⟩,⟨⟨Z173,Z1440,(R Z2588 u122 122),Z4027⟩,⟨Z547,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2839,Z547⟩,⟨Z899,Z2051,Z3158,Z899⟩,⟨(R u85 Z1112 85),(R (R Z2354 u14 14) u42 42),Z3545,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1193 32),(R u63 Z2385 63),Z3743⟩,⟨Z400,(R u78 Z1532 78),Z2674,Z4130⟩,⟨Z616,(R Z1931 u166 166),Z2908,Z616⟩,⟨(R (R Z960 u17 17) u27 27),(R (R u106 Z2167 106) u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R Z960 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2437,Z3825⟩,⟨Z473,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2767,Z473⟩,⟨(R u78 Z723 78),(R u37 Z1972 37),(R u121 Z2940 121),(R u78 Z723 78)⟩,⟨Z1017,Z2221,Z3326,Z1017⟩⟩,⟨⟨Z139,Z1319,(R u57 Z2490 57),(R (R Z3924 u27 27) u91 91)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1782,(R Z2802 u117 117),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z2017 36),(R Z3102 u122 122),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1079 21),(R u37 Z2291 37),Z3491,(R u21 Z1079 21)⟩⟩,⟨⟨Z181,(R (R Z1445 u91 91) u96 96),(R Z2593 u122 122),(R (R Z4034 u27 27) u91 91)⟩,⟨Z566,(R u37 Z1873 37),(R (R Z2858 u117 117) u127 127),Z566⟩,⟨Z920,(R Z2058 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190),Z920⟩,⟨(R u21 Z1133 21),(R u78 Z2359 78),Z3560,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1199 32),(R u63 Z2394 63),Z3752⟩,⟨Z405,Z1544,Z2680,Z4137⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1936 101),(R u57 Z2923 57),(R u79 (R u78 Z645 78) 79)⟩,⟨Z972,Z2181,Z3307,Z972⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3895⟩,⟨Z488,(R u36 Z1724 36),Z2771,Z488⟩,⟨(R u79 Z773 79),(R u101 Z1986 101),(R u121 Z2944 121),(R u79 Z773 79)⟩,⟨Z1038,(R u106 Z2253 106),Z3390,Z1038⟩⟩,⟨⟨(R u36 Z151 36),(R Z1336 u122 122),Z2560,Z3933⟩,⟨Z516,Z1809,(R u63 Z2811 63),Z516⟩,⟨(R u78 Z814 78),(R u36 Z2028 36),(R u57 Z3111 57),(R u78 Z814 78)⟩,⟨(R u21 Z1085 21),(R u101 Z2316 101),Z3505,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1475 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4047⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1889 101),Z2869,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z925,(R u57 Z2080 57),Z3198,Z925⟩,⟨(R Z1154 u151 151),(R u106 Z2366 106),Z3639,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1205,(R u79 Z2412 79),Z3767⟩,⟨(R u1 Z421 1),Z1553,Z2688,Z4145⟩,⟨(R u78 Z654 78),(R u101 Z1941 101),(R u57 Z2927 57),(R u78 Z654 78)⟩,⟨Z989,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u127 127),Z989⟩⟩,⟨⟨(R Z113 u131 131),Z1296,Z2477,Z3909⟩,⟨(R u106 Z495 106),(R u106 Z1758 106),Z2790,(R u106 Z495 106)⟩,⟨Z777,(R u101 Z1996 101),(R u121 Z3039 121),Z777⟩,⟨(R u21 Z1044 21),(R u106 Z2261 106),Z3424,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1340 u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z4018 u27 27) u91 91)⟩,⟨(R u79 Z539 79),(R (R Z1814 u97 97) u100 100),(R u63 Z2823 63),(R u79 Z539 79)⟩,⟨Z894,Z2035,(R u121 Z3137 121),Z894⟩,⟨(R u85 Z1108 85),Z2332,Z3521,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1500,Z2636,(R (R Z4058 u27 27) u91 91)⟩,⟨Z599,Z1905,(R (R (R Z2884 u52 52) u64 64) u184 184),Z599⟩,⟨(R Z932 u81 81),(R u121 Z2102 121),(R Z3209 u122 122),(R Z932 u81 81)⟩,⟨(R u85 Z1167 85),(R u78 Z2370 78),Z3663,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1187 32),(R u78 Z2375 78),Z3689⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),Z2644,Z4125⟩,⟨Z613,(R u37 Z1911 37),Z2897,Z613⟩,⟨Z955,(R u106 Z2158 106),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z955⟩⟩,⟨⟨(R u65 Z68 65),Z1224,(R u79 Z2426 79),Z3820⟩,⟨Z455,(R u32 Z1614 32),Z2764,Z4162⟩,⟨(R u78 Z717 78),(R u37 Z1969 37),(R u121 Z2937 121),(R u78 Z717 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2218,Z3322,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2485,Z3916⟩,⟨(R u106 Z500 106),(R u36 Z1773 36),Z2796,(R u106 Z500 106)⟩,⟨(R (R Z799 u14 14) u15 15),Z2009,(R Z3099 u122 122),(R (R Z799 u14 14) u15 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2278 37),Z3445,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z175,(R (R Z1441 u91 91) u96 96),(R Z2589 u122 122),Z4030⟩,⟨(R u79 Z551 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2842,(R u79 Z551 79)⟩,⟨Z901,Z2052,Z3178,Z901⟩,⟨Z1129,(R (R Z2355 u14 14) u42 42),Z3546,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1195,Z2387,Z3746⟩,⟨Z402,Z1533,Z2675,Z4131⟩,⟨Z617,(R u101 Z1932 101),Z2909,Z617⟩,⟨(R (R Z962 u17 17) u27 27),(R (R u106 Z2168 106) u122 122),Z3301,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨Z87,(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2768,(R (R Z481 u14 14) u42 42)⟩,⟨(R u79 Z761 79),(R u37 Z1974 37),(R u121 Z2941 121),(R u79 Z761 79)⟩,⟨Z1020,Z2222,Z3327,Z1020⟩⟩,⟨⟨Z141,Z1325,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3930⟩,⟨(R u106 (R u78 Z504 78) 106),Z1785,(R Z2803 u117 117),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u79 Z808 79),(R u36 Z2022 36),(R Z3104 u122 122),(R u79 Z808 79)⟩,⟨(R u21 Z1080 21),(R Z2299 u173 173),Z3495,(R u21 Z1080 21)⟩⟩,⟨⟨Z184,(R u21 Z1449 21),Z2594,Z4041⟩,⟨Z567,(R u37 Z1875 37),Z2859,Z567⟩,⟨Z922,(R Z2060 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z922⟩,⟨(R u21 Z1140 21),(R u106 Z2361 106),Z3613,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1200 32),(R u63 Z2399 63),Z3753⟩,⟨Z406,(R u78 Z1545 78),Z2682,Z4138⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1937 101),(R u57 Z2924 57),(R u79 (R u78 Z647 78) 79)⟩,⟨Z981,Z2183,(R (R Z3312 u96 96) u127 127),Z981⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1282 u81 81) u91 91),Z2464,Z3901⟩,⟨(R u106 Z489 106),(R u36 Z1728 36),(R Z2776 u53 53),(R u106 Z489 106)⟩,⟨(R u79 Z774 79),(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122),(R u79 Z774 79)⟩,⟨Z1039,Z2255,Z3412,Z1039⟩⟩,⟨⟨Z155,(R Z1337 u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3936⟩,⟨Z521,Z1810,Z2812,Z521⟩,⟨(R u78 Z816 78),(R u36 Z2029 36),(R u57 Z3112 57),(R u78 Z816 78)⟩,⟨(R Z1102 u150 150),(R u101 Z2317 101),Z3506,(R Z1102 u150 150)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1481 85),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4055 u27 27) u91 91)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1891 101),Z2875,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z927,(R u121 (R u106 Z2093 106) 121),Z3204,Z927⟩,⟨(R u85 Z1156 85),(R u106 Z2367 106),Z3641,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1214,Z2413,Z3773⟩,⟨(R u65 Z434 65),(R u63 (R u32 Z1557 32) 63),Z2691,Z4146⟩,⟨(R u78 Z705 78),Z1957,(R u57 Z2928 57),(R u78 Z705 78)⟩,⟨Z992,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317,Z992⟩⟩,⟨⟨(R u65 Z116 65),Z1305,Z2478,Z3910⟩,⟨(R u78 Z496 78),(R (R Z1761 u97 97) u100 100),Z2791,(R u78 Z496 78)⟩,⟨(R u32 Z794 32),(R u101 Z1997 101),Z3052,(R u32 Z794 32)⟩,⟨(R u21 Z1046 21),(R u106 Z2262 106),Z3427,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1434,Z2579,Z4024⟩,⟨Z542,(R u36 Z1819 36),(R u63 Z2824 63),Z542⟩,⟨Z896,Z2045,(R u121 Z3138 121),Z896⟩,⟨(R u85 Z1109 85),Z2343,Z3522,(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u32 Z1501 32),Z2639,(R (R Z4061 u27 27) u91 91)⟩,⟨Z600,(R u37 Z1906 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z600⟩,⟨(R Z934 u81 81),(R u121 Z2106 121),(R Z3210 u122 122),(R Z934 u81 81)⟩,⟨(R u85 Z1168 85),(R u78 Z2371 78),Z3665,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1189,Z2382,Z3694⟩,⟨(R u79 Z344 79),(R u32 Z1515 32),Z2645,Z4126⟩,⟨Z614,(R u37 Z1913 37),Z2901,Z614⟩,⟨(R (R Z957 u17 17) u27 27),(R (R u106 Z2164 106) u122 122),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R Z2429 u127 127),Z3821⟩,⟨Z459,(R u32 Z1620 32),Z2765,Z4163⟩,⟨(R u78 Z719 78),(R u37 Z1970 37),(R u121 Z2938 121),(R u78 Z719 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2219,Z3323,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1315,Z2486,Z3922⟩,⟨(R u106 Z501 106),(R u36 Z1774 36),Z2797,(R u106 Z501 106)⟩,⟨(R u79 (R u78 Z804 78) 79),Z2011,(R Z3100 u122 122),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1077 21),(R u37 Z2281 37),Z3447,(R u21 Z1077 21)⟩⟩,⟨⟨Z178,(R (R Z1442 u91 91) u96 96),(R Z2591 u122 122),Z4031⟩,⟨(R u79 Z556 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2851,(R u79 Z556 79)⟩,⟨Z903,Z2053,(R (R (R Z3179 u58 58) u64 64) u190 190),Z903⟩,⟨(R u21 Z1130 21),(R u106 Z2356 106),Z3555,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1196 32),(R u63 Z2388 63),Z3747⟩,⟨Z403,(R u78 Z1536 78),Z2677,Z4133⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1933 101),Z2910,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z968,(R (R u106 Z2169 106) u122 122),Z3302,Z968⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1256 u17 17) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3866⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2769,(R (R Z484 u14 14) u42 42)⟩,⟨(R u79 Z771 79),(R Z1983 u167 167),(R u121 Z2942 121),(R u79 Z771 79)⟩,⟨Z1024,(R u106 Z2250 106),Z3328,Z1024⟩⟩,⟨⟨Z149,Z1326,(R u121 Z2516 121),Z3931⟩,⟨(R u106 Z505 106),(R Z1791 u33 33),(R Z2804 u117 117),(R u106 Z505 106)⟩,⟨(R u79 Z810 79),(R u36 Z2023 36),Z3105,(R u79 Z810 79)⟩,⟨(R u21 Z1081 21),(R u101 Z2304 101),Z3500,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1458 21),Z2613,Z4043⟩,⟨Z576,(R u37 Z1879 37),Z2862,Z576⟩,⟨Z923,Z2064,Z3186,Z923⟩,⟨(R u21 Z1142 21),(R u106 (R u78 Z2362 78) 106),Z3632,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1201,(R Z2404 u15 15),Z3755⟩,⟨(R u1 Z408 1),(R u78 Z1546 78),Z2684,Z4141⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1938 101),(R u57 Z2925 57),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z983 u81 81) u91 91),Z2185,(R (R Z3313 u96 96) u127 127),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2468,(R (R Z3902 u27 27) u91 91)⟩,⟨(R u78 Z491 78),(R (R Z1737 u33 33) u42 42),(R Z2777 u53 53),(R u78 Z491 78)⟩,⟨(R u79 Z775 79),(R u101 Z1988 101),(R u121 Z3027 121),(R u79 Z775 79)⟩,⟨Z1040,Z2256,Z3417,Z1040⟩⟩,⟨⟨(R u36 Z156 36),(R Z1338 u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3937⟩,⟨(R (R Z533 u15 15) u27 27),Z1811,(R u63 Z2814 63),(R (R Z533 u15 15) u27 27)⟩,⟨(R u78 Z818 78),(R u36 Z2030 36),(R u63 (R u57 Z3117 57) 63),(R u78 Z818 78)⟩,⟨(R u85 Z1104 85),Z2325,Z3517,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u85 Z1487 85),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4056 u27 27) u91 91)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1895 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z929,(R u121 (R u106 Z2096 106) 121),(R Z3205 u122 122),Z929⟩,⟨(R u85 Z1159 85),(R u106 (R u78 Z2368 78) 106),Z3649,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1215,(R u79 Z2415 79),Z3810⟩,⟨(R u65 Z440 65),(R u63 (R u32 Z1562 32) 63),(R Z2696 u100 100),Z4150⟩,⟨(R u78 Z709 78),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z709 78)⟩,⟨Z1001,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318,Z1001⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2482,Z3911⟩,⟨(R u78 Z497 78),Z1765,Z2792,(R u78 Z497 78)⟩,⟨Z795,(R u101 Z1998 101),Z3088,Z795⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2265 106),Z3428,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z161 36),Z1435,Z2583,Z4025⟩,⟨(R u79 Z543 79),(R u36 Z1822 36),(R Z2829 u53 53),(R u79 Z543 79)⟩,⟨Z897,Z2046,(R u121 Z3150 121),Z897⟩,⟨(R u85 Z1110 85),(R (R Z2351 u14 14) u42 42),Z3524,(R u85 Z1110 85)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R u32 Z1504 32),Z2641,(R (R Z4062 u27 27) u91 91)⟩,⟨Z601,(R u37 Z1907 37),Z2887,Z601⟩,⟨Z936,(R u121 Z2109 121),(R u63 Z3226 63),Z936⟩,⟨(R u85 Z1169 85),(R u106 Z2372 106),Z3666,(R u85 Z1169 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
