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
private def s2651560 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833321) (lf 68727060930661) (lf 15301640288)) (node (lf 13892722831) (lf 8389107765) (lf 1153058410315186392) (lf 13892722831)) (node (lf 7969822190145161576596) (lf 1695823) (lf 3293515) (lf 7969822190145161576596)) (node (lf 127004935774343) (lf 6510338139) (lf 1925283) (lf 127004935774343))) (node (node (lf 2483200005) (lf 32988906012692) (lf 132507192058063) (lf 16107143280)) (node (lf 29138736029701) (lf 4161241136) (lf 8255299647) (lf 29138736029701)) (node (lf 2214797329) (lf 14966972559) (lf 3252619) (lf 2214797329)) (node (lf 8560081976655523119240) (lf 8634112179769926238370) (lf 11275305000) (lf 8560081976655523119240))) (node (node (lf 4765048839) (lf 12819259559) (lf 9445818464107210014896) (lf 4765048839)) (node (lf 1220741) (lf 11953832472922519257092) (lf 3326211) (lf 1220741)) (node (lf 1859747) (lf 14027440272) (lf 10939990040) (lf 1859747)) (node (lf 7315234853) (lf 56631426072614) (lf 786499) (lf 7315234853))) (node (node (lf 22541666230281) (lf 136901614182553) (lf 1859763) (lf 22541666230281)) (node (lf 14429642899) (lf 1035941177349128326) (lf 3309867) (lf 14429642899)) (node (lf 125905424130181) (lf 122610110881991) (lf 12080021539) (lf 125905424130181)) (node (lf 12819243183) (lf 136905372803301) (lf 786504) (lf 12819243183)))) (node (node (node (lf 1204357) (lf 1080961229026328744) (lf 68726792429613) (lf 16107044960)) (node (lf 7674566190327676371080) (lf 12685107381) (lf 2056315) (lf 7674566190327676371080)) (node (lf 1269787) (lf 6375989319) (lf 3260753) (lf 1269787)) (node (lf 1384489) (lf 6376087639) (lf 1015843) (lf 1384489))) (node (node (lf 11074084997) (lf 101716973625493) (lf 1974385) (lf 11074084997)) (node (lf 99516071190675) (lf 1597507) (lf 8188051518) (lf 99516071190675)) (node (lf 1319065) (lf 62128917192783) (lf 10939924496) (lf 1319065)) (node (lf 10994736881380318609442) (lf 59380406698052) (lf 117659824472116) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 1107989974287270054) (lf 9445818463007429755056) (lf 11208351879)) (node (lf 47830433718291) (lf 1630279) (lf 3211543) (lf 47830433718291)) (node (lf 29139809902597) (lf 1761491) (lf 13087473688) (lf 29139809902597)) (node (lf 12684992677) (lf 131407143297191) (lf 15435874371) (lf 12684992677))) (node (node (lf 84122371432583) (lf 4094124083) (lf 16712130775) (lf 84122371432583)) (node (lf 1761431) (lf 43985364631620) (lf 3227955) (lf 1761431)) (node (lf 6641602578041397330052) (lf 9076798002144061571222) (lf 1597603) (lf 6641602578041397330052)) (node (lf 16040583343) (lf 1080992019110461608) (lf 1925192) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 11289668610479358230546) (lf 131957302050988) (lf 131956697071716)) (node (lf 1543675923) (lf 516143) (lf 1007707) (lf 1543675923)) (node (lf 12550627475) (lf 7449731087) (lf 3309923) (lf 12550627475)) (node (lf 22542538801160) (lf 14967029966) (lf 13087604776) (lf 22542538801160))) (node (node (lf 13221798021) (lf 828761849185206420) (lf 62129789829168) (lf 13221798021)) (node (lf 12147925139) (lf 811075) (lf 3162371) (lf 12147925139)) (node (lf 1335331) (lf 62128917192777) (lf 9664266256) (lf 1335331)) (node (lf 1925295) (lf 1062977070778040516) (lf 12080472116) (lf 1925295))) (node (node (lf 13356032135) (lf 1107989973884518550) (lf 811091) (lf 13356032135)) (node (lf 10268893331) (lf 47833655336967) (lf 3227941) (lf 10268893331)) (node (lf 55528894275589) (lf 118761350267028) (lf 125354526933016) (lf 55528894275589)) (node (lf 15906218125) (lf 9076870068535266164902) (lf 1925315) (lf 15906218125))) (node (node (lf 92918464454789) (lf 12550824091) (lf 2023639) (lf 92918464454789)) (node (lf 13745439023113) (lf 876621) (lf 3195205) (lf 13745439023113)) (node (lf 56628003282983) (lf 16711885015) (lf 14362632278) (lf 56628003282983)) (node (lf 62125695688745) (lf 909419) (lf 14362083414) (lf 62125695688745)))) (node (node (node (lf 873787397950718084) (lf 1532083) (lf 7584211023) (lf 15436054630)) (node (lf 10403094675) (lf 4228358177) (lf 68727664902204) (lf 10403094675)) (node (lf 999903581619568782) (lf 14966972615) (lf 3211631) (lf 999903581619568782)) (node (lf 128104984289447) (lf 6510215200) (lf 125355600674856) (lf 128104984289447))) (node (node (lf 2617319431) (lf 12819308711) (lf 132507192107185) (lf 2617319431)) (node (lf 99516071190661) (lf 1859779) (lf 3227907) (lf 99516071190661)) (node (lf 811043) (lf 101553901283135817486237712) (lf 126453501706256) (lf 811043)) (node (lf 3288703013) (lf 1892455) (lf 589891) (lf 3288703013))) (node (node (lf 40134925950983) (lf 12416524441) (lf 2056439) (lf 40134925950983)) (node (lf 14429659287) (lf 127008023109831) (lf 3162411) (lf 14429659287)) (node (lf 95119098552453) (lf 51682885648454) (lf 131951596797976) (lf 95119098552453)) (node (lf 4228243495) (lf 128108608659625) (lf 16644595832) (lf 4228243495))) (node (node (lf 9731940485) (lf 4094124085) (lf 141303956185305) (lf 9731940485)) (node (lf 17593863946248) (lf 15705161922) (lf 3293511) (lf 17593863946248)) (node (lf 11745435815) (lf 6376087579) (lf 15435874339) (lf 11745435815)) (node (lf 91882494582086001678942224) (lf 1958123) (lf 15772336214) (lf 91882494582086001678942224))))) (node (node (node (node (lf 548871) (lf 132503030833297) (lf 68727060930637) (lf 15435874400)) (node (lf 927837190414786694) (lf 8389107757) (lf 1153058410315186360) (lf 927837190414786694)) (node (lf 7969822186296669536392) (lf 5436465223) (lf 3342667) (lf 7969822186296669536392)) (node (lf 15503581351) (lf 53332690001999) (lf 16107044899) (lf 15503581351))) (node (node (lf 4630683653) (lf 29140413874196) (lf 132507192058031) (lf 16644014200)) (node (lf 1243006692703223812) (lf 4161241120) (lf 7449862207) (lf 1243006692703223812)) (node (lf 53328528744465) (lf 1712209) (lf 3187075) (lf 53328528744465)) (node (lf 8560118005452542083208) (lf 1876069) (lf 12080144436) (lf 8560118005452542083208))) (node (node (lf 10134560903) (lf 12819161239) (lf 8892402629997261095088) (lf 10134560903)) (node (lf 1482901) (lf 11953940561512599404548) (lf 3350935) (lf 1482901)) (node (lf 1351717) (lf 1728595) (lf 92369177608216) (lf 1351717)) (node (lf 7315365933) (lf 60480052314150) (lf 1597536) (lf 7315365933))) (node (node (lf 40133852274697) (lf 1116994424494424216) (lf 1728691) (lf 40133852274697)) (node (lf 14429642899) (lf 44535120453701) (lf 3326251) (lf 14429642899)) (node (lf 99517413499013) (lf 119311441649815) (lf 12080930868) (lf 99517413499013)) (node (lf 11879702671) (lf 132506789388457) (lf 15301640264) (lf 11879702671)))) (node (node (node (lf 1335429) (lf 1466419) (lf 110016382146554406048989228) (lf 1015904)) (node (lf 7674638256168252850316) (lf 12685058221) (lf 1024123) (lf 7674638256168252850316)) (node (lf 155037179535378) (lf 7449731143) (lf 3211615) (lf 155037179535378)) (node (lf 26940786663461) (lf 6376054863) (lf 1335420) (lf 26940786663461))) (node (node (lf 13221568645) (lf 103915996881045) (lf 62129856946257) (lf 13221568645)) (node (lf 10268876947) (lf 565315) (lf 7382745150) (lf 10268876947)) (node (lf 1319057) (lf 53331750395977) (lf 98965710602256) (lf 1319057)) (node (lf 1433773) (lf 59380406698020) (lf 12080382004) (lf 1433773))) (node (node (lf 13355835527) (lf 1107989974287270038) (lf 1007715) (lf 13355835527)) (node (lf 47830433718279) (lf 47834058006599) (lf 3227927) (lf 47830433718279)) (node (lf 55528894308389) (lf 1728659) (lf 10201137176) (lf 55528894308389)) (node (lf 11611185293) (lf 9076870068535266394310) (lf 15436636262) (lf 11611185293))) (node (node (lf 92918464454791) (lf 4501284810151336230938) (lf 2040055) (lf 92918464454791)) (node (lf 14429642887) (lf 40136872591368) (lf 3277117) (lf 14429642887)) (node (lf 8412490009117514285188) (lf 9076770979996205891734) (lf 589859) (lf 8412490009117514285188)) (node (lf 8781505959783715618958) (lf 1117020816129425576) (lf 16107044936) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 1482931) (lf 130307833233580) (lf 15301836900)) (node (lf 3422724115) (lf 1564859) (lf 1007675) (lf 3422724115)) (node (lf 855771900466610318) (lf 4058707078566841466894) (lf 3178861) (lf 855771900466610318)) (node (lf 26391030841352) (lf 6510329936) (lf 11274879016) (lf 26391030841352))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 62129789599792) (lf 7231862348606289805445)) (node (lf 10268876933) (lf 1614019) (lf 3187075) (lf 10268876933)) (node (lf 303139) (lf 53331750363153) (lf 117657408552976) (lf 303139)) (node (lf 1532067) (lf 1062977070778040484) (lf 15772057652) (lf 1532067))) (node (node (lf 1122313) (lf 12416622761) (lf 811059) (lf 1122313)) (node (lf 10268893331) (lf 56629748359175) (lf 3326245) (lf 10268893331)) (node (lf 88255274378863047984037892) (lf 1761367) (lf 126454038577176) (lf 88255274378863047984037892)) (node (lf 3288719399) (lf 9076870067985174806694) (lf 16107044931) (lf 3288719399))) (node (node (lf 92919001325701) (lf 16845856923) (lf 2039929) (lf 92919001325701)) (node (lf 18143619751945) (lf 12175328519692063703106) (lf 3227973) (lf 18143619751945)) (node (lf 56627600613383) (lf 14564384921) (lf 1335392) (lf 56627600613383)) (node (lf 3288703017) (lf 876643) (lf 125358687682646) (lf 3288703017)))) (node (node (node (lf 1089541) (lf 1466515) (lf 7449927759) (lf 16108052592)) (node (lf 7748434236364146507923) (lf 4228259873) (lf 8389607484) (lf 7748434236364146507923)) (node (lf 999903581619536014) (lf 16040714439) (lf 3244399) (lf 999903581619536014)) (node (lf 101716705222793) (lf 6913040483) (lf 11275165736) (lf 101716705222793))) (node (node (lf 4764803079) (lf 12819308695) (lf 141303419363505) (lf 4764803079)) (node (lf 10268876933) (lf 1613893) (lf 3252619) (lf 10268876933)) (node (lf 1351843) (lf 101553901350691461298487312) (lf 15771762704) (lf 1351843)) (node (lf 4094042157) (lf 61029808136231) (lf 1597512) (lf 4094042157))) (node (node (lf 22541666164741) (lf 16711622825) (lf 2023635) (lf 22541666164741)) (node (lf 10268893319) (lf 118211393151111) (lf 3195179) (lf 10268893319)) (node (lf 125905692598437) (lf 51682885648406) (lf 10201563160) (lf 125905692598437)) (node (lf 7449468967) (lf 136905372803303) (lf 1015875) (lf 7449468967))) (node (node (lf 11611021453) (lf 8389107771) (lf 141303956185273) (lf 11611021453)) (node (lf 17593863929864) (lf 5436448837) (lf 3162443) (lf 17593863929864)) (node (lf 127005338443943) (lf 549490837693284378) (lf 15436374118) (lf 127005338443943)) (node (lf 132503030849705) (lf 1925347) (lf 131955757547606) (lf 132503030849705))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030800529) (lf 68727060930605) (lf 876640)) (node (lf 1187857) (lf 68723570810925) (lf 1153058410315055288) (lf 1187857)) (node (lf 7969822190145161576584) (lf 6376005711) (lf 3178833) (lf 7969822190145161576584)) (node (lf 15503515783) (lf 6510338135) (lf 16107462768) (lf 15503515783))) (node (node (lf 4630814725) (lf 32988905898004) (lf 1080995317913600174) (lf 4630814725)) (node (lf 1243022085866012676) (lf 4161142816) (lf 8188182622) (lf 1243022085866012676)) (node (lf 6509830169) (lf 53331750412361) (lf 3219847) (lf 6509830169)) (node (lf 8560118009301034123400) (lf 55531981545509) (lf 13087703092) (lf 8560118009301034123400))) (node (node (lf 11208302727) (lf 16577257623) (lf 9445818464107209818288) (lf 11208302727)) (node (lf 12147925125) (lf 15369543813) (lf 3178773) (lf 12147925125)) (node (lf 29140078370853) (lf 6107619411) (lf 98966247473176) (lf 29140078370853)) (node (lf 11879686309) (lf 128108608413863) (lf 15301640259) (lf 11879686309))) (node (node (lf 40134926016521) (lf 1531963) (lf 1126035161941164210) (lf 40134926016521)) (node (lf 1237127) (lf 40136939708425) (lf 3178801) (lf 1237127)) (node (lf 125906229502117) (lf 9076798002144061571270) (lf 1597475) (lf 125906229502117)) (node (lf 12819226791) (lf 136904835899561) (lf 15435874376) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 110016824881924623630434348) (lf 15301697636)) (node (lf 7674638256168252850312) (lf 1564735) (lf 8389615707) (lf 7674638256168252850312)) (node (lf 1269907) (lf 5302181903) (lf 3293535) (lf 1269907)) (node (lf 22542605918217) (lf 12913153249393756520526) (lf 98967321215016) (lf 22542605918217))) (node (node (lf 13221601413) (lf 846777897163571364) (lf 62129856946225) (lf 13221601413)) (node (lf 12147925139) (lf 581699) (lf 2105592) (lf 12147925139)) (node (lf 10805780625) (lf 62128917192781) (lf 9664225296) (lf 10805780625)) (node (lf 1532077) (lf 55531914428452) (lf 125356405981236) (lf 1532077))) (node (node (lf 11208417415) (lf 1107986675349635222) (lf 1007699) (lf 11208417415)) (node (lf 1252013892092182534) (lf 56630151028807) (lf 3277079) (lf 1252013892092182534)) (node (lf 55528088969221) (lf 14430134419) (lf 117657945423896) (lf 55528088969221)) (node (lf 15906218149) (lf 9076870068535266394278) (lf 1925187) (lf 15906218149))) (node (node (lf 92919001325703) (lf 16845873339) (lf 16577781975) (lf 92919001325703)) (node (lf 1253401) (lf 43985364631560) (lf 3350935) (lf 1253401)) (node (lf 8412526040113556504708) (lf 9076798002144061472918) (lf 1335368) (lf 8412526040113556504708)) (node (lf 1450033) (lf 1925227) (lf 16643981384) (lf 1450033)))) (node (node (node (lf 1335443) (lf 12550840499) (lf 1957999) (lf 15435915366)) (node (lf 5570224147) (lf 1564847) (lf 16846241978) (lf 5570224147)) (node (lf 999887088542466190) (lf 14027448519) (lf 3309933) (lf 999887088542466190)) (node (lf 26391030824968) (lf 6510329888) (lf 117659019165736) (lf 26391030824968))) (node (node (lf 1105927) (lf 846777897163456660) (lf 62129655382064) (lf 1105927)) (node (lf 12147957909) (lf 1630403) (lf 3195139) (lf 12147957909)) (node (lf 319523) (lf 62128917192721) (lf 9664462864) (lf 319523)) (node (lf 1053944579064430754) (lf 1044961022799544484) (lf 131953475846196) (lf 1053944579064430754))) (node (node (lf 22541666164743) (lf 12416622745) (lf 679987) (lf 22541666164743)) (node (lf 10268893319) (lf 56630687948871) (lf 3211559) (lf 10268893319)) (node (lf 88255274414894044026257412) (lf 52232641470535) (lf 10201423896) (lf 88255274414894044026257412)) (node (lf 4228259887) (lf 132506789404901) (lf 16107724912) (lf 4228259887))) (node (node (lf 92919001391241) (lf 9224227824150620029082) (lf 141303956300009) (lf 92919001391241)) (node (lf 17593863946260) (lf 1695939) (lf 3293509) (lf 17593863946260)) (node (lf 10846892702916925472774) (lf 16711884953) (lf 15301640227) (lf 10846892702916925472774)) (node (lf 3288670225) (lf 1007723) (lf 126458199326806) (lf 3288670225)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 7449927727) (lf 1015915)) (node (lf 1220629) (lf 4094042145) (lf 68727664902204) (lf 1220629)) (node (lf 999903581216882830) (lf 13893165199) (lf 3285391) (lf 999903581216882830)) (node (lf 128105521225897) (lf 106993846205060452603936802) (lf 15771959336) (lf 128105521225897))) (node (node (lf 2617434119) (lf 12416508055) (lf 141303419314353) (lf 2617434119)) (node (lf 12147957909) (lf 55530505183301) (lf 3260675) (lf 12147957909)) (node (lf 1368227) (lf 132505178595473) (lf 9664692240) (lf 1368227)) (node (lf 7315267629) (lf 60480052543558) (lf 14362001475) (lf 7315267629))) (node (node (lf 40133852209157) (lf 16711622809) (lf 2023603) (lf 40133852209157)) (node (lf 14429659287) (lf 127008023044231) (lf 3244331) (lf 14429659287)) (node (lf 99517145063557) (lf 47834259308566) (lf 11274616867) (lf 99517145063557)) (node (lf 7449600047) (lf 132506789404841) (lf 1597564) (lf 7449600047))) (node (node (lf 9731956871) (lf 68723570860085) (lf 141303956054201) (lf 9731956871)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3195211) (lf 6789122479188201341064)) (node (lf 11342766215) (lf 1826911) (lf 1925155) (lf 11342766215)) (node (lf 132503030849681) (lf 2056427) (lf 136353804124246) (lf 132503030849681))))) (node (node (node (node (lf 1106053) (lf 797232803100295312) (lf 68726792429645) (lf 1925216)) (node (lf 6493974569610265067656) (lf 11658900734477227950124) (lf 1121531562716496056) (lf 6493974569610265067656)) (node (lf 7969822190145161560200) (lf 7449747535) (lf 3211601) (lf 7969822190145161560200)) (node (lf 8486285992611741450374) (lf 6510338127) (lf 16644333688) (lf 8486285992611741450374))) (node (node (lf 10000343173) (lf 103916265447589) (lf 1076488969238724782) (lf 10000343173)) (node (lf 10268876947) (lf 4026925088) (lf 8188182590) (lf 10268876947)) (node (lf 6509830161) (lf 62127843434569) (lf 83572547584016) (lf 6509830161)) (node (lf 8560118009301034107016) (lf 59930162274341) (lf 12080185396) (lf 8560118009301034107016))) (node (node (lf 13355786375) (lf 855785096216887446) (lf 9445818464106941382832) (lf 13355786375)) (node (lf 1237015) (lf 125357547602052) (lf 3227925) (lf 1237015)) (node (lf 55528357437477) (lf 5839151123) (lf 10201096216) (lf 55528357437477)) (node (lf 15906250925) (lf 127008828350631) (lf 15302418532) (lf 15906250925))) (node (node (lf 40134926082057) (lf 4228358203) (lf 16712130791) (lf 40134926082057)) (node (lf 14429642887) (lf 44535120453641) (lf 3211569) (lf 14429642887)) (node (lf 125906229436549) (lf 8191327264458147414166) (lf 1335363) (lf 125906229436549)) (node (lf 11745419407) (lf 136905372803241) (lf 876616) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 132507057823917) (lf 15772450916)) (node (lf 7674638256168252833928) (lf 516155) (lf 8389615675) (lf 7674638256168252833928)) (node (lf 1532059) (lf 7449862223) (lf 3318163) (lf 1532059)) (node (lf 26391030841380) (lf 14967038159) (lf 11274838056) (lf 26391030841380))) (node (node (lf 11074183301) (lf 846777897163571348) (lf 62129722499121) (lf 11074183301)) (node (lf 1220755) (lf 680003) (lf 2105584) (lf 1220755)) (node (lf 10805780625) (lf 53331750395921) (lf 13087408144) (lf 10805780625)) (node (lf 1925293) (lf 59380406452260) (lf 126455917625396) (lf 1925293))) (node (node (lf 13355901063) (lf 1107989974287171734) (lf 1007667) (lf 13355901063)) (node (lf 1252047976952643590) (lf 56630687899719) (lf 3195163) (lf 1252047976952643590)) (node (lf 55528894341157) (lf 1777861) (lf 10201333784) (lf 55528894341157)) (node (lf 15906349229) (lf 9076843046387410583718) (lf 1597547) (lf 15906349229))) (node (node (lf 84122371432581) (lf 16845889723) (lf 2023655) (lf 84122371432581)) (node (lf 18143619768341) (lf 43985364615176) (lf 3178821) (lf 18143619768341)) (node (lf 1368103) (lf 9076798001593970114710) (lf 14362001443) (lf 1368103)) (node (lf 3288719401) (lf 893035) (lf 1015880) (lf 3288719401)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 7584211047) (lf 15772467302)) (node (lf 10134659219) (lf 4228358193) (lf 8389607532) (lf 10134659219)) (node (lf 999903581619568790) (lf 14966989007) (lf 3342701) (lf 999903581619568790)) (node (lf 97318121824421) (lf 53332622835744) (lf 11275075624) (lf 97318121824421))) (node (node (lf 1543577607) (lf 12416606375) (lf 141303419363565) (lf 1543577607)) (node (lf 1253525) (lf 1728707) (lf 3219847) (lf 1253525)) (node (lf 417827) (lf 101553310987325458780586000) (lf 125353990062096) (lf 417827)) (node (lf 1417261) (lf 1062975421309026468) (lf 12080611380) (lf 1417261))) (node (node (lf 40133852209159) (lf 16711622837) (lf 67076786634802) (lf 40133852209159)) (node (lf 1253527) (lf 98531217785703672605851654) (lf 3227943) (lf 1253527)) (node (lf 99517413531813) (lf 52232641372183) (lf 15771828248) (lf 99517413531813)) (node (lf 7449485359) (lf 136904835916005) (lf 16643981379) (lf 7449485359))) (node (node (lf 684626317392527492) (lf 1548349) (lf 141303956299961) (lf 684626317392527492)) (node (lf 13745371906056) (lf 1925327) (lf 3342661) (lf 13745371906056)) (node (lf 10847144907794593103878) (lf 136354006220952) (lf 15302156388) (lf 10847144907794593103878)) (node (lf 7583703081) (lf 1941739) (lf 14362173526) (lf 7583703081)))) (node (node (node (lf 4630585349) (lf 32988906012708) (lf 110620845065368920025317422) (lf 1925244)) (node (lf 29138736029715) (lf 34088887386144) (lf 8389492796) (lf 29138736029715)) (node (lf 1318945) (lf 16040845519) (lf 3342703) (lf 1318945)) (node (lf 8560118009301034123428) (lf 15504023779) (lf 131952670539816) (lf 8560118009301034123428))) (node (node (lf 4764917767) (lf 16577405079) (lf 9445818464107210014928) (lf 4764917767)) (node (lf 12147925125) (lf 55530236715013) (lf 3293443) (lf 12147925125)) (node (lf 1466531) (lf 16107839694) (lf 10200834072) (lf 1466531)) (node (lf 4094009381) (lf 60480052543526) (lf 14362894422) (lf 4094009381))) (node (node (lf 40134925950981) (lf 101716973658265) (lf 2056371) (lf 40134925950981)) (node (lf 1237139) (lf 963883583311200390) (lf 3260715) (lf 1237139)) (node (lf 125906229469349) (lf 51682885550102) (lf 11275624488) (lf 125906229469349)) (node (lf 11879702695) (lf 136904835915945) (lf 14362001480) (lf 11879702695))) (node (node (lf 11745239183) (lf 4094074925) (lf 136904835801273) (lf 11745239183)) (node (lf 7969714099905612644488) (lf 7315497029) (lf 3244363) (lf 7969714099905612644488)) (node (lf 15503532199) (lf 53332690034775) (lf 1335403) (lf 15503532199)) (node (lf 97318390276241) (lf 1941613) (lf 14362312790) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a312c2cf06b1 0x8d2123c24708ba 0x58e05f81630516 0x12a2127c2130495) (w 0x113425446278916 0x18ae167835e8c53 0x18b622e84610799 0x3e2317c417094d)) (q (w 0x35400c463180c6 0x116c1b6463381a2 0x8fc117436786ce 0x152c1ba85ec86db) (w 0x18d629284fc8bdb 0xd6431bc44d0949 0x142c29284ce8c73 0x33626480cc899f))) (q (q (w 0x3f2264c1570369 0x143c280463b8252 0x18f60d482f309c2 0x8ba31fc17d0499) (w 0x62320c0b1042e 0xc4431c46438162 0x130c271430d861a 0x114c1d643118352)) (q (w 0x18e609480fe89c7 0x8ba265c5210995 0x9642c646458426 0x7140da464784aa) (w 0x161c2ec80188c93 0x17661c283968b0f 0x12a2325c46f07a1 0x13840d4464d8922)))) (q (q (q (w 0x193e20b84aa89c3 0x3642b885bf0c65 0x1946238824c8c67 0x177a329c13d027e) (w 0x314321465585b2 0x1966200849e8caf 0x126a32dc34906d1 0x95c2a2465d8916)) (q (w 0x52c10f465f84ba 0x198e04e82248cc3 0xd62332c44f0935 0xcc41cb4667870a) (w 0x156c140849a8cd3 0x1532244c5450912 0x11941a183490cce 0x63a335c2c9046e))) (q (q (w 0xad417c466d8286 0x19c61a186668cdf 0x119c24383c70cd5 0x197a244c489078a) (w 0x119c2438489043a 0x4ac08d4489878a 0x10fc0e382070cd7 0x49c1cb4673888e)) (q (w 0xcc433585270ceb 0x60c11c86730ab2 0x11f41c2823d04b6 0x137429084b88cef) (w 0x7342084679800a 0x119233dc3b1076a 0x10a4257467d892a 0xc5418c86770906))))) (q (q (q (q (w 0x152c15a82df063a 0xf1423380510792 0x19de24483710a9a 0xe54084811f0231) (w 0x13f4179834506f6 0xa4420f8519096e 0x155431384a5051a 0xcac24583850a8e)) (q (w 0x904149867c8213 0xdee06385570cd6 0x156a25bc3ff0931 0xd0c1bd41098212) (w 0xd6433a835f0a4e 0x15341c282c90212 0xc6418e83010a96 0x42602882b505be))) (q (q (w 0x4221bdc2730929 0x12241b883b90cee 0x1262084c467078e 0x132411844898502) (w 0x19de162867a8993 0x8c233ec44b0755 0x9dc117467f8426 0x1a0e0a583ac8d03)) (q (w 0x26a260c4c30981 0x7240da44c3842e 0x93c118822f0526 0x195c11746858426) (w 0xa042a2865f0426 0x8640da465784ee 0x1a2619883988d0f 0x71e22381c7087d)))) (q (q (q (w 0xa8a345c3710901 0x71c209468d8502 0x49434641c7887e 0x1a3614082a6887f) (w 0x7b412b85a9024a 0x7dc0c9468f888e 0x5fc2ca869180ce 0x17ee0b7868f0bf6)) (q (w 0x1a3e033833105d9 0xb7c2ef83150bf5 0xf141e48051056a 0x1a4e03382ec8bf7) (w 0x119234ac4050931 0x4741ac834306f6 0xad416f82f70632 0x8dc16f831d0592))) (q (q (w 0xad41c28239047a 0x119c2fd83c700a2 0x4761e284670d16 0x4221bdc1f70d19) (w 0x31c07c411d823a 0xcd619a83968bf7 0xf14233811d0905 0x12ec25c8004823b)) (q (w 0x12ee08781168973 0x92a346c06705d5 0x1a1e09e81830d0e 0x119234bc2130459) (w 0x6d4343821904de 0x6a2343c183027a 0x95c33f46798cf2 0x1a6e19983988d33)))))) (q (q (q (q (q (w 0x6a234ec33105d1 0x112c1d444dd89ba 0x13fe27f82f28d3f 0x1a8614582890369) (w 0xff422f826d0991 0x1326017822e88bf 0xe5a0e4c1c9045d 0x95c34b46a3824a)) (q (w 0x12cc25880048d4b 0x8bc01786428963 0x84c12b86a10d4a 0x190e063835e8967) (w 0x12ce09e81830965 0x1a9e063809d01e9 0x3ea354c2b505bd 0x19c423246ab8142))) (q (q (w 0x1ab616283b48ce3 0x1abe15a82d905f1 0x12ca358c06701f1 0x121c1b882df05ee) (w 0x14423382b504ae 0x52c0c844b3878a 0x1ad614682a28d67 0x88235bc6650441)) (q (w 0xe141c946b98416 0x1af616486428d77 0xe5235fc4550ccd 0x80c04546c1870a) (w 0x19d619986748117 0x19c2335c66b0a7a 0x19ac1208293092a 0x17fc1c2861f0592)))) (q (q (q (w 0x17bc03380f9018e 0xf1c233831d0632 0x5fc2d08109024a 0x19ae0fb82a68483) (w 0x1abc30f82410cdd 0x19c07d42418c3e 0x11941fe866e8ce3 0xdc41a48487046e)) (q (w 0xf1c1e2846705b2 0x7b425b8442878f 0x122c0928281054e 0xf240848315095e) (w 0x1aca120c241078a 0x86c23244b780ce 0x43404d466f8696 0x86c361c0af0d5f))) (q (q (w 0x1b042d446c58696 0x12cc08481250482 0x1a442d0424185b2 0x19cc31044b384b6) (w 0x60c11c823d0966 0x47424185ef04b6 0xc6418a831d0482 0xf241e2846702de)) (q (w 0xf1c16f41098212 0x4260288109056a 0x121a08ec44f0441 0x90612e823986ea) (w 0x42608483c508ce 0x46a16fc401092d 0xdd432d431d8252 0x9c423243c78bf2))))) (q (q (q (q (w 0x7d4153427184e6 0xbcc31a850a84e7 0x20e0f380828793 0x12020f3c0ed0cbd) (w 0x95c241448188ce 0x142e03381928967 0xef231ac371090d 0xdb2339c35d08a2)) (q (w 0xdb61098697005e 0x1292348c07f0119 0xe7c1e746c7882e 0x1a92364c46707ae) (w 0xdaa264c2130992 0xaec1db46a58692 0x1b361cd83be8d97 0x13c6283852509e1))) (q (q (w 0x6b410a816b0459 0x13c028824c8d9f 0x1b4e18d84248da3 0x1b5620d841d0c79) (w 0xf3236bc4510781 0x7940c346d9873e 0xdac126824b0da2 0x105c1df46db81ba)) (q (w 0x41c01482308dbb 0x112c1de46df8172 0x1b8e05e82308dc3 0x1292204c4090939) (w 0x374329449d8916 0x100424c46538db6 0xdac1e2824c8db7 0x9c08046e581ba)))) (q (q (q (w 0xac1a846e7820a 0x1bae05e822e8dd3 0x1fc0f546ed84ee 0x1bbe0c1824883d7) (w 0xf3a324c1e10c91 0x2f41a846f1808e 0x1bd620b849c8de7 0x1bca37bc4610461)) (q (w 0x130400246f98692 0x1bee24584968983 0xe7c1ea846d079d 0x1bfe0c2824c8dfb) (w 0x8c2380c07f0235 0x794126470382ce 0x8c20f2c213049e 0xa3412341c98392))) (q (q (w 0x105c218470582de 0x1a160f286848e0f 0x402384c39f0795 0x122c253470b81ae) (w 0x20e02480828e1b 0x109a24ac3fd0929 0xad4170442787f2 0xe8615c83a085c3)) (q (w 0x61a163c2b3058d 0xfe42124187827a 0x10461fb8410884b 0x5aa209c3f70825) (w 0x4ec0b4416b8276 0x5b609d816c82d3 0x12ca345c4690d15 0x11a431a44b388d6))))))) (q (q (q (q (q (q (w 0x1be61b986f88c6b 0x1b4a324c13b0c91 0xfbc20646d387f2 0x102e1f7840a881b) (w 0x5da0bac13502e9 0x4dc1084177826a 0xb0e15582c28423 0xb0216bc2ad05ad)) (q (w 0xfc420f42c18556 0xe761f9839c883f 0x5520a9c13302a5 0x95c26441558266) (w 0x8fe11f836c8993 0xc321b6c1b30d9d 0x11b4372430d8716 0x1b561f886d48d9f))) (q (q (w 0x195a343c46f0d0d 0x12fc00246578a92 0x12d625a8004897f 0x6a2002c4bd0009) (w 0x136c0d444bd89b2 0x6a626f81a889b3 0xbca108c4e90421 0x13f417944db89f6)) (q (w 0x13a628082f289bf 0xe72179c50305e5 0x148c25e439d8a22 0x136e29184da897b) (w 0x136225ac5250969 0x149426f44d98a4a 0x131e29084c689bf 0x135a268c52109a1)))) (q (q (q (w 0x148427944d78a42 0x846290821089e7 0x1227dc51d0a11 0x14740d440058a3a) (w 0x13d628784f48353 0x143227cc50f09f1 0x143c25f44fd8a1e 0x13a628784e8897f)) (q (w 0x62269c4ed09a5 0xbd400c44ed8ba2 0xade15b801885eb 0x62159c2b30031) (w 0x173c00c45018aca 0xaa615480188a07 0x6215ac2b50031 0x164400c42b98572))) (q (q (w 0x14362e380188a13 0x62287c5bb0031 0x175400c45118bba 0x14862df80188a3b) (w 0x62291c5cb0031 0x170c00c45258a92 0x15962d280188a93 0xbe200cc52f0031)) (q (w 0x15a417c4017802e 0x3600682f88a5f 0x14ba009c01305f1 0x160427642f98b02) (w 0xe860a083a089db 0x140a280c1310a01 0x159c15445038afe 0xae60a082b88553))))) (q (q (q (q (w 0x14221cec1390739 0x15dc28645098abe 0x14be2b6850e8a1b 0x1472288c58b0a21) (w 0x15c4290451d8b0a 0x148e2bd85228a43 0x1522292c5410a49 0x158c2b245498ae6)) (q (w 0x6629480188acb 0x194a294c5410cad 0x138c10f456788e2 0x83433c45698296) (w 0x8840a48577841e 0xa40b5457f844a 0xf3a2c8c2310392 0x16ee0bf85a588de))) (q (q (w 0xfbc0de82ff0c79 0x12e22dfc3ab075a 0xd6c1af834705a2 0x16d420b85ae85a3) (w 0x171e0ae82308b87 0x5fc1e645cb8426 0xdee092837a8b9f 0x174636d844f0cc1)) (q (w 0x8b22eac1250d11 0xdb410a85dd805e 0x53427782c086db 0x13be1d583a909b6) (w 0x1212329c33105dd 0x19e232bc46906e2 0x8ba33cc17102e6 0x19321b6c21506da)))) (q (q (q (w 0x128422b464d8702 0x1b9625183968943 0x1c3e1f783f10861 0x1c4609a8133031d) (w 0x85c1a680e10135 0x1332389c0ad021a 0x13360678005800a 0x6a614381a909d5)) (q (w 0xe9c21a47158386 0xcc417783a7832a 0x1ec043471780ce 0xeac2ba471980fa) (w 0xea238dc1330272 0xac42e285db0802 0x1234277471d8556 0xfd424b44ef8896))) (q (q (w 0x1a2634485e28e3f 0x1c8630987170bdd 0xca419684ef092d 0x1c3c2008717086a) (w 0xcb6247849a8653 0x1c8419481250d11 0x129a194c71d03ee 0x8ca277c1d503ae)) (q (w 0xf40c846898426 0x1032387c05501f2 0x6f417e84db0a26 0xb24176440d87de) (w 0x136e26d85048a27 0x141625884c50149 0x3ea0f5c29503d5 0xaac34647178046)))))) (q (q (q (q (q (w 0xfcc1d5471d855a 0x33c15f80048e43 0x24438e870f075e 0x1603380f901f6) (w 0xa3c249841f094d 0x18f40c583c10a32 0xcac00283a509be 0xdbc16485ef0d1a)) (q (w 0x162430e847101d2 0x7bc2ed840d0692 0xc141be838103e6 0x3ac0718510800b) (w 0xe6400283948317 0x1c7a002c329024a 0x405243a587de 0x160c31e440d819e))) (q (q (w 0x129c20a84450ba6 0x7b414b827b095a 0x137e0dd848b09de 0x146609a81330321) (w 0x125c1ff840709bd 0xca4245865d0702 0xe641828323074a 0x1c7e0dd849e89bf)) (q (w 0x125a196c27b0659 0x1a7e20382fb0d3e 0x137a278c4f10671 0x1a22002c005024a) (w 0x4941ca47238286 0xf02002c0050e4b 0x74c3664727807e 0xe6c1d5472983ae)))) (q (q (q (w 0x1c5e02d87168e57 0xb02393c03d0e4d 0x19c0c842c185f6 0xfd41f884a48e5b) (w 0xa3c24984a887eb 0x1cc61cd87268e5f 0xe1c1cb83070949 0x1c861f787208e67)) (q (w 0x16e239ac28f0545 0x24428247378e3a 0x1cee01882b28e73 0x178a39ec33305dd) (w 0x1d0607c873f80ce 0xcac17587170585 0xdbc2f182c900ce 0x31c3a047438692))) (q (q (w 0x55438784c08e83 0x3e407d87170122 0x13dc03382eb09a6 0xdbc3a185e30592) (w 0x15d410e84710e82 0x6420aac3490b8a 0x4940aa44d38042 0xe541cc837d03e6)) (q (w 0x4c2864155824a 0x552387c00d002e 0x102c24b4005800a 0x1c5e0de871e82ab) (w 0x63c0a180c30d11 0x16c0ca471f83b2 0xa441524741829a 0x3ec01e87388e87))))) (q (q (q (q (w 0x1d16388819301f2 0x64a3a3c0c50a21 0x1c8a3a4c25102de 0x1c8e07d8195013a) (w 0x107a39dc13b0e75 0x1c7c26c451b8a36 0xa9419682770506 0x141d28711054e)) (q (w 0xc1434f83390a0e 0x1841948399072a 0x137426580ce8a0f 0x1c44152832d03b2) (w 0x2440c9803d074a 0x6540a380f901f6 0x33c0338506819f 0xbec27840cf800a))) (q (q (w 0x76438a42c18582 0x1c440c78721075e 0xa440d443af84ce 0x13ac27d833905e2) (w 0x1c441d78147050e 0x1841608267060a 0xa9c15282770e46 0xe541828741043a)) (q (w 0x33c00283290732 0x19c38e874480c3 0x143a0821d00c2 0x33e24984a680c3) (w 0xad2030c12500c1 0x1cfc391414781c2 0x1409282a704ee 0x147c20f400580c2)))) (q (q (q (w 0x6a613d873480c3 0xa1e0f781f309c1 0xa9414182910c79 0x1974196869f09be) (w 0xc142fb85bd0ade 0x17cc1ca83810732 0x60c1e642c1800a 0xb042ff42f18846)) (q (w 0x4c2904005800a 0xb062fc8017001a 0xbba002c1250009 0xf6c31a432980ce) (w 0x1254136836c8673 0x18d41ed83a108ca 0x84c12b84690692 0xdb603385e90312))) (q (q (w 0x2c41d7c2c706a1 0x4ac04440098012 0x1220fc081067a 0x17ec1b4436d86da) (w 0x108e234834906e2 0xb1a1b6c00506da 0x13a226fc351001a 0x13fa275c3870702)) (q (w 0xc941cb44f18c9a 0x108432a83d089f7 0x141e06284de87a3 0xdb428fc37d0729) (w 0xb64283852e86db 0xda41b283e901d6 0xd241b886350012 0x19c12b85e908d2)))))))) (q (q (q (q (q (q (q (w 0x141b684230312 0xdf41cb40098a3e 0xcfe18a833e86db 0xdba197c32f0731) (w 0x141e06384238592 0x8ca004c1250011 0x123424b45f78186 0x195614182a68c9b)) (q (w 0xe8234fc38f06c9 0x177411743a187f6 0x1c4619986a28bbb 0x8ba377c2950ddd) (w 0x1a1238ac0c30d42 0x11ac12b80c30bf6 0x4942b885f9000a 0x1600485df00ce))) (q (q (w 0x3e2004c0630e79 0x50c0d045fb80ae 0xc1c18183bc8e3f 0xaac15883a88e43) (w 0xaac17485b88753 0xd242324723855a 0x1cf6226849a8e6b 0x1bfa218c4010861)) (q (w 0x118c37946ff88de 0xb82379c6df0056 0x114378473f808e 0x196614086588de3) (w 0x1a409680d50209 0x40402181068e8b 0x1d3637b83b48e97 0x8c43a7c1c902d5)))) (q (q (q (w 0x1b5e36b86248ea3 0xa34063824702de 0xb3c31387538c56 0x1d5e13b865c8eab) (w 0x1d6620781650765 0xf323adc4010df5 0xeca3aec3cb0212 0x614364475f873e)) (q (w 0x119c1eb84828ec3 0x32406584c08ec7 0x1d9627f82f305a2 0xb2c186c30d0625) (w 0x2fc38143138832 0x1a9607586a48ecf 0xa9a3b4c37f0729 0x1dae14187178e2e))) (q (q (w 0xda22e8c2810ba1 0xdd4242476d86e2 0xaac156869c890b 0x97c0af82348d3b) (w 0xabc15686668edf 0xabc156835c8ee3 0xab402982ea8ee7 0x3415447758556)) (q (w 0xab41754777802e 0xaac34147798556 0x7340b446838562 0x1cde39b858e839b) (w 0xc661b4831906d5 0x3f23b6c4690ed9 0x17023bdc12d00ea 0xa0410f477d8ee2))))) (q (q (q (q (w 0x12061eb84808eff 0xda23c0c34906c9 0xd241b88365009e 0x8140d0478388d2) (w 0xc7c21241a180a6 0x174c10284468f0b 0xccc19884150a5a 0xab417483bd0646)) (q (w 0x16f2223c2b10556 0x4c3bb47878ee6 0xa0c34a47778b9a 0x1e260e784108d2b) (w 0x1cda3c5c1f70865 0xb841b2473787c6 0x1e3e33385bc8f1b 0x196e23880dd0cb5))) (q (q (w 0xec23c8c0b706a1 0x4020e6c3b5039a 0x3743c34793816e 0x11c41284787818e) (w 0xdcc3c785c08f2b 0x8e2157c2af055a 0x5fc126423987b6 0x90623582408f1f)) (q (w 0x19123bac7750209 0x9dc14085a3016e 0x168c35c824a8c8b 0xa8c04e80bd051a) (w 0x16e43bc80530206 0x16e41578775023e 0x1df42de41038c8a 0x1972081c10308e2)))) (q (q (q (w 0x9542d182af8502 0x40e3c385db0206 0x19160af80a90461 0xdda35cc4d702ed) (w 0x8ba1bbc4730206 0xb643bb477584a6 0x1c7a3bbc17f0dfa 0x18c29683ad040a)) (q (w 0x1ddc2e2877900a6 0xac415583dd02fe 0x40c2a3871d0b1e 0xffc25684448557) (w 0xea62e984730752 0x171439b84ad088d 0x81420a83230752 0x18c29683bd0e46))) (q (q (w 0x163c15585c90ef2 0x16e434e871d0ba6 0x11cc15882ad0b82 0xaae1bb81030a8e) (w 0xdde129815f0cfd 0xea6081871d0a8d 0x5d21d6c03102d1 0x111e1de83c103b6)) (q (w 0x1492296c39f0b75 0x155c0068013002e 0xd2c05884c28b93 0x1a7606b82468ba7) (w 0xd422bbc5770441 0xa1424d471d8156 0x14b61ec852c8e3f 0x3f2391c2cf0781)))))) (q (q (q (q (q (w 0x4dc3bf4737825a 0x14022b0c5610266 0x19c28c477781ca 0x1a823bec56b0a33) (w 0x1c8a3c3c57d0262 0xdaa391c139026a 0x1b3c2b3479781ba 0x160c36e85788acf)) (q (w 0x2f43ab822e8d9f 0x1b3a36ec2550426 0x14642ae83d907c6 0x1b3e09c81350ad6) (w 0x8ba2e3c0c50b8d 0x38c05881e508be 0x117e23882530426 0x140431fc0eb0c7d))) (q (q (w 0x11c423285c708be 0x15e41d087230ade 0x15742c1825307ba 0x146438d83430802) (w 0x15ac36784570aea 0x4dc24586dd0a7e 0x4de10981390262 0x93209cc77d0a7d)) (q (w 0x4dc2c443a181d2 0x117e23786ee826f 0x2c428cc5c70a01 0x94c109824d02fa) (w 0x57401381a28a7f 0x4dc12180278eee 0x1462121c09704a6 0x25c1218249009a)))) (q (q (q (w 0x90e12982130a7e 0x4dc04b8245004d 0x8b2013c24304a6 0x8b612982130f0e) (w 0x5e412381e1033d 0x9c1298137045a 0x78614a8246826f 0x264280422d82f2)) (q (w 0xa4c123827502fa 0x8ac0ab822d036a 0x11640138137005e 0x84c2be81310486) (w 0x19742c4402784a6 0x94c109822f04ee 0x84c2e34027804e 0x60c36c402f84a6))) (q (q (w 0x47c34082a28133 0x93c14680bd01fa 0x4d40c880530426 0x954013855d0266) (w 0x15e4391856a8263 0x4c4238846f0ade 0x18dc1ad413181ae 0x157409881388267)) (q (w 0xbfc1744027804e 0x122c1c284a48263 0x4de12f877a826b 0x4e61e6831b0d51) (w 0x8e2013c0270ac1 0x96c243415788ce 0xe14392422b88d6 0x2662378098845b))))) (q (q (q (q (w 0xe5a013c0270b11 0x49415342398646 0x40e08185468487 0x1db2122c2b10739) (w 0x94c2e542758692 0xe76233875c85ff 0x18fa22cc4710d49 0x97c322450188e2)) (q (w 0xc4e1c583128a33 0xc4a28cc2170a31 0x5441114313864e 0x11ac12d8482864f) (w 0xd1c064835c8a7f 0xef22aec2cf0a8f 0x15ae1cd8561859e 0xd6a2b7c60f0e1d))) (q (q (w 0xb3c1ae45758192 0x2f43a786e28af3 0x160e1c2862a8afb 0x1626200867d0db5) (w 0x172e0e981db0865 0x126a31bc2130ee9 0x12bc242463f8506 0x10c02383668c8b)) (q (w 0x12441c484a48cfb 0xe241c5863c8d03 0x9c36a46a5804e 0x15fe013857e8d9f) (w 0x16fa33cc0270cf1 0x9c25845bf804e 0x12d601384b48963 0x12e2260c0270981)))) (q (q (q (w 0x9c25f44b9804e 0x138601384e0897f 0x1372188c0270621 0x9c25e44dd804e) (w 0x136601384d8897b 0x1332168c02705a1 0x9c31e44cd804e 0xa1e01382868c7b)) (q (w 0x1ce2282c0270a09 0x9c3b246d5804e 0x9e01385768db3 0x15de1b883750a99) (w 0x5d236dc4bf09c1 0x10ca36ec4dd09ae 0xe1425546ef8662 0x3400985488e1f))) (q (q (w 0xbca38dc607002e 0x52c11147238982 0x694014819e8e73 0x1d7612a81e48e9f) (w 0x1a5a066c4b50199 0xb741e7476584a6 0x13fa0c0c46d0302 0x1c0a27fc38306fe)) (q (w 0x1e3a3b6c0b904aa 0x94c2e3477588de 0x1dde245862e8b8f 0x19c3bdc14b0329) (w 0x1e1e1c286268efb 0x173a023c0470d51 0x1441e5478f88de 0x1e661fd83f9079a))))))) (q (q (q (q (q (q (w 0xfe40c286d107a5 0x19c2f4479b87f6 0x177622e85dc8f3b 0x1e7e06980db09d9) (w 0x10c23d0c6cb05dd 0x50c3654431882e 0xfec1fb819505de 0xbf426d833685df)) (q (w 0x10cc34083850716 0xfb420b87070266 0xd243c643378b9a 0x18f2340c4690f06) (w 0x1bbc2f446cb880a 0x1e8e05584ec8f1b 0x91a3cec79d0329 0x1dec2d947a581d2))) (q (q (w 0xbbe03382ee8ef7 0x16ca35ec6bd04a1 0x3641e347a78296 0xecc1d683b0878f) (w 0xfec1fb81af075b 0x65e0cb83b28f53 0x13b23d5c2c5076d 0xc72054c0a90172)) (q (w 0x1192024c04d0092 0x1361fd83fd0686 0xfe41fd846f0795 0xd0e1b98556863b) (w 0x17a43d6c19300ce 0x1ebc17b86a88f5f 0x1e640b7859d03da 0x11bc1fc83fb079a)))) (q (q (q (w 0x1ec63d4860e8f5f 0x41412a85b30296 0x19c2ab80dd025a 0x17a40c9818f00a6) (w 0x6bc103859d03da 0x5bc18e87af0362 0xfe41fd846f079a 0xbdc23787990d52)) (q (w 0x29c15a431d863a 0x29e09780ff0166 0x86c2b382550ef5 0x14c03782b5069a) (w 0x7b42c080dd014e 0xf5430782070b3a 0xc740d881af0412 0x143bd40a785ba))) (q (q (w 0x181c059c60f03da 0x1674053855700ce 0x82418e83d50bd2 0x29e1a981b1035e) (w 0xd0c059c0670165 0x17a42ce80a70c0e 0x6bc104831d07aa 0x1b8a053c3530362)) (q (w 0x16cc1a1c21304aa 0xd360c781430296 0x183c0f680b30aae 0xf4c0b7860706a6) (w 0x11bc1fd83f9014e 0x6bc10483d50bd2 0x29e2ce831d0362 0xaf41c480c90e45))))) (q (q (q (q (w 0xd41ac835d060a 0x84c02686930d1a 0xf4c2d982c90d52 0x64c0ca816f0296) (w 0xbdc1fc80670e82 0x7b42e683fb07da 0x17e423785e90b3a 0xc741ea860f014e)) (q (w 0x2ce0d881af0412 0xaf610982550af9 0x16740ca814b0b66 0xa0430f45678c1e) (w 0x83c066835c8afb 0x16cc2be821f08aa 0x1e9c2ab85cd057a 0xd42b3805f057a))) (q (q (w 0xbdc16486a9000e 0x183c2f4859d03da 0xd32003c5570bf2 0x155c00383d302de) (w 0xfe423780a70166 0x183c2ce81ed07f6 0x6bc104831d07aa 0x100430f40078362)) (q (w 0x183c30d8331086a 0x1c0f683d907ba 0x11b42f485cf0c0e 0xfec1fc83850bf2) (w 0xe4a01ac607000e 0xf742f4861b0662 0xd601a8607000e 0x1c1fd83f90f1d)))) (q (q (q (w 0xbdc1c84007806a 0x1ddc30f403588e2 0x49c29d82050c36 0x29e00386170c0e) (w 0x15841de8357066d 0x105c31784ab0896 0x7b429d82050c36 0x1b02059c0070c2e)) (q (w 0x11c42fc8607014e 0xc7612c869c857b 0x7b433982cf066d 0xcde0038617082e) (w 0x89400d81c1004d 0x1f408685b309da 0x91c08d811704a6 0xcdc06380cb01de))) (q (q (w 0x14ec102861b0e0e 0x17341f6811f0242 0xa44003861703da 0xa9c146831d0aae) (w 0x1a9c123434d83da 0x15f42d98253045e 0x155c1a682770532 0x17e415e828d063a)) (q (w 0xd601a845d08e2 0xa34092831d0aad 0x15f415082a70c0e 0x57427642bd83da) (w 0xd362bc85e8863b 0x84c126804d018e 0x17e4003861704a6 0xd5e15e85b3006a)))))) (q (q (q (q (q (w 0x84c280831d0345 0x84c12680e304a6 0xaf42d9803504a6 0x84c1d041a386ae) (w 0x16cc1ab81a30336 0x189201ac035057a 0xe14351419b8c52 0x83410786788347)) (q (w 0xc7609282a4857b 0xd5e1408149043d 0x5cc04880210999 0x64c0ca80f901f6) (w 0x16ca1d0c12500ce 0x159e10984358afa 0xa9c152828d0f2a 0xd4c1d0855701b2))) (q (q (w 0x181c2f485cd03da 0x1c30b80350b3a 0x87c0a5860e8b03 0x82c10985b30f52) (w 0x167414682990f2a 0x93412a84348b9f 0x16042e782a10ace 0xe842ab80d908e2)) (q (w 0x17a42e681ed06a6 0x185c01a859d0c0e 0x5240ca43a1800e 0x33412a805f0b66) (w 0x91c39285cd0aae 0x18a40638727051a 0x18941af8451068e 0xe842fc8385059e)))) (q (q (q (w 0x185c0f686070bd2 0xd601a859d000e 0x16ca02fc2cf0dad 0x97412b85570efa) (w 0x183c2ce83a183da 0x6bc10485e907c2 0x199a21ac0350362 0x91c14683850c52)) (q (w 0x190c0038617059e 0x1c30b82cf070a 0x10d42b3c5e90c0e 0x16741d08656886b) (w 0xf8430785e9087a 0xd40d881af0412 0x187a104c4350bf2 0xf9430781ed0862))) (q (q (w 0xd410483e70c36 0x1e92104c0070c2e 0x19c0ca43a1851a 0x16cc10987348863) (w 0xfec1fe861f0502 0x10d60f682a108e2 0xdcc1b5873f01fd 0x98c2be8221013a)) (q (w 0x82c23182130b66 0xe84074812b04a2 0x6bc1038435051a 0x82400382f70362) (w 0x29c152426388e2 0x7b4131819d0742 0x1bb415040a7806a 0x50c3ce426383da))))) (q (q (q (q (w 0x9dc05986970b3a 0x155c15282a10242 0x7b4123828d04c6 0xfaa059c0a70bf2) (w 0xcdc3b3861b040a 0x9dc15381210a76 0x39406f84ed0bba 0xd400381ed0aae)) (q (w 0x31c05385f90412 0x82605980d70166 0x31c104804d0699 0x17e400386170166) (w 0x494303404d814e 0x155c11686068167 0x29c2fc804d04aa 0x15f405982a6809b))) (q (q (w 0x155c2d981ed0413 0x5cc0664263809a 0x18ac312805f068e 0x1f4276801b0bd2) (w 0xe1408b811b021a 0x173417b86070722 0x1c30b80a70bf2 0xa84146811f01da)) (q (w 0x167410381ed054e 0xa841468247033a 0x6bc13180d70afa 0x1342d981ed0362) (w 0x244315404d806a 0x1641e184b90946 0xaec16782eb031a 0x183c26e83b70bd2)))) (q (q (q (w 0x52c0a2828f0522 0x88415081430292 0x84c2d9857d043e 0xfec1fb83ed0b3a) (w 0x1c30b81ed0b9a 0x13410580a70bf2 0x29c2b385f8809b 0xd601a804d033a)) (q (w 0x1360c3805108b1 0xfec1fb8199032d 0x199c3034051806a 0x5bc16783c108a2) (w 0x1c30b85e9006a 0xccc093839880b3 0x105c30d82050a76 0x5bc028860f0d9a))) (q (q (w 0x185c2f48607006a 0x1eb40264051800e 0x1642fc80510b3a 0x1c0f681b10bd2) (w 0x132003c03502de 0x7dc3ce403586e2 0xfe400384410c36 0x12cc2d9814b07ee)) (q (w 0x96c2ce825d0aae 0x136259825b0f62 0x120a028c48b0931 0x8e2026c04d08d6) (w 0x17e40928443070a 0xfe431a8607095e 0x155c026800707ee 0x96c3d440598482))))))))) (q (q (q (q (q (q (q (q (w 0x29e12b805880fb 0xc8c12081a30aad 0x1c02684af0886 0x16720c6c3f707f2) (w 0x1194105825b0cc2 0xa040c685f90692 0x11dc1fe80a70b66 0x1341fd861f00b2)) (q (w 0x183c053807c809b 0x1363038059009a 0x18f202cc4850aad 0xcc435d407d84ce) (w 0x6361b68680814f 0x17e40b783a10eed 0x105c30f856b0d9a 0x185c30785e90c36))) (q (q (w 0x16741ef83e507ce 0x49402c4197809a 0xc8c1c2846b072e 0x1c1fb83f9088a) (w 0x195c303861b0bf2 0x47c06b879280b3 0xe143928557072a 0x13402c860708f2)) (q (w 0x1194105821e8333 0x16cc140814b0692 0x65c1fd83fd000a 0x16430f860708ea) (w 0x13430d83e10c1e 0xb820cec1990bf2 0xda41b384630da2 0x6be17b837d01b2)))) (q (q (q (w 0x6bc01a83a10951 0x6642fc819d0aae 0x11d423c861f0916 0x6c430d83db00b2) (w 0xd60cb8189009a 0x16cc00283310345 0x19c0ca83a30296 0x183a02cc1f70bd2)) (q (w 0x6540a180590f42 0x7dc1fd83f700ce 0xd42f48331032e 0xe141e385f880b3) (w 0xfa4233839706fa 0x1642ab84290312 0xd40cb85e90662 0x105c3774199809a))) (q (q (w 0x17a40cb81f70c2e 0xf5c0cc4035806a 0x1e8a01ac04d006a 0x1d1406b81010dce) (w 0x47c02c855706ea 0x181c01a81270a76 0x17640c685f8806b 0xc8c23f82f7024a)) (q (w 0xd423d83f9088a 0xf6c2ab800707ee 0x136303804d0c36 0x16ca02cc25b0069) (w 0x16740fb82570412 0x155c01a804d00b2 0x144a01ac03504ba 0xe143aa404d80ce))))) (q (q (q (q (w 0x636106821e80b3 0x65e1c3841b0949 0x12b20ccc0230da9 0xe241ac4035806a) (w 0xcea0cec2cf068a 0x37c36141a389b6 0x181a0d7c34b0436 0x111405983230732)) (q (w 0x186c00383f707f2 0xe62003c557006a 0x11c421140358656 0x15c25a84e68167) (w 0x33a0f6c1f900ba 0xbbc2f440cf851e 0x155c200842b0c1e 0x12942168207800e))) (q (q (w 0x1e32104c48b000e 0x17a2103c007040e 0x11c4074836f009a 0x17e41a48207085e) (w 0x155c104837d070a 0x187c2458497000e 0x1302026c59d0c0e 0x1622103c0c90196)) (q (w 0x8c413b860f0286 0x94c109863706ee 0x30c003861f009a 0xabc30f40078b66) (w 0x125a003c007009b 0xa3c27042098806 0x82427582398522 0x2a409b818684c7)))) (q (q (q (w 0x46c23780490106 0xbdc0d8824f048e 0x12600380d704aa 0x1e7a041c0bd000d) (w 0x4de10980070b8e 0x14ec146812d0091 0x181c0038335054a 0xa34313861e830f)) (q (w 0x7dc0c3811f0092 0xe141a982f70722 0x164407e41878c0e 0xf2c3cd83d50152) (w 0x1894164861708de 0x12414686290cce 0xe441fd83f901ae 0x181c1c2835305ee))) (q (q (w 0x2a6109800704aa 0x4b41cb83330a75 0x1c2f480a9023e 0x61c30d8607070a) (w 0x18942f440a98b3a 0x185c024828d0c52 0x1c12f82130eea 0xe441c280a9026e)) (q (w 0x126303835305ee 0xe5c29d83330bd1 0xe14024811f025a 0x16ca024c0070c0e) (w 0xefa024c049009a 0x105c363804d8896 0xe6417e849e8153 0x1314051413789d2)))))) (q (q (q (q (q (w 0x7741df40a38962 0x1c4c276418783b2 0x97e32e861e8363 0x14ec01580690361) (w 0xe5408f812701fe 0x17e400383730df2 0x16cc04186070092 0x1242fc800701b2)) (q (w 0x1aba041c25f0afa 0xdcc32d40ff8436 0x1242fc80070363 0x10ca003c08306fa) (w 0x5da024c30f060a 0x20e0c8819503a6 0x1262020c0410321 0x53c112425f891e))) (q (q (w 0xa0c204414f84fe 0x97e13d825e84cf 0x193a177c6b909b9 0xf3a054c0a90e0a) (w 0x7426942f7830a 0x740108194866b 0x8612a855a803b 0x1872041c4d50105)) (q (w 0x91219bc3ef0df6 0x91616582cf09d2 0x1020c6c27d0319 0xdc0c840418076) (w 0x106020835d007a 0x19da0dac0070369 0x1c34342cb800e 0xd3600386848677)))) (q (q (q (w 0x19ea1bbc0070d41 0x1c0e343a1800e 0xf1e0038648838f 0x4a006c0070019) (w 0x1c00b4013800e 0xfa600384de802f 0x1442003c0070e29 0x342b243eb81a2)) (q (w 0x57c1f1874c87db 0x5c00983ec87ef 0x56c20783b287db 0xdc176415b87c6) (w 0x3400b8508806f 0xfee140849e87f3 0x13821fec44f043d 0x126a211c27904fe))) (q (q (w 0x4ec118442b87fa 0x43c0da442d827e 0x10d60af8764885f 0xa4e14a82930369) (w 0x10f605680bf0a49 0x1dd21fcc01307f1 0x11bc3ae44418426 0x37c07285488887)) (q (w 0xa4c25d81b4888b 0x4fc3ba857a8897 0x8840df815288c7 0x4e41e741538446) (w 0x6920dfc3df0273 0xc6c0da8201008e 0x18b42dd81e90da6 0x864230824707be))))) (q (q (q (q (w 0x1c62023c46b049a 0x10441d9447580d6 0x2d41bb82348823 0x7fe0ff8474816b) (w 0x18c223ac4030d95 0x3541f544778242 0x11e60bf804687d7 0x6fe235817f037d)) (q (w 0x14ba1f2c3e50a7d 0x67a06dc0d301b6 0x11e20cfc13b027a 0x4ac043447984b6) (w 0xd6c06380a888f7 0x11fe0fe86908153 0x7161d681c50765 0x1d7a241c2930235))) (q (q (w 0x974385448587aa 0x15602a80f8891f 0x10ca254c1250ce1 0x51410f44338946) (w 0x12c6109876c8947 0xbc2220c2530881 0x40c06642f188de 0x10b6216834c819b)) (q (w 0x11d2122c2b10489 0x4ac0ff43ef87de 0x9161f9824483ff 0x3ea23ac6d10ec1) (w 0x12ee09084b380c6 0x112e14987010895 0x472262c1490445 0xa34255411d8532)))) (q (q (q (w 0x192c230841504a2 0xd6c16480c7079e 0x134e1c2846f0cce 0x88a26dc12501f5) (w 0xd2c3574223841e 0x8940a8802689bf 0x53e1518291029e 0x10c20bbc03902ed)) (q (w 0x4f412644ed83ee 0x60c0da4513827e 0x46c18b808c8a77 0xf7c29f45578102) (w 0x96c23180468acf 0x16ea023c17f0772 0x6fe1ef81bf009e 0x1ab2231c6b504a1))) (q (q (w 0x1af20b0c39f02c2 0xa3420a864b0c5a 0x134c2268629094a 0x16ea269c46f070a) (w 0x138a2bdc2b9056a 0x5460a88327057e 0x1592193c20d0441 0x6e415344e3815e)) (q (w 0x6522bec27f044a 0x5c159458183ea 0xbe616282f90026 0x16261ee817f09a5) (w 0x1dca2cec1250545 0x146a2d9c77901e2 0xd7c09982d10616 0xc2e16282b285a3))))))) (q (q (q (q (q (q (w 0x152041c4b50105 0x32c2fd40558196 0xd6c0ee86288a37 0xa1a099c2d10266) (w 0xa1e15382a3051e 0xb1c016802b0111 0x28e08180a285a3 0xd62030c31100c1)) (q (w 0xe4408d445188a2 0xa921c8c07f0aae 0x1942c0455783de 0x155e14885568b03) (w 0x63a2e3c1fd0369 0x2a20bbc19502ee 0x1892054c6c7089a 0xd32226c6c7089a))) (q (q (w 0xd3605e825501ae 0x81a2e6c06901f9 0x16c35545cf80b6 0x17a60fe83908bb3) (w 0x4ca2fcc6690b4d 0x7c161401b8036 0x13022fdc2ed05d2 0x16d2303c0a1013e)) (q (w 0x1aac25f45f98bf2 0x185e167868c8c1f 0x15d230dc0e504a1 0x61430d4575868e) (w 0x187e0b387aa8c37 0x1392226c3850899 0x194a25ec1f9097a 0xe9e19881f7074e)))) (q (q (q (w 0xef61f983f10779 0x11421f9c4210e11 0xb82228c721060a 0x1aa2170c36b071e) (w 0x93421083630da2 0xbb2272c3cd079e 0xeb2283c0f90a0e 0x14ea0e5c3b30396)) (q (w 0xeb61cf83d3027a 0xaca29dc4710f2d 0x1952314c0eb01c6 0xa14251462d83e6) (w 0xe401d83c08947 0x112201cc73101f2 0x804149403b895a 0xf840e642018e9e))) (q (q (w 0x4f40088138839b 0x2dc11941398282 0x4fc13b82810ac6 0xf241c6462f8276) (w 0x50409d83b28793 0x162c317865c8283 0x6c22a0c5410c5f 0xd2423880dd05c2)) (q (w 0x17dc2b141b186e6 0x190e2ea854085c3 0x10fa1d3c067074d 0xa041704649851a) (w 0x190c2b642e184ee 0x4ec09f82e08adb 0xb862b685728277 0x1722225c0e90895))))) (q (q (q (q (w 0xdac38d812506e6 0xadc17a82b501d2 0x14ba2b6c47105c2 0xad41b7837d0cd2) (w 0x3a438d82e1056e 0x11c42b682e105ea 0xad4319836e8adb 0xd9a321c353056e)) (q (w 0xb84287464f86e6 0x19561ba87908a1f 0x1c6c198837f0725 0xb8417a856d0582) (w 0x172c0c7437f8a1e 0x9a428483ef03e2 0x914291845707b2 0x50c2fd82cf06aa))) (q (q (w 0x13fc1d083b709e6 0x15bc1ff84030706 0xb7c24d84970726 0xaa428182b90852) (w 0x15b416085110566 0xcc41bf82e105ea 0xb8417a871b0a1e 0x3ea0f8c5110916)) (q (w 0x1e220ccc0f90332 0x187c34483b507aa 0x9161cf82c502ce 0x9a62e9834b04e1) (w 0x12602484190939 0xb0603680730a41 0xa7a1aac09f0969 0x61e1cd81870e52)))) (q (q (q (w 0x9ca14fc6650cc1 0xb641f94273824e 0xe86140842a86ff 0xfbe02b803d01f1) (w 0xb94171836d0a0d 0x70c0de82a685c7 0xdb6140829e85cb 0x4021f9c2fb0585)) (q (w 0x89220cc25d06ea 0x138224bc1bb0372 0xfb225ac55709d6 0xb6434f4317862e) (w 0x3ac071856489e7 0x116616e845889ff 0xdfa287c4150939 0xffc37d437f88da))) (q (q (w 0x172e1d885b70adf 0x11b41a484f307d9 0x194c09282e289e7 0x1634347846d00ce) (w 0x16ac2da85a70692 0xb8e27983730a8a 0xf3c1e5817b0f09 0xf641cf846d06c2)) (q (w 0xdbc16c83ec82f7 0x5ec070834908da 0x13cc0c081610aca 0x38617183d9073e) (w 0xf541bf82f90b95 0xec2070c39f01c2 0x158c314416185f2 0xaec17582c906ce)))))) (q (q (q (q (q (w 0x11c41b7417b80ce 0x15c25c418181d2 0x4941cc42e380ba 0xd8619e83ec85f3) (w 0xc8c1cc81230a56 0xc5406c864e87b3 0xf642a283610682 0xd921b0c5ab062e)) (q (w 0xc5c19f834908e2 0xbe42a2431786c2 0xc8c18b85ab06e6 0x16a435d85aa85f3) (w 0x1e0217cc32305f2 0x1c3218bc46906e2 0xfb219fc4170472 0x3641b38361871e))) (q (q (w 0xdfe1ea837e86cb 0xe4a1ecc12b0895 0x1ba21c3c387064a 0x1c742b243938176) (w 0xb2417583930576 0xd241b083650cfa 0xd962d3805306e6 0x18e21c9c69b0a55)) (q (w 0xdcc06c8365016e 0xd96074827481b3 0x31c04e831907d1 0x163403386b101f6) (w 0xd241f383e10b4e 0x16ac092868b08d2 0xdf42fc80d90a8a 0x15142d5812506ca)))) (q (q (q (w 0x138a1b2c4af01b2 0x107c1c9444b8182 0x169c1d7802b005a 0xd942d5812507da) (w 0xd241a880d90a8a 0xd961b087830896 0x1c941be87830895 0xe4e2d580d90a8a)) (q (w 0xc5c3c1814704e9 0xd4416283610ac6 0x51e1b283490726 0x9d610283e30075) (w 0x100c1c081d500f9 0x170c37a86ef0eee 0xffc0e182750b6a 0x14ac2db865d0df6))) (q (q (w 0x5ec00483870b1a 0x38416285af0b4e 0x3642a285b10b46 0x16ac17c82bb028e) (w 0x49425a839480fb 0x8140da858d04ca 0xb4404781e30406 0x14ac015802d0256)) (q (w 0x16c42d18009058e 0x70c20382bb0ac6 0x197416f86fb0b6a 0x169c2db85ad0916) (w 0x15142d582f900fa 0xd241a8836101b2 0xd9c16d83ec8057 0xac225836101ce))))) (q (q (q (q (w 0xb61a481808057 0x112c2b281590065 0x3a436281ff00f6 0xb2019c56307b2) (w 0xfb40408089062a 0x18c295812b00a6 0x1f606c85450b4e 0x4342b282db0059)) (q (w 0x13fc0958081022a 0x169c031852b00f2 0x1f41f680d90a8a 0x16ac06c854509b6) (w 0x1f60dd82a4805b 0x602044c1230c61 0x386015834906c6 0x39e08d808107d9))) (q (q (w 0x1ac42c6834f0065 0x14ac09280f900a6 0xac2d585a70112 0x662015c0d90a8a) (w 0xccc00482ed007e 0xc9414684f08067 0xbb4263812b01ce 0x168c000803f014a)) (q (w 0x604880f10b62 0x40cc80b305d5 0x3bc01a80330a56 0xb4070802b01e2) (w 0x3642a283490b46 0x61b085ab0b4e 0x1b6a015c1e90849 0xb61cd87290072)))) (q (q (q (w 0x1142019c0a106a9 0x113c25140898606 0x8f426140a58d2a 0x942059c213045e) (w 0x60c04c80e183d2 0x38c354409988de 0xf34128831b01cf 0x1194137800f0b4a)) (q (w 0x11bc1cf82130696 0x43405880b2821b 0xd2c232827104da 0x2ce109839f08de) (w 0xecc0e780b10465 0xe7c0c181b502ca 0x43605980150426 0x8a41d9840f0055))) (q (q (w 0x264128824d036a 0x2cc00a8213012e 0x4341e685a50636 0x8ca04bc46f073e) (w 0x51e0b283b3039e 0x51c0da80e70131 0x16941e6831b012e 0x3c00a80b3021a)) (q (w 0x3e109839f08de 0x25e21080130d51 0xcec12a872d0a49 0x59c2978509056e) (w 0x6140b7839f0286 0xed435682b28167 0x2cc11e800681cf 0xf3c0c280e70a5a)))))))) (q (q (q (q (q (q (q (w 0x1d64109800f012e 0x11bc09c839f05e2 0xad40b380e6812f 0xe7c1e683cb030a) (w 0x2ce2378139001e 0x59c086c1f10a39 0x264369414781ce 0x51c0c285a5009e)) (q (w 0x4e40078213073e 0x2cc04b80b308de 0x14940b7872c812f 0xad429786f90dfa) (w 0x57c0b3873b0a12 0x3c07381470286 0x1252007c39f012e 0xd24232800f0366))) (q (q (w 0x11bc1cf8213012e 0x11bc16e82f6801f 0x3e1cf8097001e 0xeda04bc2e10b09) (w 0xad204cc2270f12 0xa4c128804f01be 0x2ce109816702ca 0x37c15a82c50131)) (q (w 0xa541248251009e 0xf142378213073e 0xddc00783d5012e 0x26600783d5012e) (w 0xf1410980b30bed 0x11bc00783d5012e 0xe3c00b40998132 0xd2404c80e306de)))) (q (q (q (w 0x15b428e40b388de 0x187c3c4823281cf 0xc7c015414782ce 0x6141b783d30f2a) (w 0x51a015c46f01d6 0x2cc0734147818a 0xe7c1a4802b028e 0x26400783d50426)) (q (w 0xeb40c180e08057 0x25c109846f036a 0x2ce04c800f07aa 0x2cc0b2828b0465) (w 0x11bc058821304d2 0x186a059c0df073e 0x1c3c30540e188de 0x1054146870d0bfe))) (q (q (w 0xe7c237818507a6 0x84c070802b0132 0x43406282448057 0x2cc00783d50056) (w 0x165c3c58608801f 0x26610c83c68057 0x127c0ea82fd0c79 0x1dac19682a70546)) (q (w 0x35606a85cc8167 0xa0c15081bd0931 0x102c15f82e881cf 0xfc42748313060e) (w 0x1bec17e8130828f 0xc1c01b84b88263 0xd141a3863d028e 0x145c24e835f06b2))))) (q (q (q (q (w 0x138418884dd0d4a 0x189c0ee849c806f 0x59605e843c828f 0x88a030c3f100c1) (w 0xdf4321417b813e 0x6ce23784e48333 0x14ea059c3a50165 0x126a0ddc2b5056e)) (q (w 0x6e41d541c3891a 0xc1c182849c839f 0x8640ad81b483ab 0x7741e1415b88c2) (w 0xfcc17541d983b2 0x39437f41dd85da 0x6ce0bf81b283c7 0x40408386f307d5))) (q (q (w 0x1bc034851083d3 0x86076802083ff 0x4a401080bd03d1 0x88e2c5834c83d3) (w 0xb3c1c287530335 0x17bc111846f0c32 0x182c01083730bfe 0x4b406a402183d2)) (q (w 0x7a6109865081ab 0x88e07a85cf01f5 0x51a0e8c1d10825 0x80c2e34147870a) (w 0x16a411685aa8407 0x55c32240018002 0xe0c27d422788ce 0x1ee03d808a8453)))) (q (q (q (w 0x189c1ca82990cb9 0x16a42db808b870a 0x42a285ab01b2 0x24e04984568003) (w 0xf0a059c0b30731 0x76415281d303ae 0x7c012819481b3 0x960588746803f)) (q (w 0x10b2122c3350a09 0x175a128c45b04aa 0x10e40e242658556 0xbe0178000838b) (w 0x44e08b83210225 0x10e0228043048d 0x892022c34d0001 0x14614280510382))) (q (q (w 0x152208bc0210ab5 0xe7c20841c18162 0x12020b4c16907ae 0x108c1434269895e) (w 0x27c25f826d8aae 0x17fc28d84a90142 0x49430e85db06e2 0x9742ad85ef04df)) (q (w 0x159c3b184810b42 0x12a2138c00f0002 0x10840b04275813a 0xe7c1ce8271086e) (w 0x56c0d9427187ae 0x96c1f2843b033e 0x56e1cf83d705e2 0x3c000820b0efd)))))) (q (q (q (q (q (w 0x119c23a419f8286 0x37c324824a8367 0xc40cf81b30566 0x10dc23e83b10766) (w 0xf5c1cf839d08ce 0xc2a018c00f0002 0xe7c1ce8421002e 0x13c231419f87ae)) (q (w 0x119c0cf81850ec2 0x3c00081250502 0x13c00681cc809f 0xe7c1ce815b0842) (w 0x11ea027c00f07ae 0x1cec1a086f10096 0xec41d984490396 0x8dc0da86c9081e))) (q (q (w 0x1d8c027821b0432 0x108417884670062 0xe7c1ce815b038a 0x4e2018c00f07ae) (w 0xf5c233803106e2 0xc409a85768063 0xe7c1eb839d082a 0xe84000403184e2)) (q (w 0xe7c1d98143001e 0x9c40188481086e 0xc61eb839f073a 0x12e1eb839f0595) (w 0x156a027c03104d1 0x6fc023415b8482 0x119c24a866e808f 0x3c0b481ad073e)))) (q (q (q (w 0x4343698760833f 0x11c0b481ab033e 0xf5c1cf839d001e 0x13e02783710062) (w 0xc602780310095 0x182a025c23d06d5 0x3c000804f855e 0xd8c02340318062)) (q (w 0x92412384610b76 0x8ac0bf825b08ce 0x12bc29f404787be 0xa0c188416987be) (w 0x6b60a18698833f 0x6ce109825703c5 0x132432081e30219 0x95c04b845f06ee))) (q (q (w 0xdb431040978426 0x167c04b80010c22 0x17ba0dfc1690062 0x41bd8613074e) (w 0xc412b81c5837e 0x15442e8855a8397 0x9740df80310396 0x16820e5c2570002)) (q (w 0x72c2cc81cd8cb2 0x40df81690062 0x17442f741cb84ae 0x1400041e38bc6) (w 0xc410e81c4800b 0x41c097853c838b 0x2dc0ca805300ca 0x17442ad837503ee))))) (q (q (q (q (w 0xc40e581e30296 0x7c2032c1c5037e 0x41c3a580d300de 0x2dc1ba812f0832) (w 0x1bc139853680df 0x1942a886130502 0x6fc01881cb038a 0x16640e681be80cb)) (q (w 0x1960b4803100ca 0x1d4405881b303e1 0x25c000406f8426 0x6b4276406580ca) (w 0x17842cb806f018a 0x1bc113854e80df 0x25e2e8860a80df 0x180403780010b2e))) (q (q (w 0x1940188169037e 0x95c04b800080df 0x194300859700de 0x1960188169037e) (w 0xc4300836d0c15 0x25e12d833880df 0x11e402382010889 0x5fc2b983db012e)) (q (w 0x194037859704b6 0x132422f837680df 0x95c1098573088a 0x70204bc06f0002) (w 0x119c21686ff018a 0x404b821304ae 0xa040a7406f80de 0x12fc11c843e812f)))) (q (q (q (w 0x146c04b80a1013e 0x12a04bc267024a 0x12e03784670212 0x20a058c26f0001) (w 0x19c35980c587de 0x634399806081a7 0x155c0a5813504ce 0x426000848b024a)) (q (w 0x12a4048860f04d9 0x146c2e2860d01f2 0x19c00081250212 0x108416c864a829f) (w 0x84c22f800682d3 0x52c33183e8831b 0x42c983d10502 0xdc412b825b0096))) (q (q (w 0x178c2ef83490c6a 0x1941ed803108ce 0x28434180d2835b 0x4940a580fb013e) (w 0x9d41f440d380ce 0xdc41a480e90632 0x6fe037803108ce 0xfa40d780c10569)) (q (w 0x11640b480e906d6 0x18d41b883490096 0xc423381bf0abe 0x197a0dfc06507b6) (w 0x116431a8529053e 0x6fc2a885770a86 0x6b403283db0062 0x16540698004837f))))))) (q (q (q (q (q (q (w 0xee40df85f30a9a 0x6b60d6806f0062 0x39402382010af5 0xf6c2b8847901be) (w 0x18d40bf825b00ca 0x11e03283db04b6 0x11c0d6825d02ad 0x2bc288404780ca)) (q (w 0x11640b4800d075e 0x18d41b883490096 0x1942ff803107b6 0x1942c48047808e) (w 0x31c00d404b80de 0x6cc012842d0ea2 0x10a401883b90426 0x1bc2ed8467070a))) (q (q (w 0x1942f780470096 0x168423384870162 0x17bc1ed815b0096 0x20a00dc06f00ca) (w 0x52c0bd84a90142 0x146c00d82570002 0x49402585a100ce 0x184c2ed85ef02b6)) (q (w 0x1941ed80310772 0x166200dc06f008e 0x163c245859b012e 0xc41dc814f0096) (w 0x87400d80650852 0x18204bc06f008e 0x149400683010812 0x10541ce846101c2)))) (q (q (q (w 0x4d40a3828d051e 0x9042a881af0c4e 0xf6c21480310772 0x11c1c2828100ca) (w 0x2c600d848b00de 0x4242c94097812e 0x25c2f180b10096 0x10a401883b9043a)) (q (w 0x6c023806500de 0x95c09c818c8037 0xd4c03283db08ce 0x6e00d8001008e) (w 0x2018c0c30859 0x2f400040478186 0x1961bb80008097 0x1be02e80a101ed))) (q (q (w 0x122204bc7170471 0x2058c28107fa 0x10cc15240bd842e 0x37e11880008187) (w 0x2070c1630001 0x8bc00040e5849e 0x4e611980008213 0x20a7c2350001)) (q (w 0x2b400040bf817e 0x2e605c8000815b 0x20abc15d0001 0x954000415b84a6) (w 0x58e109800082bb 0x20c6c2150001 0x57c00041ad8512 0x59e0b3800082bf))))) (q (q (q (q (w 0x20b6c21d02d9 0x8fc00041b3885a 0x7060e48000837f 0x20e2c1e50001) (w 0x1c0c00041c98dbe 0x73637b80008397 0x20f1c2ff0001 0x1a2400041e58b22)) (q (w 0x1e00380008403 0x2105c76f0001 0x19fc00042138ece 0x85e28c8000842b) (w 0x210ec6370001 0x1d7400042278bba 0x8be25880008457 0x2118c4410001))) (q (q (w 0xfdc00042338886 0x8de3208000846b 0x211ec4350001 0x187c00040b5816a) (w 0x93e3758000847f 0x2007c00f0001 0x7a4000416582ca 0x86010800083d3)) (q (w 0x2129c3430001 0xc40004117822e 0x94612880008063 0x1312000c0250001) (w 0x6b409c40258142 0x9ec0cf418d831a 0x189c07386a4833f 0x6f40e741ad8916)))) (q (q (q (w 0x73e0778394837b 0xe5212ac45d01bd 0x105c3c5425789d6 0xabc2ff42698662) (w 0x3b42bb81c884db 0x58c2fe81e70252 0x12c0d941c984da 0x79c23581c90c66)) (q (w 0x137a0e4c5fd04da 0x12c2908633017a 0x177c2c08532817b 0x50c0b3852101aa) (w 0x356025814f046e 0x35413b865d0bfd 0x8fc11a878881ab 0x53e0af81cd058a))) (q (q (w 0xb040a786330c75 0x3542ca820b042e 0x15430340d58096 0x16c07d414f8446) (w 0x1684045859680b7 0x25e04b82a28117 0xc20b3c3810729 0xc6238815d01ba)) (q (w 0x22e157808b0b2a 0x18f414884ef0639 0x1bec1cc863f05fa 0x166c24581a902ce) (w 0x150c2cb81250b1e 0x16841fc83010116 0x1c441be85068117 0x1f603e82a2839b)))))) (q (q (q (q (q (w 0x13627781d30099 0x8e4270841d0e19 0x38c017852483cf 0x1a5419f420b8a02) (w 0x8241c4838b09d2 0x1542054c48b0152 0x8262a9800f0eb6 0x101c0d6829702ed)) (q (w 0x50c04584d70df6 0x9ec09c821d09ba 0x122c133816304ee 0x155408180470cba) (w 0x5de00785510772 0x51e0bb81470a9d 0x9ec0f782970359 0x5c401b864c82ef))) (q (q (w 0x5dc180818f09d2 0x79c0a1808b0b92 0x9ec1418139043a 0x58c2aa810304ee) (w 0x197402382cf0262 0xde2a581470aa6 0x75420d838b0619 0xde01b855a828f)) (q (w 0x58c0ad820b0461 0x13ac098854a82ef 0x8ec1b7854f0592 0x424238834906fa) (w 0xdc023854d0c4e 0x138413b828102c6 0x1554081832d0936 0x1074073848b051a)))) (q (q (q (w 0x39e245828d0e1a 0x5dc100866d0115 0x153402384ef03b6 0x9ec141803700c2) (w 0x197418782af04ee 0x154c24586270e1a 0x822030c28d01ce 0x1843868417055e)) (q (w 0x8f40454061851a 0xfe01f84cc81cf 0x1d0a084c15d01a9 0xbcc04b819f09de) (w 0x49c197816709d2 0x69c04540978916 0x57e0af808a82cf 0x1c6a036c06d0115))) (q (q (w 0x7940434177871e 0x704149408783be 0x2d20c7c1630086 0x3f401482550456) (w 0x15040ae811f0172 0x152205ac0d701da 0x3f4128818f01fe 0x3b42a0815d016e)) (q (w 0x2e608f80d7016a 0x22c3c3829b0329 0x14c0348075017a 0x14c402c853280d3) (w 0x49c05a80690a72 0x4041b9802101fa 0x8cc1298143023e 0x3b42a08163000e))))) (q (q (q (q (w 0x2e4025815d01ae 0xde01b854c80d3 0x2d629381250a69 0x2e609081270a9d) (w 0x144c05ec1c5000d 0x3f60b1847101d2 0x2f62b981630179 0x1c017807f010d)) (q (w 0x38403c82930492 0x2f422280bf0396 0x6fa017c57302c6 0xe4203cc4450eae) (w 0x1940f2824703be 0x38411381e30526 0x1fe0b180bf0396 0xa542a480430721))) (q (q (w 0x182400381af03fa 0x18142e081630152 0x1e403f846f0c06 0x15cc2f8802f0c16) (w 0x2d407e8037024a 0xbe08f80690172 0x3a408d80810b91 0x10c1c785c88087)) (q (w 0x47c03080b9016a 0xde08b8069006e 0x10e08c823b0229 0x3c30084010c15) (w 0x1e630484170c06 0xa640e186a50791 0x1c3424e80490522 0xac17e860b080a)))) (w 0x18142e08079019e 0xdc092860903ee 0xae017815b0116 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,81922609872948),(2,8412152194057900466201),(3,828760199649312820),(4,436889300592959505),(6,1687685),(7,15504023604),(9,1687687),(11,1687699),(12,657604719426961424),(13,2040039),(14,26391030702085),(15,37936372719621),(16,10268672052),(18,238718270792998917),(19,2150098844208105591415719610859524),(21,131948710625313),(22,144296839433610434885571216589253932892164),(23,12348456993),(24,14429659188),(25,14499438108649850052614),(26,53331481927712),(27,3489931288),(28,3800484196624749502471),(29,9150670557828076929200),(31,3173159772537013551108),(32,391858250309730311),(33,999900832840499342),(34,135250803105844),(35,1220660),(37,10268876852),(38,60480052142127),(39,786485),(40,68723033874452),(42,391835709717291015),(44,6788964825709895409737),(45,184665178586120197),(47,463922444504735782),(48,105013562023960),(50,103915527094324),(52,10268082209),(54,84121834545192),(55,328791911534084101),(61,8892267487368991350926),(62,4161118240),(65,252559716803036370987714134020),(68,56630687965263),(69,1376296),(73,549493036112060435),(75,4612163453319438155793),(76,105015374389413),(81,108097937136992260),(82,563012079385419817),(83,62128917241929),(86,10000425012),(88,68726724927524),(89,37782510936674313209085984),(90,83572547657744),(92,10200817681),(95,10000310324),(97,508958990064287776),(98,138847336247944987162983787179521521811460),(102,108099036648620036),(103,901179),(105,30831335079365232870891545),(106,8449572657244570042420),(108,56629546836000),(109,84122774044744),(111,828760198978109492),(114,1107989974287040564),(115,125906698272808),(129,548888),(132,1031441972680376372),(134,131951194325124),(137,932349587209011350),(139,8321925144),(142,553977392339886100),(152,68724644716614),(153,277329399876705093782939549700),(154,68726859505751),(155,8214685406528861160272186181124128),(156,846774597487591476),(157,10939768893),(160,129757943210147),(163,563006584109260870),(167,123615875086331373792002073),(168,454903698095767557),(169,88255274419400942389723140),(170,110016861820450416188031020),(171,92919806599220),(173,12416524340),(174,12416393268),(175,125905154768936),(176,1062977070778040526),(177,1466420),(178,81922609283096),(179,8560118009300698333224),(180,8892375605649576943782),(181,1026915284316102788),(182,1026915284114505781),(186,1324083581899038726),(187,14967038048),(189,29139474259987),(192,122060220809414),(195,463926290983280672),(197,118207634505852),(198,102815344263220),(203,67077122302031),(204,609131485068645592466734481503),(205,463922444504735806),(206,56630956449865),(207,1842040974185308206),(208,72846340682231216505757705),(209,2271892347914856037619194541916176),(212,8389091360),(215,147),(216,126458266853510),(217,1107986673470439476),(218,102266259734690),(221,65289927088808932613865604),(222,55531914272813),(224,828760199582089268),(225,8389353532),(227,9445818464106941546704),(228,117658012811350),(230,40878122108415084103726418137956098056),(231,436900842579353621),(232,15906668685),(236,56629546967087),(238,11953940559863398596612),(240,101166815166614),(243,14905532219791767978028),(244,968375086095712308),(245,1071953480082833553),(246,152458630924802334858062705820768063848457),(248,80273342496881),(255,689131017068421244),(256,103365100077108),(257,1085469776657268881),(259,15089828501747556081668),(264,1787960941393371154),(265,1031425481684066356),(266,101166076821556),(276,436896997912944672),(278,6510272537),(279,125904350126132),(284,222108462866476),(288,16712007833),(289,53330340872217),(290,19949194669693524028571654),(291,104465954029718),(295,846777896962039860),(297,11007107124),(299,14942340134596652843040),(303,8389492795),(305,2535603291982109986538777494413356),(306,16644776003),(307,68727664844845),(308,508963389251854377),(310,14362001461),(329,12819202210),(335,563005482785480745),(340,80273342496835),(343,1024053),(345,887298196832829572),(346,896305396087570564),(347,950348591616016516),(348,124804368744580),(350,2150190453584401461496005454520324),(353,1459221259950268420),(355,15302434948),(363,12027736546106405347334),(369,14647043593583743614985),(370,7315234848),(375,32040297616812779986280454),(377,15053020595190753755202),(378,932334193106534532),(396,9076770979996205965462),(398,53330475089945),(403,32989308690452),(404,360328106927792153),(406,1024059),(411,107),(427,562979093835227141),(447,1085494519158989007),(468,4899495977),(478,7181492294),(506,876638),(509,8389492789),(517,13429734148748914294828),(518,84030527453283572114432018),(529,1819512527668027438),(531,131407076245678),(533,68723503702052),(535,95669055668379),(536,328789163828871193),(546,10134519904),(547,10847149439983603220486),(550,508963389251969097),(571,40133852315665),(575,8892267488468502978696),(577,8191129076934129139854),(578,1085497268072390820),(583,1121515065209725076),(587,29140346839060),(592,499953440211329074),(596,436889298781020180),(601,328780366661976081),(603,3726571094801937383449),(605,40133852299281),(606,277330607474187983474303238160),(607,1823994134176776196),(608,1842008532686258180),(611,3252501),(613,3252503),(614,3173137230899041058820),(615,2875675),(616,3252517),(617,1044962118283829335),(620,1769972931565568044),(622,1783483730447679532),(624,1819512527466643500),(628,14942340130748496445506),(631,8187682863),(634,3318085),(636,3318087),(638,3318111),(641,80273342496875),(642,2435204416456364179460),(645,328789163828887577),(646,1026900988382969956),(647,16040042590),(648,80273342496892),(653,391853301903335431),(655,14966071328),(656,963850593599782998),(657,1035908187637710950),(658,684627416702812184),(663,80273342496840),(672,1335320),(675,47833453633555),(676,80273342496864),(683,3154452512),(686,463918595274121235),(688,495452590436966473),(692,454900949786730537),(693,495452590638293065),(695,1941629),(698,51682885181459),(700,463918595878494230),(702,29140078297108),(703,2150098844208105591415721020260358),(705,463924093772177430),(707,1116972980930379896),(718,53330475188249),(729,391853304252145685),(735,2048766033420227578026672261546020),(740,13825671192),(746,62128917127193),(748,238713322386694149),(756,596751783477453641077641846920),(758,119305065267224),(771,15089733919008555704326),(779,3800421132488487018521),(786,463922444504809545),(787,8389378110),(789,463922444504735766),(790,68722496970784),(791,1335449),(793,84122774044758),(798,262470492037476332793191841836),(799,8389607469),(803,101715093651496),(810,136903292125337),(814,1024060),(816,454896551270432809),(819,53332153090118),(820,508960090515644448),(821,62126433837088),(824,328785314934104084),(826,53332622778385),(828,2150190453584585897409895756611588),(838,328801260268757017),(841,360328107062009881),(854,1044961022799282309),(859,68723503702036),(861,6510272592),(863,53332152991795),(864,6510272544),(870,60480052568102),(871,33551491928950896100589612),(876,17614177713508382658974751463701684228),(878,32038674249289998237229062),(880,67627347927110),(882,499952890321297440),(890,68727060881502),(899,62129655570480),(902,8389509182),(909,1687648),(911,68727664451629),(915,56631425687559),(917,59380540940324),(919,770107),(921,67076719501344),(923,6789090952341408063624),(924,454892702778335252),(925,108312969494662),(926,8389287996),(928,454889953395154949),(929,3221610528),(930,972878684850626695),(932,74355948470770904139636744),(939,1548413),(941,8389533797),(948,53332421566496),(952,6510272579),(955,68727060881470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2651560,get4 s2651560 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2651560 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3c300875b0c15 0x7dc01587070c06 0xbc0ad808b0c12 0x182a015c037024a) (w 0x19410181eb0a1e 0x50c0b78139031a 0x11c2f084310a16 0x15cc0ad808b02c6)) (q (w 0xbc0348121016a 0x1260158037024a 0x12414d86270c15 0x10ba024c037024a) (w 0x14c03d804308fe 0x1c6c0ca833d0102 0x9dc14e82010286 0xdf4305865d008e))) (q (q (w 0x56c045811f0092 0x15cc0348121016a 0xac01b8125005e 0xbe1d485b88057) (w 0x1a3404581a105d5 0xf3c00482c90032 0x1cec15d82b9021a 0x262a482b3027a)) (q (w 0x2201bc2af0a21 0x14bc08683d508de 0x4ec1594009858e 0x1cec3ab81388087) (w 0x552024c2b3027e 0x145c179848d0e3e 0x12404f80a10982 0xca416682d30656)))) (q (q (q (w 0x5041f1808b0d1a 0x150400485230ade 0x140c0f8810d013a 0x152429782bb0552) (w 0x2615982c70746 0x122021c0430d6d 0x162c0048043008e 0x2e405a40098566)) (q (w 0x1260eb804c8087 0xe2026c2d5028d 0x98404540398736 0x1a61f3808a80cb) (w 0x22a03cc1590115 0xf74045407f87c6 0x27612d808a810f 0x22a054c2050115))) (q (q (w 0x1d404540b583f6 0x1ce039808a80eb 0x22a038c0710115 0x55c045406b80d6) (w 0x2f612c808a8173 0x22a070c15b0115 0x5fc04540fd82f2 0x4560be808a81ff)) (q (w 0x5aa045c1a50115 0x147c0bb41198312 0xad407c80c706de 0x152208dc067056e) (w 0x1494238811b024a 0xf54297807f0362 0x15bc0b0411b821a 0x144408d82f50572))))) (q (q (q (q (w 0xffc0a180b08237 0x1dc1b981ba8163 0x1fc1da4077810a 0x49e1168548810b) (w 0x1fc04280b10761 0x144415c8009021a 0x11b435d852080ff 0x12940cc8520810b)) (q (w 0x2141e58415026a 0x144424582b50572 0x2f403b8166810b 0x6ac05a852102da) (w 0x43420a84270ad6 0x1de29182f50a1a 0x21403b84ad038d 0xd0403f8473021a))) (q (q (w 0x6600c833305ea 0x2f402c81b10a41 0xea02cc5110a46 0x214191808f03a2) (w 0x640548075025e 0x11cc0868059010e 0x18bc297854900fe 0x46c14f850c8033)) (q (w 0x3b429085410502 0x28a01dc0190a22 0x115410780230082 0x52c3308569044a) (w 0xffc1fd404181da 0x14342158143076e 0xae400482810082 0x6601d80190a22)))) (q (q (q (w 0xee0b1815d049d 0x6628887570032 0x150415b80090ca9 0x2607680190b0e) (w 0x2ca00cc4ef0979 0x4ec1cc83050386 0xaa41be8181056a 0x152409283490a22)) (q (w 0x4941ca80090a4a 0x10600485250a92 0x148400481270a49 0x16608a80418082) (w 0x10203ac4f703b9 0x60c0c281b50222 0x304057804080ef 0xaf401e808280ff))) (q (q (w 0x1ce40a880f7041e 0xf625b80670296 0x22a042c0b904a5 0x22e123824d0132) (w 0x112047c0fd0369 0xbec0d140458ae6 0xcb431f81e68133 0xb3c0ce813109d2)) (q (w 0x18142e0804d0916 0x852051c5e10c16 0x11bc02240b182be 0x182c15780a30c06) (w 0x28e13e8326808b 0x2ce1ae830906b5 0x10205ac0ad0081 0x3600b8013001a)))))) (q (q (q (q (q (w 0x11541a280250db1 0x1cc01b40138c4a 0x1e402c401780da 0x3ac0f440258116) (w 0x17c201bc0e1022a 0x191c06a4045808a 0x1b6040800c80b3 0x5a039c0450a9d)) (q (w 0x133203cc10701a2 0xac335408b8e4e 0x7b2052c0a50506 0x4402040bd80c6) (w 0x12ca005c0150016 0x2e40c540118246 0x58c00081b301be 0x22000c03701c2))) (q (q (w 0x1b404640098176 0xcf400640158256 0x12aa00ac0a9002a 0x120a036c4a5023a) (w 0xcf4040807b071e 0x236005812b01d2 0x65c20d82cd0dc1 0x30608781128177)) (q (w 0x91c0db8219011d 0x2c14682390496 0x6d410c824a811f 0x154a068c00b0526) (w 0x1ac02040d5816e 0x41e00581b480d7 0xa4a003c00b000d 0x2c03b410d8016)))) (q (q (q (w 0x1de15786228017 0x41408080ab002d 0x5c40248192802f 0x41615786208203) (w 0x32087c2af0c31 0xdc407481118632 0x44e03b84690692 0x19c208dc0ff09a5)) (q (w 0x67419582f30c0e 0x8a41c2851b072e 0x2ac004411d824a 0x2ae14a85e88013) (w 0x1862093c1c90a99 0x11342f7412f8036 0x182c08985ff025e 0x1e400b412f80ee))) (q (q (w 0x4a424740178252 0x5e032801680f3 0x4bc3104065816e 0xdd400b40b7855e) (w 0x5e00d855301aa 0x52032c0650a95 0x44c136412f80e2 0x2ac01280d0826b)) (q (w 0x1aa012c0a902ce 0x6bc012c02500e2 0x44063853d0256 0x66a008c12501ea) (w 0x28425f80c7011e 0xe14092851b013e 0x176c2f780110b06 0x44c30586190c3a))))) (q (q (q (q (w 0x4d405b80690036 0x4603b809d08d6 0x52035c6c10269 0x11dc07c853500a6) (w 0x12fc04782a2802b 0xa0407d805d00a7 0x1c4050805280e3 0x5406380c90196)) (q (w 0x2dc03585c10c0a 0x1dc04e846b026a 0x1782008c0110502 0x1112008c01100d6) (w 0x10c0d78025025e 0x44c008811f024a 0x11ac05b806901da 0x43a008c077013a))) (q (q (w 0x47200ac0770036 0x13c1c2877107ea 0x4609a8011002a 0x178200ac22d0269) (w 0x1d2008c0150022 0x4400b4015840e 0x94021401780ee 0xd7c06386c1023e)) (q (w 0x2740d78385059e 0x2dc034846b0482 0x44093801700ee 0x160c09340178226) (w 0x332012c1130022 0x5cc02f404386ae 0xe1433383470086 0x44c0088127059e)))) (q (q (q (w 0x156c012c6bf004a 0x1dc00d8553059e 0x44c0088127002e 0x6c06a80788087) (w 0x1dc02183750022 0x1d14004848e8037 0xdd412e853d025a 0x49c1c2867500ee)) (q (w 0xb3c01281130022 0x4409380170036 0x192004c0430226 0x4400480770bda) (w 0x6e008854a802f 0x178a012c0090bdd 0x6c14f824107c2 0x2dc03b80250502))) (q (q (w 0x1ca004c0170012 0x2600481130022 0x4602785d50209 0x4400bc2af0ab5) (w 0x15c02e80268023 0x544041401b81f6 0x560788014804b 0x1b3c31e81d90e19)) (q (w 0x1340ce813100a2 0x732013c0a3059e 0xbaa021c1230666 0x3201fc0f9007e) (w 0x186404380ff02d2 0x1862027c5ff0022 0x1864043860b0236 0x312027c04f0022))))))) (q (q (q (q (q (q (w 0x12dc033802f0bb2 0x32029c14b02f6 0x17fc30c801106fe 0x17c069861280bf) (w 0x26a02fc04f0c16 0xd2c10d80af0016 0x4cc020840f018e 0x50c0a486ad090a)) (q (w 0x134c0b781850322 0xbc214839f07aa 0x4ca005c38500ce 0x3bc012406580de) (w 0x52c02980650196 0xe142ba800b0c26 0x1864033802f0852 0x17c02780110c16))) (q (q (w 0x18c021400b855e 0x1b34250831c804b 0x139c0a981f90736 0x137426c86dd09a2) (w 0x124148831c8087 0x83c04a8042809f 0xcdc00d84cd04f2 0x15c2be80f50976)) (q (w 0x13c09280fb00ba 0x1b741be872e8037 0x11c41e0834906d2 0xab415882650b7a) (w 0x31c02b804f0036 0x49407a80fb0afa 0x182c004833708e6 0x2600580110852)))) (q (q (q (w 0xfc01684f50585 0x2f41478239006a 0x27c05082430b3a 0x6e19b804f024a) (w 0xb8c169803903b9 0xe626e84f5097e 0xcdc00d82790846 0x13c092809f0142)) (q (w 0xefc17386e48037 0xcc26a8175088e 0x22c07c403380ae 0x6e410f84530066) (w 0x6c13f807d0486 0x13c092809f0142 0xb4c0ee401b8bb6 0xb4019c4f5097e))) (q (q (w 0xa441478239017a 0x1382016c2a3054e 0x1243a140398072 0x182a01cc2790072) (w 0x10a400580090036 0x18aa004c2af0022 0x182a00dc385039e 0xb3c1de8027045a)) (q (w 0xb601c802c804f 0x1cac22a80150af1 0xb9415381b9043e 0x2842ae802d04fe) (w 0x262016c2cf077a 0x18ac17582ed0716 0xb409080ef01e6 0x10a40ce80270036))))) (q (q (q (q (w 0x1b7200dc2cf077a 0xf0405181db00a2 0xac42ed85b30ac2 0xb3c1de801b0006) (w 0xe00580110012 0x260a284970861 0x1b425384910719 0xa7427e850b0776)) (q (w 0xb342bf84230532 0xcdc004867105a6 0x12a40338101005e 0x88422987268037) (w 0x7c0ee40278afe 0x1a34211829d09ea 0x9c01e86710036 0x3dc00483370202))) (q (q (w 0xc005802f00ce 0x138425b80328013 0x284033802f0cf2 0x133c085401b813e) (w 0x9ac20d8379071a 0xa3c24980cf0b3a 0x7e13c820d0e5e 0x6c0a281f30861)) (q (w 0x19c0808337003e 0xc0058009013e 0x68c090814e8013 0x10a40ce838505e6) (w 0xbc30b82fb0026 0xb3c1de86930112 0x4400580030012 0xe15785ef002e)))) (q (q (q (w 0x261c18089072d 0xc06e83490221 0x2e001837308e2 0x41a008c2af0bfe) (w 0xcf403d810d0182 0x7fc055800d0102 0x35c0d781290a7a 0x2c02283850cea)) (q (w 0x188400180110bde 0x11405385ee8027 0x4c00180110016 0x191c10a4003855e) (w 0x2e001804b02be 0x32008c0030041 0x9429e800d811a 0xd24008855b08e2))) (q (q (w 0x2009c5ef0bfe 0x19a406181f708e2 0x17bc00986210662 0x442ad81250bfe) (w 0x8b42ad40018006 0x630580010022 0xb3c07c80230029 0x4603386170ce2)) (q (w 0xdc05882130169 0x4e001816301c2 0x5600180590a99 0x152a00bc0030489) (w 0x6e001815f04a6 0x184123811502c9 0xc00080e10162 0x9dc39e8578803f)))))) (q (q (q (q (q (w 0x3c07380c70aa6 0x6c000800b003e 0x2e0018013002a 0x5742ef84710365) (w 0x152c025822f01b6 0x4242a640138006 0x3429340158006 0x9a405d8559012e)) (q (w 0x40ae85530a9e 0x4c00583370206 0x4e001800f002a 0x149200dc0030061) (w 0x18407280e301d6 0x11c400982130036 0xc00a800102c6 0xa8c09b82388027))) (q (q (w 0x9dc31680090386 0xec2f385e50056 0x152c0018001001e 0xea004c00b0206) (w 0x5600080030eae 0x67c12f866b0815 0x13a4179863d0a2a 0xd431680d90ed2)) (q (w 0xe8c2e4802b0602 0x154c16785550002 0x3c081800b002a 0xd4c03980030012) (w 0x11c05840098026 0x14c2005c00301c2 0x122c0068197012e 0x177c2dc85e50bc2)))) (q (q (q (w 0x36001800f0002 0x1ddc37a80a504c5 0x122c2dc85e50bc2 0xc19b800f0002) (w 0xcdc005800d0bd6 0x131c265840c801b 0x6a407c84dd0122 0xac338862d0aae)) (q (w 0x4e0018067066e 0x24006800b0002 0x1784004822d001b 0x74c0d482ee802b) (w 0xac2828017003a 0x4406480030c2a 0x19c402a862d01f2 0xc1d480670056))) (q (q (w 0x41d1800d002a 0xc004800b001e 0x2e00180de8013 0x2fa006c0030159) (w 0xc0b1400f8006 0x5600181b28023 0x84200ec0030381 0xc002401f8006)) (q (w 0x1e0018006800b 0x94a010c00302c9 0xc08b40238006 0x9e001804a804b) (w 0x2e2016c00302b9 0xc015402f8006 0xc600180e08057 0xda019c0030075))))) (q (q (q (q (w 0xc04240378006 0xa9412b82388007 0x99c39980970032 0x6624580350352) (w 0xd601a825709c1 0xc401b80210029 0xd42a5402188e2 0x9424582670352)) (q (w 0x40c2a880210aae 0x2400d80e90056 0xdc03f80148043 0xcdc01080050062) (w 0x8600480e908e2 0x2e007802f0015 0xa3c0de80350bbd 0xe6c1518187054e))) (q (q (w 0x18cc00a846f0bea 0x16f401583370006 0x9dc01680270be6 0x14ca001c0090066) (w 0xa40fa80d70e6e 0x9dc0018119054e 0x8c019802d003a 0x240158011004e)) (q (w 0x17fc00c85de8007 0x17cc001854d000a 0xac19b80210b7a 0x38c00a40038012) (w 0xdc0058041001a 0x1623880110062 0x178400280130c15 0xc2f8801b0a9e)))) (q (q (q (w 0x3a414687488007 0x153c15285e100ce 0x6c23880110042 0x140fb802b000a) (w 0x1d6c2ff40058006 0x2400180050be6 0xc01586c08007 0xc407e81e0800b)) (q (w 0xc40058445000e 0x16fa003c0050022 0x5343a08457068a 0x3d2005c4bf003e) (w 0x2c06483470126 0x1542e0839b009a 0x1374270835300e6 0x180424582670aae))) (q (q (w 0x1401581a90c0a 0xb5a005c0090006 0x151c07c80b300ce 0x3602a80c9068e) (w 0x3425f801700b5 0x138427c800b05de 0x6a4003855700aa 0x1cc30082670056)) (q (w 0x122c30285c106a6 0x2400180050002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h91 h96 h100 h106 h110 h122 h127 h188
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2651560 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1221,Z2764,(R Z4133 u112 112)⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),(R Z3099 u122 122),(R u79 Z335 79)⟩,⟨Z614,Z1958,Z3668,Z614⟩,⟨Z972,(R u63 Z2385 63),Z4008,Z972⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2838,(R Z4163 u126 126)⟩,⟨Z473,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u63 Z3226 63),Z473⟩,⟨(R u32 Z794 32),(R u101 Z1999 101),Z3854,(R u32 Z794 32)⟩,⟨Z1038,Z2537,(R Z4032 u126 126),Z1038⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1378 91),Z2907,(R u1 Z104 1)⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1734 u42 42),Z3327,(R u106 (R u78 Z503 78) 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2059 u100 100) u102 102) u112 112),Z3921,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1083 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4085 u112 112),(R u21 Z1083 21)⟩⟩,⟨⟨Z158,Z1440,(R u121 Z2943 121),Z158⟩,⟨(R u79 Z551 79),(R Z1814 u100 100),Z3524,(R u79 Z551 79)⟩,⟨Z925,Z2201,Z3983,Z925⟩,⟨(R u85 Z1157 85),Z2684,(R (R Z4105 u100 100) u112 112),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1230 u96 96),Z2771,(R Z4137 u112 112)⟩,⟨Z401,(R u78 Z1532 78),Z3105,Z401⟩,⟨Z618,(R u37 Z1969 37),Z3692,Z618⟩,⟨Z989,(R u63 Z2394 63),(R Z4013 u126 126),Z989⟩⟩,⟨⟨(R u65 Z64 65),Z1328,Z2859,(R u65 Z64 65)⟩,⟨Z488,Z1659,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z488⟩,⟨(R u79 (R u78 Z804 78) 79),Z2019,Z3899,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4040,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1389 91),Z2911,(R u65 Z126 65)⟩,⟨Z516,Z1765,Z3424,Z516⟩,⟨Z897,(R u121 (R u106 Z2093 106) 121),Z3927,Z897⟩,⟨(R u85 Z1107 85),Z2639,Z4089,(R u85 Z1107 85)⟩⟩,⟨⟨Z172,(R u21 Z1452 21),(R u121 Z3028 121),Z172⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3557,(R u91 (R u79 Z557 79) 91)⟩,⟨Z930,Z2219,Z3992,Z930⟩,⟨(R u85 Z1170 85),(R Z2696 u100 100),(R Z4109 u100 100),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1256 u27 27),(R (R Z2803 u102 102) u126 126),Z4144⟩,⟨(R u1 Z408 1),(R u63 (R u32 Z1562 32) 63),(R u63 (R u57 Z3117 57) 63),(R u1 Z408 1)⟩,⟨(R u78 Z650 78),(R u37 Z1974 37),Z3773,(R u78 Z650 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2429 u109 109) u112 112) u127 127),Z4021,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1338 u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z71 65)⟩,⟨(R u106 Z495 106),(R u37 (R u1 Z1678 1) 37),Z3317,(R u106 Z495 106)⟩,⟨Z830,Z2028,(R Z3906 u100 100),Z830⟩,⟨(R u85 Z1068 85),(R Z2588 u122 122),Z4044,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1393 91),(R u57 Z2926 57),(R u65 Z130 65)⟩,⟨(R u79 Z539 79),Z1774,Z3491,(R u79 Z539 79)⟩,⟨Z903,(R (R u106 Z2167 106) u122 122),Z3932,Z903⟩,⟨(R u85 Z1112 85),Z2645,Z4094,(R u85 Z1112 85)⟩⟩,⟨⟨Z179,(R u85 Z1490 85),(R u121 (R u91 Z3041 91) 121),Z179⟩,⟨Z567,(R u37 Z1876 37),Z3633,Z567⟩,⟨Z943,(R u106 Z2252 106),Z3998,Z943⟩,⟨Z1189,(R u37 (R u21 Z2716 21) 37),(R Z4124 u112 112),Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u91 Z1274 91) 121),(R u63 Z2814 63),(R Z4152 u126 126)⟩,⟨(R u65 Z437 65),(R u32 Z1609 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z437 65)⟩,⟨(R u79 Z774 79),(R u101 Z1995 101),Z3820,(R u79 Z774 79)⟩,⟨Z1022,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4026,Z1022⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1372 91),Z2889,(R u1 Z91 1)⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),Z3321,Z499⟩,⟨(R u21 (R u1 Z849 1) 21),Z2034,Z3911,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1077 21),Z2594,(R Z4079 u100 100),(R u21 Z1077 21)⟩⟩,⟨⟨Z151,(R u91 Z1428 91),(R u121 Z2935 121),Z151⟩,⟨(R u79 Z545 79),Z1808,Z3517,(R u79 Z545 79)⟩,⟨Z921,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3936,Z921⟩,⟨(R u21 Z1140 21),Z2677,Z4098,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u32 Z1501 32),Z3095,(R u78 Z284 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3649,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),(R u37 Z2291 37),Z4003,(R u91 Z967 91)⟩,⟨Z1205,(R u101 (R u85 Z2742 85) 101),Z4128,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1224,Z2767,(R Z4134 u112 112)⟩,⟨(R Z349 u69 69),(R u32 Z1515 32),(R Z3100 u122 122),(R Z349 u69 69)⟩,⟨Z615,(R u37 Z1959 37),Z3670,Z615⟩,⟨(R u91 Z980 91),Z2387,Z4009,(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2839,(R Z4165 u126 126)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u63 Z3231 63),(R (R Z481 u14 14) u42 42)⟩,⟨Z795,Z2011,Z3866,Z795⟩,⟨Z1039,Z2541,Z4036,Z1039⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1384 91),Z2908,(R u65 Z116 65)⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1737 u42 42),Z3328,(R u106 (R u78 Z504 78) 106)⟩,⟨Z883,Z2064,Z3922,Z883⟩,⟨(R u21 Z1085 21),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4086 u112 112),(R u21 Z1085 21)⟩⟩,⟨⟨Z159,(R Z1446 u96 96),(R u121 Z2944 121),Z159⟩,⟨(R u91 Z554 91),Z1819,Z3525,(R u91 Z554 91)⟩,⟨Z926,Z2205,Z3984,Z926⟩,⟨(R u85 Z1158 85),Z2686,(R Z4106 u100 100),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1235,Z2776,(R (R Z4139 u112 112) u126 126)⟩,⟨Z403,(R u78 Z1543 78),(R u63 (R u57 Z3106 57) 63),Z403⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1970 37),Z3752,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z990,(R u63 Z2399 63),(R Z4014 u126 126),Z990⟩⟩,⟨⟨(R u65 Z65 65),Z1331,Z2862,(R u65 Z65 65)⟩,⟨(R u106 Z489 106),(R u37 (R u1 Z1666 1) 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u106 Z489 106)⟩,⟨(R u79 (R u78 Z805 78) 79),Z2022,Z3901,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4041 u112 112),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1390 91),(R u57 Z2923 57),(R u65 Z127 65)⟩,⟨Z521,Z1770,Z3425,Z521⟩,⟨Z898,(R u121 (R u106 Z2100 106) 121),(R Z3928 u100 100),Z898⟩,⟨(R u85 Z1108 85),Z2641,Z4090,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,(R Z1470 u157 157),(R u121 (R u91 Z3029 91) 121),Z173⟩,⟨(R u91 Z558 91),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3602,(R u91 Z558 91)⟩,⟨Z932,Z2220,(R Z3993 u100 100),Z932⟩,⟨Z1180,(R Z2697 u100 100),(R Z4110 u100 100),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u91 Z1265 91) 121),(R (R Z2804 u102 102) u126 126),(R Z4146 u126 126)⟩,⟨(R u1 Z414 1),(R u91 (R u79 Z1591 79) 91),(R u63 (R u57 Z3118 57) 63),(R u1 Z414 1)⟩,⟨(R u79 Z771 79),(R Z1983 u167 167),Z3810,(R u79 Z771 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R Z4022 u100 100),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184),Z87⟩,⟨(R u78 Z496 78),(R u101 (R u65 Z1692 65) 101),Z3318,(R u78 Z496 78)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2029,Z3908,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1069 85),(R Z2589 u122 122),Z4045,(R u85 Z1069 85)⟩⟩,⟨⟨Z141,(R u91 Z1422 91),(R u57 Z2927 57),Z141⟩,⟨(R u91 Z541 91),Z1775,Z3496,(R u91 Z541 91)⟩,⟨Z906,Z2170,Z3933,Z906⟩,⟨(R u21 Z1130 21),Z2646,Z4095,(R u21 Z1130 21)⟩⟩,⟨⟨Z181,(R u85 Z1493 85),Z3052,Z181⟩,⟨Z576,(R u37 (R Z1888 u5 5) 37),Z3635,Z576⟩,⟨Z946,(R u106 Z2253 106),(R Z4000 u112 112),Z946⟩,⟨(R u32 Z1193 32),(R u37 (R u21 Z2719 21) 37),Z4125,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1277 91) 121),(R u63 Z2823 63),Z4155⟩,⟨Z455,(R u32 Z1614 32),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z455⟩,⟨(R u79 Z775 79),(R u101 Z1996 101),Z3821,(R u79 Z775 79)⟩,⟨Z1032,(R u57 Z2490 57),Z4028,Z1032⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1373 91),Z2894,(R u1 Z92 1)⟩,⟨(R u106 Z500 106),Z1712,Z3322,(R u106 Z500 106)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2035,Z3913,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1078 21),Z2613,(R Z4080 u100 100),(R u21 Z1078 21)⟩⟩,⟨⟨Z155,(R u91 Z1429 91),(R u121 Z2937 121),Z155⟩,⟨(R u91 Z546 91),Z1809,Z3519,(R u91 Z546 91)⟩,⟨Z922,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3938 u126 126),Z922⟩,⟨(R u21 Z1142 21),Z2678,(R Z4099 u126 126),(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u32 Z1504 32),Z3096,(R u78 Z287 78)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3661,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z969,(R (R Z2299 u46 46) u173 173),Z4004,Z969⟩,⟨Z1215,(R u101 (R u85 Z2745 85) 101),Z4129,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1227,Z2768,(R Z4135 u112 112)⟩,⟨Z353,Z1518,(R Z3101 u122 122),Z353⟩,⟨Z616,(R u37 Z1960 37),Z3689,Z616⟩,⟨(R u91 Z982 91),(R u63 Z2388 63),Z4010,(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2856 u127 127),(R u1 Z45 1)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R (R Z484 u14 14) u42 42)⟩,⟨(R u32 Z796 32),Z2016,Z3868,(R u32 Z796 32)⟩,⟨Z1040,Z2551,Z4037,Z1040⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1387 91),Z2909,(R u65 Z117 65)⟩,⟨(R u106 Z505 106),(R u106 Z1758 106),Z3412,(R u106 Z505 106)⟩,⟨Z894,(R u57 Z2076 57),Z3923,Z894⟩,⟨(R u85 Z1103 85),Z2630,Z4087,(R u85 Z1103 85)⟩⟩,⟨⟨Z160,Z1447,(R (R u121 Z2945 121) u122 122),Z160⟩,⟨(R u91 (R u79 Z555 79) 91),Z1822,Z3545,(R u91 (R u79 Z555 79) 91)⟩,⟨Z927,Z2217,Z3990,Z927⟩,⟨(R u85 Z1166 85),Z2688,(R Z4107 u100 100),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),Z2777,Z4142⟩,⟨Z404,Z1553,(R u57 Z3111 57),Z404⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1971 37),Z3755,(R u79 (R u78 Z645 78) 79)⟩,⟨Z992,(R Z2404 u15 15),Z4017,Z992⟩⟩,⟨⟨(R u65 Z68 65),(R Z1336 u122 122),Z2863,(R u65 Z68 65)⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3313 u96 96) u112 112) u126 126) u127 127),(R u78 Z491 78)⟩,⟨(R u79 Z808 79),Z2025,Z3904,(R u79 Z808 79)⟩,⟨(R u85 Z1062 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4042,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1391 91),(R u57 Z2924 57),(R u65 Z128 65)⟩,⟨(R (R Z533 u15 15) u27 27),Z1771,Z3427,(R (R Z533 u15 15) u27 27)⟩,⟨Z899,(R u121 Z2106 121),Z3930,Z899⟩,⟨(R u85 Z1109 85),Z2642,Z4092,(R u85 Z1109 85)⟩⟩,⟨⟨Z175,(R u85 Z1482 85),(R u121 Z3039 121),Z175⟩,⟨Z565,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3613,Z565⟩,⟨Z934,Z2221,(R Z3994 u100 100),Z934⟩,⟨Z1182,Z2700,(R Z4111 u100 100),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1268 121),Z2806,Z4148⟩,⟨(R u1 Z421 1),(R u91 (R u79 Z1596 79) 91),(R (R (R Z3155 u109 109) u126 126) u127 127),(R u1 Z421 1)⟩,⟨(R u79 Z772 79),(R u101 Z1985 101),Z3816,(R u79 Z772 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4024,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,(R Z1340 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184),Z88⟩,⟨(R u78 Z497 78),(R u101 (R u65 Z1698 65) 101),Z3319,(R u78 Z497 78)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2031,(R Z3909 u112 112),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2591 u122 122),Z4046,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z149,(R u91 Z1423 91),(R u57 Z2928 57),Z149⟩,⟨(R u79 Z543 79),Z1782,Z3500,(R u79 Z543 79)⟩,⟨Z908,Z2181,Z3934,Z908⟩,⟨(R u21 Z1131 21),Z2674,Z4096,(R u21 Z1131 21)⟩⟩,⟨⟨Z184,Z1496,Z3083,Z184⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1894 101),Z3639,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R u106 Z2265 106),Z4001,(R Z957 u27 27)⟩,⟨(R u32 Z1199 32),(R u37 (R u21 Z2720 21) 37),Z4126,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,(R u63 Z2824 63),(R Z4158 u126 126)⟩,⟨Z459,(R u32 Z1620 32),(R (R (R Z3183 u46 46) u58 58) u190 190),Z459⟩,⟨(R u79 Z776 79),(R u101 Z1997 101),Z3823,(R u79 Z776 79)⟩,⟨Z1033,Z2511,Z4029,Z1033⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1375 91),Z2903,(R u1 Z102 1)⟩,⟨(R u106 Z501 106),Z1724,Z3323,(R u106 Z501 106)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2047,(R Z3916 u126 126),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1080 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4083,(R u21 Z1080 21)⟩⟩,⟨⟨Z156,(R u91 Z1430 91),(R u121 Z2938 121),Z156⟩,⟨(R u91 Z548 91),Z1811,Z3521,(R u91 Z548 91)⟩,⟨Z923,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3981,Z923⟩,⟨(R u21 Z1144 21),Z2680,(R Z4100 u126 126),(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,Z3097,(R u79 Z331 79)⟩,⟨Z612,(R u37 Z1908 37),Z3663,Z612⟩,⟨(R u91 Z970 91),Z2382,Z4006,(R u91 Z970 91)⟩,⟨Z1218,(R u101 (R u85 Z2746 85) 101),Z4130,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1229 u96 96),Z2770,(R Z4136 u112 112)⟩,⟨Z400,(R Z1525 u14 14),(R Z3102 u122 122),Z400⟩,⟨Z617,(R u37 Z1961 37),Z3690,Z617⟩,⟨Z985,(R u63 Z2390 63),Z4012,Z985⟩⟩,⟨⟨(R u65 Z63 65),Z1325,(R Z2858 u127 127),(R u65 Z63 65)⟩,⟨(R u78 Z486 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u78 Z486 78)⟩,⟨(R u32 Z797 32),Z2017,Z3895,(R u32 Z797 32)⟩,⟨Z1041,Z2560,(R Z4038 u100 100),Z1041⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1388 91),Z2910,(R u65 Z118 65)⟩,⟨Z512,(R (R Z1761 u100 100) u102 102),Z3415,Z512⟩,⟨Z896,(R u57 Z2080 57),Z3926,Z896⟩,⟨(R u85 Z1106 85),Z2636,Z4088,(R u85 Z1106 85)⟩⟩,⟨⟨Z161,(R u21 Z1449 21),(R u121 Z3027 121),Z161⟩,⟨(R u79 Z556 79),Z1825,Z3546,(R u79 Z556 79)⟩,⟨Z929,Z2218,Z3991,Z929⟩,⟨(R u85 Z1167 85),Z2691,(R Z4108 u100 100),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),Z2792,Z4143⟩,⟨Z405,(R u63 (R u32 Z1557 32) 63),(R u57 Z3112 57),Z405⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1972 37),Z3756,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u79 Z2426 79),Z4020,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1337 u122 122),Z2875,(R u65 Z69 65)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3314 u96 96) u112 112) u126 126) u127 127),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u78 Z814 78),Z2026,Z3905,(R u78 Z814 78)⟩,⟨(R u85 Z1064 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4043,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1392 91),(R u57 Z2925 57),(R u65 Z129 65)⟩,⟨(R (R Z538 u15 15) u27 27),Z1773,Z3443,(R (R Z538 u15 15) u27 27)⟩,⟨Z901,(R u110 (R u106 Z2154 106) 110),(R Z3931 u112 112),Z901⟩,⟨(R u85 Z1111 85),Z2644,Z4093,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,(R u85 Z1488 85),(R u121 (R u91 Z3040 91) 121),Z178⟩,⟨Z566,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3632,Z566⟩,⟨Z936,Z2222,Z3997,Z936⟩,⟨(R u32 Z1187 32),(R u37 (R u21 Z2710 21) 37),(R (R Z4112 u100 100) u126 126),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),(R u63 Z2811 63),Z4149⟩,⟨(R u65 Z434 65),(R u32 Z1608 32),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u65 Z434 65)⟩,⟨(R u79 Z773 79),(R u101 Z1986 101),Z3817,(R u79 Z773 79)⟩,⟨Z1016,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4025 u112 112),Z1016⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1369 91),Z2887,(R u1 Z90 1)⟩,⟨(R u106 (R u78 Z498 78) 106),(R u101 (R u65 Z1703 65) 101),Z3320,(R u106 (R u78 Z498 78) 106)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2033,Z3910,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1076,(R Z2592 u122 122),(R Z4048 u126 126),Z1076⟩⟩,⟨⟨Z150,(R u91 Z1424 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z150⟩,⟨(R u91 (R u79 Z544 79) 91),Z1788,Z3501,(R u91 (R u79 Z544 79) 91)⟩,⟨Z920,Z2188,Z3935,Z920⟩,⟨(R u21 Z1133 21),Z2675,Z4097,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z189 u100 100),Z1500,Z3085,(R Z189 u100 100)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1896 101),Z3641,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z962 u27 27),(R (R Z2274 u100 100) u112 112),Z4002,(R Z962 u27 27)⟩,⟨(R u32 Z1200 32),(R u101 (R u85 Z2736 85) 101),Z4127,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2829,(R Z4159 u126 126)⟩,⟨Z462,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z462⟩,⟨Z777,(R u101 Z1998 101),Z3825,Z777⟩,⟨Z1037,(R u121 Z2516 121),Z4030,Z1037⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1377 91),Z2906,(R u1 Z103 1)⟩,⟨(R u78 Z502 78),Z1728,Z3325,(R u78 Z502 78)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2058 u100 100) u102 102) u112 112),Z3920,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1081 21),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4084,(R u21 Z1081 21)⟩⟩,⟨⟨Z157,Z1434,(R u121 Z2941 121),Z157⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1813 u100 100),Z3522,(R u91 (R u79 Z550 79) 91)⟩,⟨Z924,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3982,Z924⟩,⟨(R u85 Z1156 85),Z2682,(R Z4104 u100 100),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1511 32),Z3098,(R u79 Z334 79)⟩,⟨Z613,(R u37 Z1911 37),Z3665,Z613⟩,⟨(R u91 Z971 91),Z2383,Z4007,(R u91 Z971 91)⟩,⟨Z1220,Z2753,(R Z4131 u126 126),Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
