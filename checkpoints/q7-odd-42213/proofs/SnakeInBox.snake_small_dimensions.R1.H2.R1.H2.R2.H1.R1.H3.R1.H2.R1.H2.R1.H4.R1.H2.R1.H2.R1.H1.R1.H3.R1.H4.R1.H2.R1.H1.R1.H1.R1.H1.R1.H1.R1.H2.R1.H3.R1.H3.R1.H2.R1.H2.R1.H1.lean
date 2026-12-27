import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2696131 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 5839167571) (lf 1859763)) (node (node (lf 5167521805) (lf 138553498501216) (lf 5167521805) (lf 5167521805)) (lf 11363464594523139899412) (lf 53332555767885) (lf 3178765)) (node (lf 118208171532423) (lf 1153025970829394080) (lf 1859683) (lf 3473749)) (node (lf 99517413531813) (lf 6241787981) (lf 68726792429645) (lf 3408255))) (node (node (node (lf 4630814725) (lf 12080472116) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 1531270608053633044) (lf 16980598971)) (node (node (lf 1187857) (lf 16912449643) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 1008927827197329612) (lf 3522845)) (node (lf 120409073901723) (lf 5704818693) (lf 1044961022799544484) (lf 3473761)) (node (lf 10846892702916925472774) (lf 15906480269) (lf 9298226494919463764140) (lf 16644177936))) (node (node (node (lf 4764852231) (lf 1925187) (lf 4764852231) (lf 4764852231)) (lf 62125695672361) (lf 1540282755446358086) (lf 1139548160517701820)) (node (lf 14161207443) (lf 8389107765) (lf 6376087583) (lf 3326251)) (node (lf 10551960982613777399822) (lf 5839052807) (lf 1071984270166769830) (lf 3506535)) (node (lf 1333091880732508168) (lf 16040714439) (lf 1076488969238724782) (lf 16644292638))) (node (node (node (lf 2751537159) (lf 16644735060) (lf 2751537159) (lf 2751537159)) (lf 8855234388183685070992) (lf 123159866687700) (lf 17249018081)) (node (lf 117110136283283) (lf 1564847) (lf 1585320401457348688) (lf 3424585)) (node (lf 319523) (lf 876621) (lf 1117024664621449384) (lf 3359091)) (node (lf 1532079) (lf 7583965201) (lf 9445818464107210014928) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 5839151123) (lf 140754200363224)) (node (node (lf 112711552835717) (lf 131956697071716) (lf 112711552835717) (lf 112711552835717)) (lf 99517749035156) (lf 6510321741) (lf 3522833)) (node (lf 153933104447496) (lf 565315) (lf 8634112179769926238370) (lf 3408215)) (node (lf 125906229469349) (lf 7315497029) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 121510599237829) (lf 68727732019293)) (node (node (lf 7674566190327676371080) (lf 16913465468) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819341499) (lf 1826911) (lf 3227943)) (node (lf 119859250970779) (lf 125908377247941) (lf 1612349146651181126) (lf 3309923)) (node (lf 11342766215) (lf 6376005711) (lf 62129856897071) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 119311441748167) (lf 210014909087806)) (node (lf 172051) (lf 139100906021045) (lf 123710025195735) (lf 3424565)) (node (lf 122608365609119) (lf 127008023109831) (lf 128108608659625) (lf 3342701)) (node (lf 128104984289445) (lf 16040714383) (lf 1657386792662171728) (lf 12080021539))) (node (node (node (lf 73733) (lf 126458199326806) (lf 73733) (lf 73733)) (lf 1482931) (lf 6376104027) (lf 3252619)) (node (lf 116560313360530) (lf 12819226783) (lf 141302345490649) (lf 3162443)) (node (lf 1368227) (lf 1695949) (lf 876643) (lf 3449251)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 9445818463007429755056) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 14698602707) (lf 140754200363224)) (node (node (lf 9961593105864873598982) (lf 15772467302) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819259543) (lf 8389369933) (lf 3408153)) (node (lf 18790662152) (lf 1614019) (lf 1603336999258325028) (lf 3539287)) (node (lf 125906229436549) (lf 14832771277) (lf 139104396091597) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 990910679573217428) (lf 1711436586065559612)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 53332690001999) (lf 3424553)) (node (lf 1279055281267048460) (lf 1026937276964839618) (lf 13208364209366475784230) (lf 3424613)) (node (lf 15503515783) (lf 5302181903) (lf 7449927727) (lf 116558836432926))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 132503030833321) (lf 999917878962176150) (lf 141304224751857)) (node (lf 172037) (lf 139100905971885) (lf 123710025097375) (lf 3211583)) (node (lf 8191210140077751713934) (lf 1035945575395639430) (lf 136905372803301) (lf 3309935)) (node (lf 8560081976655523119240) (lf 7583965263) (lf 1657386792527724592) (lf 1597603))) (node (node (node (lf 2751602697) (lf 16644751446) (lf 2751602697) (lf 2751602697)) (lf 1466515) (lf 14967087323) (lf 3350935)) (node (lf 5838659603) (lf 12819243169) (lf 123709890961569) (lf 3342667)) (node (lf 29140078370853) (lf 1695939) (lf 1925347) (lf 3391869)) (node (lf 7315267629) (lf 132505178579089) (lf 811091) (lf 2031651)))) (node (node (node (node (lf 872488965) (lf 117659824472116) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 51132995625029) (lf 8389615675)) (node (node (lf 96217938927759) (lf 16107044971) (lf 96217938927759) (lf 96217938927759)) (lf 12752142486) (lf 123709890928845) (lf 3522841)) (node (lf 3959676955) (lf 1613893) (lf 128108474179749) (lf 3318163)) (node (lf 1368103) (lf 15906480325) (lf 130307497500845) (lf 125353990062096))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 1761367) (lf 139104127525053)) (node (lf 10134659219) (lf 68723570860085) (lf 53332689936415) (lf 3162411)) (node (lf 17044242358287) (lf 1630279) (lf 131407143297191) (lf 3359079)) (node (lf 22542605918217) (lf 14966989007) (lf 132507191861423) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 123709622509781) (lf 17249050865)) (node (lf 5704425477) (lf 4228243487) (lf 1843297) (lf 3178821)) (node (lf 15100813457) (lf 180325276237892) (lf 1117024664621465828) (lf 3457393)) (node (lf 10994736881380318609442) (lf 5436448785) (lf 141303419363505) (lf 14362632278))) (node (node (node (lf 79174032212100) (lf 15033262176) (lf 79174032212100) (lf 79174032212100)) (lf 11363464594523139899412) (lf 68725987057755) (lf 3482023)) (node (lf 10256777031044682629126) (lf 17248428193) (lf 9445746397716005191840) (lf 3293521)) (node (lf 29140078338053) (lf 1925339) (lf 62129722662989) (lf 3506557)) (node (lf 7315365933) (lf 1080978823360118928) (lf 2056419) (lf 98967321215016))))) (node (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 6107603027) (lf 1728691)) (node (node (lf 9887797121270329483268) (lf 126459138850916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1387141674136010772) (lf 68725987057749) (lf 3211535)) (node (lf 14429708439) (lf 140750240481440) (lf 6913040483) (lf 3490133)) (node (lf 95119098552453) (lf 7315529805) (lf 68726792429613) (lf 3441023))) (node (node (node (lf 78582687194285503361908741) (lf 15772057652) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 12544200348022960848916) (lf 16846119099)) (node (node (lf 44533509398541) (lf 16913358972) (lf 44533509398541) (lf 44533509398541)) (lf 4228358203) (lf 1135030266232520916) (lf 3522847)) (node (lf 120409073868947) (lf 6778560517) (lf 1062975421309026468) (lf 3490145)) (node (lf 10847144907794593103878) (lf 8707854109071898083468) (lf 1957999) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 1540282755446358038) (lf 1153060608667254972)) (node (lf 12013756563) (lf 8389107757) (lf 6376054863) (lf 3178801)) (node (lf 88521357615255) (lf 6912794631) (lf 1071983720075411622) (lf 3539303)) (node (lf 1333091880732491784) (lf 13893165199) (lf 1974385) (lf 138549069316126))) (node (node (node (lf 73735) (lf 138552693194836) (lf 73735) (lf 73735)) (lf 1466419) (lf 136354006221012) (lf 17248952545)) (node (lf 117110136283269) (lf 1564831) (lf 193520556818512) (lf 3457353)) (node (lf 417827) (lf 876623) (lf 1925227) (lf 3391859)) (node (lf 1925295) (lf 62128917192721) (lf 9445818464107210014896) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 14430150867) (lf 17181909224)) (node (node (lf 94567664820356) (lf 16644866148) (lf 94567664820356) (lf 94567664820356)) (lf 846776247694688404) (lf 8389402717) (lf 3358995)) (node (lf 153933104447496) (lf 581699) (lf 1876069) (lf 3424599)) (node (lf 125905424130181) (lf 7315628109) (lf 139104396091621) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 14227767363) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 121510599237781) (lf 68726792364093)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 53332690034775) (lf 3309863)) (node (lf 119859250946194) (lf 117111747289221) (lf 1612349146651181094) (lf 3342691)) (node (lf 15503532199) (lf 7449747535) (lf 7584211023) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 2031683) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 119311441748119) (lf 210014908956734)) (node (lf 3556941843) (lf 12685058221) (lf 123710025195679) (lf 3473717)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 136905372803303) (lf 3211631)) (node (lf 128104447385737) (lf 8781650092566125265038) (lf 1657386792662171696) (lf 12080930868))) (node (node (node (lf 2751537157) (lf 14362173526) (lf 2751537157) (lf 2751537157)) (lf 12550840499) (lf 8255152219) (lf 3260675)) (node (lf 116560313360516) (lf 12819341489) (lf 123710025179297) (lf 3195211)) (node (lf 1466531) (lf 1679555) (lf 1007723) (lf 3187075)) (node (lf 1417261) (lf 132505178595473) (lf 1007715) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14430134419) (lf 2056315)) (node (node (lf 87420906365063) (lf 131956831289446) (lf 87420906365063) (lf 87420906365063)) (lf 12013854871) (lf 123709890978005) (lf 3424537)) (node (lf 18790645768) (lf 1630403) (lf 1603340847750348836) (lf 3359067)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 139104396091565) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 972894631594852500) (lf 14020088513050138345532)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 6510338135) (lf 3457321)) (node (lf 1279072875734843412) (lf 954875284410613892) (lf 128108608643271) (lf 3457381)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 110620845065368920025317422) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 117661971955796) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 972895731106496662) (lf 141304224751841)) (node (lf 434197) (lf 1135011022429913260) (lf 122609976598687) (lf 3309887)) (node (lf 10805829777) (lf 5436399685) (lf 132506789388457) (lf 3375473)) (node (lf 1044928033423917192) (lf 62128917192783) (lf 132507192107241) (lf 14227767331))) (node (node (node (lf 335881) (lf 138552827412566) (lf 335881) (lf 335881)) (lf 1482805) (lf 9224371956933029675162) (lf 3416479)) (node (lf 2080563207) (lf 17248542897) (lf 141302345441441) (lf 3391821)) (node (lf 29139809902597) (lf 1794255) (lf 2056427) (lf 3416479)) (node (lf 4094009381) (lf 132506252353681) (lf 811059) (lf 2031779)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 46734814781461) (lf 1007707)) (node (node (lf 113810124972175) (lf 16108052592) (lf 113810124972175) (lf 113810124972175)) (lf 11946737814) (lf 139103322218709) (lf 3391773)) (node (lf 6107160603) (lf 5704884293) (lf 130307497435301) (lf 3375457)) (node (lf 25841275035655) (lf 13758931085) (lf 139104127393965) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 52232641470535) (lf 1153060609606910172)) (node (lf 10403094675) (lf 8389107771) (lf 6510338079) (lf 3195179)) (node (lf 34636696870935) (lf 5839118407) (lf 1071984270166999238) (lf 3408231)) (node (lf 1333091880732508196) (lf 16040730831) (lf 131407143362735) (lf 10604077086))) (node (node (node (lf 13356032135) (lf 14227955796) (lf 13356032135) (lf 13356032135)) (lf 16174686377) (lf 136903762043093) (lf 17249050849)) (node (lf 5704687637) (lf 1432179320012783646) (lf 1585320401457348688) (lf 3227973)) (node (lf 123156108132496) (lf 180324605132808) (lf 1080992019110461608) (lf 3482023)) (node (lf 1433773) (lf 62128917192781) (lf 132507057856721) (lf 15033172003))) (node (node (node (lf 92368171745412) (lf 15772418144) (lf 92368171745412) (lf 92368171745412)) (lf 1387141674136125476) (lf 6510321755) (lf 3514795)) (node (lf 10671546515) (lf 104466222547104) (lf 9445746397716005126304) (lf 3375445)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 62129722662957) (lf 3539325)) (node (lf 7315234829) (lf 1080987069898670224) (lf 2056403) (lf 11274838056))))) (node (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 5704933395) (lf 137454121795762)) (node (node (lf 112709673787525) (lf 15301697636) (lf 112709673787525) (lf 112709673787525)) (lf 103366241173668) (lf 6510321749) (lf 3244303)) (node (lf 14429642887) (lf 140750106263712) (lf 106993846205060452603936802) (lf 3539285)) (node (lf 125905692598437) (lf 5436448781) (lf 110016382146554406048989228) (lf 3473791))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 1531274456545656852) (lf 1135045110511911098)) (node (node (lf 10035389090457605750792) (lf 16644964464) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4228341787) (lf 1135030266232520908) (lf 3326245)) (node (lf 102265185853586) (lf 55531042021381) (lf 1062977070777794724) (lf 3514795)) (node (lf 11745435815) (lf 1695823) (lf 7584211047) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 1540278906820018198) (lf 8255299679)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 6376054815) (lf 3375413)) (node (lf 88521357582479) (lf 56630687948871) (lf 132506789404901) (lf 3178861)) (node (lf 128104447402149) (lf 16040845519) (lf 62129856946257) (lf 11274616867))) (node (node (node (lf 2751537159) (lf 123159664394326) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 136354476007638) (lf 3195139)) (node (lf 98966046916740) (lf 12819226783) (lf 193520556802128) (lf 3490121)) (node (lf 811043) (lf 876635) (lf 893035) (lf 3424627)) (node (lf 1532067) (lf 101553901350691461298487312) (lf 9445818464107209818288) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 14698586323) (lf 17181909208)) (node (node (lf 17043571204103) (lf 138553766936676) (lf 17043571204103) (lf 17043571204103)) (lf 103366241058964) (lf 68725718556749) (lf 3277079)) (node (lf 18790662164) (lf 680003) (lf 1603340847750594628) (lf 3473751)) (node (lf 125906229502117) (lf 100344827939109294114897932) (lf 132507057823949) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 14228676692) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 121510330671253) (lf 1711436586065690716)) (node (lf 7674638256168252850316) (lf 16845873339) (lf 6510338139) (lf 3375401)) (node (lf 6241624091) (lf 125907840311429) (lf 1612345298024710182) (lf 3375461)) (node (lf 11745419399) (lf 6375989319) (lf 7584210991) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 2031811) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 119311441649815) (lf 210014103650366)) (node (lf 5704425491) (lf 16980091061) (lf 123710025162959) (lf 3506485)) (node (lf 8191210140627843104918) (lf 963883583311200390) (lf 132506789404841) (lf 3244399)) (node (lf 792726454291169416) (lf 1712209) (lf 13577312605488510795824) (lf 1597475))) (node (node (node (lf 2751602697) (lf 15772336214) (lf 2751602697) (lf 2751602697)) (lf 12148170899) (lf 6376087635) (lf 3293443)) (node (lf 1237015) (lf 12819341473) (lf 123710025113761) (lf 3244363)) (node (lf 1859747) (lf 1794253) (lf 1941739) (lf 3219847)) (node (lf 3288703013) (lf 132506252353741) (lf 1007699) (lf 16107044899)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 8043744303020015894674) (lf 1024123)) (node (node (lf 96216999387271) (lf 16644882534) (lf 96216999387271) (lf 96216999387271)) (lf 12819161239) (lf 139103322218715) (lf 3473689)) (node (lf 1269787) (lf 1728707) (lf 130307766132933) (lf 3391835)) (node (lf 8412490009117514285188) (lf 14027432077) (lf 139104127590605) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 139105067180253)) (node (lf 1812127763) (lf 1548349) (lf 53332690001951) (lf 3506473)) (node (lf 1279072875734794252) (lf 1026932878448541828) (lf 128108608413863) (lf 3506533)) (node (lf 1384489) (lf 100949364644900102929432590) (lf 132507192058063) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 16174686381) (lf 999917878962077846) (lf 17249050873)) (node (lf 696341) (lf 1564735) (lf 1008928926708908190) (lf 3350935)) (node (lf 123705863954577) (lf 4765294601) (lf 136904835899561) (lf 3408241)) (node (lf 1044931881915957384) (lf 6510223437) (lf 141303419363565) (lf 14228414548))) (node (node (node (lf 92918464454791) (lf 125359358771296) (lf 92918464454791) (lf 92918464454791)) (lf 33538661834789) (lf 1810525) (lf 3449251)) (node (lf 5838725143) (lf 17248542881) (lf 9445746397716005191888) (lf 3359055)) (node (lf 55528894308389) (lf 1925327) (lf 1941613) (lf 3441021)) (node (lf 3020201997) (lf 1080987069898670284) (lf 679987) (lf 16912449571)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 1531274456545771588) (lf 1007675)) (node (node (lf 927837190414786694) (lf 2031723) (lf 927837190414786694) (lf 927837190414786694)) (lf 12752044182) (lf 139103322218701) (lf 3440925)) (node (lf 6107389979) (lf 6778626117) (lf 1062977070778040516) (lf 3408225)) (node (lf 56628003282983) (lf 15906611405) (lf 8855504637150434525356) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 62125695688721) (lf 52232641470487) (lf 1153060609606910140)) (node (lf 14161191059) (lf 4094074925) (lf 6376087639) (lf 3244331)) (node (lf 52228882915351) (lf 6912860231) (lf 1071984270166999206) (lf 3424615)) (node (lf 10920688686960707141640) (lf 14027448463) (lf 1080995317913796814) (lf 15771877406))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030800529) (lf 136904298930391) (lf 141303956250849)) (node (lf 3556941829) (lf 1564859) (lf 1585320401457348688) (lf 3375433)) (node (lf 1335331) (lf 180325276237832) (lf 1117020816129425576) (lf 3506545)) (node (lf 1532077) (lf 7584096337) (lf 141303419347121) (lf 15033720928))) (node (node (node (lf 1140957189) (lf 131956428636256) (lf 1140957189) (lf 1140957189)) (lf 1387141674136125460) (lf 6241869909) (lf 3547567)) (node (lf 14429642899) (lf 140750240579760) (lf 9445746397715736690848) (lf 3391829)) (node (lf 55528894275589) (lf 1679437) (lf 68727060930637) (lf 3359103)) (node (lf 11879686309) (lf 1080987069898653840) (lf 2056371) (lf 13087604776))))) (node (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 6107619411) (lf 141303956185305)) (node (node (lf 112711552868493) (lf 15772450916) (lf 112711552868493) (lf 112711552868493)) (lf 103366241173652) (lf 68725987057741) (lf 3457297)) (node (lf 963857191810515078) (lf 1597507) (lf 15504023779) (lf 3359063)) (node (lf 99517145063557) (lf 6241755205) (lf 110016824881924623630434348) (lf 3506559))) (node (node (node (lf 10000343173) (lf 16644472884) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 121510599237843) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959840795) (lf 1135030266232471756) (lf 3211559)) (node (lf 119857371898002) (lf 97926681115943859833552900) (lf 1892455) (lf 3539297)) (node (lf 127005338443943) (lf 5436465223) (lf 62129856897103) (lf 10940039198))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 1540282755446259734) (lf 210014909087838)) (node (lf 1220629) (lf 16980091067) (lf 6375989279) (lf 3391797)) (node (lf 122606352326807) (lf 56630687883271) (lf 136904835916005) (lf 3309933)) (node (lf 128104984289447) (lf 14966972559) (lf 62129856946225) (lf 11275624488))) (node (node (node (lf 2751537157) (lf 125358687682646) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 136354476007636) (lf 3227907)) (node (lf 116558232961156) (lf 12819325087) (lf 123710025212065) (lf 3539273)) (node (lf 1351843) (lf 12175328519692063703106) (lf 909419) (lf 3252619)) (node (lf 1925307) (lf 132506252353743) (lf 9445818464106941382832) (lf 1925155)))) (node (node (node (node (lf 1597575) (lf 16644374568) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 14295916691) (lf 16712007896)) (node (node (lf 9961593105863934074886) (lf 15435915366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819259559) (lf 8389369941) (lf 3375385)) (node (lf 153933104447496) (lf 811075) (lf 1603340847750594596) (lf 3490135)) (node (lf 125905692565637) (lf 14027432133) (lf 132507057823917) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 990910679573217476) (lf 1711436586065690684)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 53332690034719) (lf 3408169)) (node (lf 6241624085) (lf 125908377182341) (lf 1612349146650951718) (lf 3391845)) (node (lf 15503581351) (lf 7449731143) (lf 7449927759) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 999917878962176198) (lf 1720442135247568958)) (node (lf 3556941843) (lf 16980091053) (lf 123710025162911) (lf 3522869)) (node (lf 8191210140627843072142) (lf 1035941177349128326) (lf 136904835915945) (lf 3285391)) (node (lf 1044931881915957412) (lf 6510223439) (lf 1657386792661942320) (lf 1335363))) (node (node (node (lf 139273) (lf 131955757547606) (lf 139273) (lf 139273)) (lf 1532083) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 2080563219) (lf 17248542909) (lf 141302345490593) (lf 3293515)) (node (lf 1351717) (lf 1925325) (lf 1958123) (lf 3375485)) (node (lf 4094042157) (lf 123709085556881) (lf 1007667) (lf 16107462768)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1744981) (lf 8389615707)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 12752142502) (lf 139103053766869) (lf 3490073)) (node (lf 2080595987) (lf 1859779) (lf 130307766132901) (lf 3440987)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 990910679573102740) (lf 139105067180221)) (node (lf 82814444134824463330082835) (lf 4094124085) (lf 6510338127) (lf 3522857)) (node (lf 1302559) (lf 1026937276495052932) (lf 127008828350631) (lf 3539301)) (node (lf 26940786663461) (lf 14027448519) (lf 132507192058031) (lf 125354929586206))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 132503030833297) (lf 999917328870719638) (lf 141304224686305)) (node (lf 3556941829) (lf 4228341791) (lf 1004422578034032798) (lf 3547567)) (node (lf 15100813471) (lf 5436399625) (lf 136905372803241) (lf 3441009)) (node (lf 1044931881915941000) (lf 7583965261) (lf 132507192107217) (lf 14362001443))) (node (node (node (lf 92918464454789) (lf 126458870415456) (lf 92918464454789) (lf 92918464454789)) (lf 29140480991253) (lf 53332555817045) (lf 3457285)) (node (lf 5838659591) (lf 12685025441) (lf 8302034753247350751392) (lf 3244369)) (node (lf 55528088969221) (lf 1794243) (lf 68727060930661) (lf 3473789)) (node (lf 7315234853) (lf 1008921229322190992) (lf 1666398938913718322) (lf 16912769148)))) (node (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 1531274456545771540) (lf 16980599003)) (node (node (lf 927837191354310790) (lf 2031851) (lf 927837191354310790) (lf 927837191354310790)) (lf 104465551376534) (lf 139103053717709) (lf 3490077)) (node (lf 120407194820755) (lf 6778691653) (lf 1062977070778040484) (lf 3440993)) (node (lf 56627600613383) (lf 14832738445) (lf 9298240007368015970476) (lf 131951059927056))) (node (node (node (lf 1543626759) (lf 876611) (lf 1543626759) (lf 1543626759)) (lf 26941055115281) (lf 52232641372183) (lf 1153060609606779068)) (node (lf 10403111059) (lf 68723570810925) (lf 52232909938719) (lf 3309867)) (node (lf 10551960982613777399830) (lf 6912925767) (lf 1044962122311188646) (lf 3457383)) (node (lf 1333088032240467976) (lf 14966972615) (lf 1080995317913600174) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 136904298930389) (lf 17249018097)) (node (lf 5704687637) (lf 12819325087) (lf 193520556818524) (lf 3408201)) (node (lf 303139) (lf 180325276221448) (lf 1117024664621465768) (lf 3539313)) (node (lf 1925293) (lf 6510223377) (lf 132507057660081) (lf 15301640227))) (node (node (node (lf 3020038157) (lf 16644833376) (lf 3020038157) (lf 3020038157)) (lf 1387137825643986964) (lf 8389369947) (lf 3383707)) (node (lf 10671546503) (lf 140750240579744) (lf 9445746396616225063072) (lf 3424597)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 68727060930605) (lf 3383707)) (node (lf 12685025453) (lf 1728595) (lf 1859795) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7a455c33f0881 0x22be34988ad8ed2 0x9a414c48b189be 0x22d630a864a9167) (w 0x107245bc4010885 0x1c0445cc62d0bda 0x1ccc33a86790eea 0x15dc18f85130e62)) (q (w 0x22f62f6864a9177 0x1d5445fc7730e5d 0x19fc38384469183 0x231608888c38d1e) (w 0x1dfc38348c7896a 0x1dc2465c6dd1193 0x233e38e88cd8ee6 0x234e26f88d18c5a))) (q (q (w 0x27246ac581090e 0x180429e48d78466 0x236e2d2864891b3 0x10c42c580350669) (w 0x103430f863b085e 0x237e05d812491bb 0x110c470c8c90d1d 0x23962fa844291c7)) (q (w 0x239e31d85fb0861 0x1df2474c401083d 0x23b63b788eb8efe 0x1d52477c0d50211) (w 0x172431688f1919a 0x23d6069827c91e7 0x4ae138826f0255 0x2202327c5eb0c9d)))) (q (q (q (w 0x7a247bc6550cc2 0x14a216fc2df05ca 0x1dcc34d42e58a06 0x1c1c3bf86fa8d37) (w 0x21fc0ab87c091f3 0x193e327852891f7 0x4d436487690d39 0x1db4375427984f2)) (q (w 0x23fe3bf871a91fb 0x240e27189018efa 0x17da482c8f90841 0x192a3b0c67f0ec2) (w 0x1b22483c67f0efa 0x1c7427049098ed2 0x1d6c386490b8ce6 0x17c4288490d8e7e))) (q (q (w 0x24463b986fc921f 0x162c28e49138e3a 0x23fe47f8706922b 0x1384391c7250e45) (w 0x1bf248cc787122f 0x1854323490b9216 0x24763b486fe9237 0x247e09a84230d3a)) (q (w 0x1c0c33d86cd04fd 0x248e2f686469243 0x1c7427249258882 0x1dba493c6fd0ce6) (w 0x12cc27049298efe 0x24b612781e89257 0x24be23a85750c81 0x190a498c77f0ea5))))) (q (q (q (q (w 0x17f431e49338b16 0x1a7e33d869e926b 0xd9c35f87190ddd 0x9b4143493783b2) (w 0x38400a493981c2 0xec41d989249277 0xece166863e8763 0x1b060ec86710d81)) (q (w 0x249617181a90539 0x144249ec2710531 0x18840f4493f8be6 0x250e25984e29283) (w 0x7a24a2c5a50c99 0x1dcc363494783fa 0x1fcc42680149293 0x252e39286cc909b))) (q (q (w 0x2484210494d8e06 0x1ccc3ad87009243 0x25462888421129f 0xa724a9c1ab0a81) (w 0x249c2124955834a 0x2566392870292af 0x74a277c4ef0c7d 0x190a4adc16702d2)) (q (w 0x1dfc39c495d8aea 0x192a4b0c72d12bf 0x180c14d49638c36 0x259e2f7864a92cb) (w 0x10824b4c61f08e5 0x1afc0ec496b8bea 0x1df6498877c8d7f 0x1df432449318b9e)))) (q (q (q (w 0x1e9c3d7801492db 0x5a40b5829a8f4f 0x25be48487748f5f 0x122c160863104fa) (w 0x1da43ba497181a6 0xa0c4b7863092e7 0x24ee071893a92df 0x18c24bac48b0c61)) (q (w 0x15dc42f49778eea 0x18bc24188570cbe 0x1dcc35749798c62 0x167a4bec6c712f7) (w 0x188c302497f8732 0x260625984408c47 0x9f24c1c67f0e0e 0x1b1c14149858bea))) (q (q (w 0x1d2a4c3c67302de 0x1d2e2d9836711fa 0x1e0c385c7690e15 0x1b824c4c44111fb) (w 0x263638f898b8ed2 0x199a4c7c4e306ba 0x435e89918ece 0x1484103859e9327)) (q (w 0xb440f449958a3a 0x1d5c3b486b0932f 0x265e16489969333 0xd9c00089910dd9) (w 0x266e09581509323 0x181414c82af0c49 0x234426d499d84e2 0x267e467863091a3)))))) (q (q (q (q (q (w 0xcbc4ca49a189ca 0x26962f5850e9347 0x1bea4d3c2690511 0x1dcc36f49839306) (w 0x121427249a98dfa 0x26b60ba85109357 0x19ba4d7c9010c95 0x17744bf466f8ce2)) (q (w 0x147c0eb85210402 0x17c428645dd8312 0x1bf4397841d0ce3 0x80c0f4472f8ce6) (w 0x22cc144828705ce 0x1c94387497f84d2 0x26c625984de8e1f 0x7a24d9c1750375))) (q (q (w 0x1c6c26f49b584de 0x110433fc7070cfe 0x26e630a862c936f 0x26ee24280df083d) (w 0x138a4dec1750a25 0x233c27249bf87ba 0x244c26f49c18c5a 0x27161ee84e49387)) (q (w 0x271e3b886730e3a 0x18224cfc99f09bd 0x1c7c27149c988b6 0x263a4e5c6e10cea) (w 0x231a4e6c3dd00e6 0x122c26f48c781ea 0x274639286e4939f 0x44c34cc67d0d31)))) (q (q (q (w 0x2756039835c93a7 0x18ba4ebc3e309c5 0xb4c17e49d98582 0x277629a860a93b7) (w 0x10724efc31f0849 0x3544ef49e1863e 0x279648e877493c7 0x15d418c862d084a)) (q (w 0x107a4f3c51f0a42 0x1c0c4f4c6310bda 0x1b3433a867b0eea 0x199c00046c98d92) (w 0xb0431846678cd2 0x19d437f841e8cd3 0x18c413e87750bea 0x1a4408947038d92))) (q (q (w 0x10044c1841e93d7 0x25ee4bd86fc9307 0x27b6114822105f9 0x107a4f7c3f70bc1) (w 0x6fa4f8c27f0bea 0x88418049f38332 0x22c408949f58452 0x27de03989ea9163)) (q (w 0x26da4fcc3cd0bcd 0x1b408849fb8966 0x12cc25d87b293fb 0x188e208862293ff) (w 0x163c2c681e906f6 0x1cc1ad4a018ada 0x2072502c7f91407 0x26d414c4a07863e))))) (q (q (q (q (w 0x2012504c169035e 0x28360d58a0b863e 0x6bc504828f1401 0xa3e2b6858f02d2) (w 0xccc1b6836f1339 0x147428f8037002a 0xd62147c28f133b 0x280638f86750dc2)) (q (w 0x9a41424a0f89ca 0x1ac645686b09423 0x282413782af0c09 0x22b60d7816903d2) (w 0x207235bc67d0d6d 0x1cc421280db0a1a 0x18b43ba86750dfe 0x15dc32f88249427))) (q (q (w 0x26b44064a15903a 0x201250bc5770cbe 0x1b7c3998a171406 0x1bf438086730cf2) (w 0x284c50a80db084a 0x36c36f8a049427 0x81c3b889e70ce6 0x15b42ba88ad0c5a)) (q (w 0x284c307844d133a 0xce418983ff0be2 0x14dc29a805b02d2 0x6ac20b86150c4e) (w 0x1134224899c93cf 0x20324cec3130c1e 0x2816402865f0aee 0x18b42ba899d1406)))) (q (q (q (w 0x19cc33a86df0eea 0x279c20e86fd0dfe 0x14d402d81690672 0x105c30a86270a6e) (w 0xb5432449e78356 0x171e11b85c705f6 0x1b8433a871f09c9 0x1cc1ee8a1386ba)) (q (w 0xc7c4444a158906 0xd7250aca15142f 0x286e0398a1987ba 0x2836506865f1429) (w 0x81c22684491159 0x1474290860f0ada 0xce44f38319141a 0x279e24185370a6a))) (q (q (w 0x76233ec67d0d9d 0x279c4ee46cf9326 0x279e06a81129327 0xbbc506c18d1421) (w 0xcca50ec8b3115a 0x147c290802b0732 0x26722eec1890bba 0x22b250fc05b02d2)) (q (w 0x64400a841301fa 0x28860b48521031a 0x146c21280c7134d 0x19d437f8a210632) (w 0x15b42ba862d0eea 0x14dc29a805b0626 0x287c4c986150906 0x189c20b85370a6a))))))) (q (q (q (q (q (q (w 0x264e364827c8a37 0x1af40ec4a1f8bde 0x18b44f2841e8d7b 0x107c2f6862c9443) (w 0x1432511c6fb0ede 0x286450b4a258bd6 0x18b450280731406 0x19cc33a86df0eea)) (q (w 0x19d624186fd0dfe 0x1092376c6ed06cd 0x120c30a8675142a 0x120c33a84251416) (w 0xb140f446758c2a 0x197c0d586748dff 0x35428d89dd0672 0x19d62f686308a37))) (q (q (w 0x19cc37e8771083a 0x1d663ad8758940b 0xc7c5074a0b8e42 0xc7c1ac4a0f87ba) (w 0x1b1c3b98690942b 0x289e45f86de942f 0x1b1c37e896b04fd 0x22fc3574a298ce6)) (q (w 0x28b632a89dc9457 0x1b7a517c033050d 0x80c1434a299452 0x28ce06d827e9463) (w 0x1a5451ac75b0dc5 0x108251cc113146f 0x1bc3c64a3b9352 0x19543054a3d80e6)))) (q (q (q (w 0x44c45784e4947f 0x290e2cb851e9483 0x1a42522c48509bd 0x12142124a479222) (w 0xa3e0b4828e9493 0x36c0b789a71051 0x1ad408981bf018e 0x1b9433c867b0d2a)) (q (w 0x223418f8a030dc6 0x183c2268449051e 0xc4c0d5881100e6 0x14d402d81990672) (w 0x229c1a484170a6e 0x292e17182fa851f 0x293603980db0225 0x293441482cb1421))) (q (q (w 0x183c2268449115a 0x1a5435a81bf02de 0x1b8c37286790cf6 0x6ac40880731432) (w 0x146c51688a3051e 0x14dc29a81990672 0x19cc37e841e851f 0x12144c1451b8d22)) (q (w 0x1ace3ad86b28cf3 0x238422246e38d2a 0x29360768446915b 0x432527c67d1465) (w 0x28ca528c41f148e 0x183a529c15f02c6 0x14d452ac4d908c2 0x1a4a147c28f082e))))) (q (q (q (q (w 0xc4c1a64a578ed2 0x296e069811294b3 0x9fa52ec71b137d 0x44a52fc113142e) (w 0x274c3884a6180d2 0xf7450084e294c7 0x299619785209403 0x1bfa533c0730221)) (q (w 0x80c22d834d06ea 0x9a44d3860f050e 0x5a4189893b035e 0x270249dc53500b6) (w 0x215c2bb89c18916 0xf74431885d0bba 0x19cc3b8862c8bbb 0x215c36f848b0aee))) (q (q (w 0x1ffc0398a1d1432 0x214c22684490bba 0x217429b83390626 0x217c29a860f0c2a) (w 0x28b443189dd0cbe 0x1182224c28f1276 0x24ec30784490872 0x2952224c53509b2)) (q (w 0x18b22eec5350872 0x197c42f493b8916 0x26742ba89d8943b 0x1ad40df817510ae) (w 0x1854339867b0ee2 0xce450c86df0dca 0x6fa33dc07310c6 0x19ec50e46e582ea)))) (q (q (q (w 0x14d402d819902d2 0x277422488170a6e 0xa3c2ee8853145a 0x14dc0d587fe8a6f) (w 0x17bc318428f851e 0x19cc363877104fa 0x1a5c4a5827c8a6f 0x12cc03988c48bbb)) (q (w 0x138a339c86f101a 0x1a4233dc44711fe 0x4423b8c1330d36 0x1cc50d88ff946e) (w 0x200425a867a9297 0xce41ee894b0f52 0x286c25989ca933b 0x27661ee80f50f52))) (q (q (w 0x1ecc50d84bb1395 0x26741ee89d91002 0x3d4339499d8672 0xce44ce886f0f7e) (w 0x25c42fa89fa8ce7 0x21bc4cec6150916 0x3b413182989397 0x2674400894b12e2)) (q (w 0x19cc17189cb0c2a 0xce432f860f08b6 0x19ce0d5828f0a6a 0x21cc4a5c4b31399) (w 0x197c453860f08b6 0x14d419c86731022 0x19ce0d5828f145a 0x53a4cec0730225)))))) (q (q (q (q (q (w 0x1cc37249cb81da 0x27662598800939b 0x277620782710c09 0x11e44fdc40713f5) (w 0x197c4a588249433 0xce433988190ff2 0x182c0d583490892 0x274c39344498a6a)) (q (w 0x137c50ec0c70ce7 0x295622d860e945b 0xa3c2248313069a 0x26c2147c05b0a6a) (w 0x19e21a6c48b0e36 0x1abc372444981be 0x1ab233cc6c70ee6 0x37c4c946c78efe))) (q (q (w 0xb044cf49938582 0x29a630a89b18916 0x15dc3164a6b8976 0x15fc15f862e94db) (w 0x29c6115809c94df 0x1bfa539c77914d9 0x30420a46ff8596 0x29de24588d094eb)) (q (w 0x29ee2bb8a798c2a 0x217c2598a7d87ba 0x172a53fc85310ae 0x147a540c6470efa) (w 0x10da541c5210732 0x26640e04a858632 0x2a262058432950f 0x1cb24c9c48f1325)))) (q (q (q (w 0x123c3814a8b8efe 0x17cc2874a8d8582 0x18c2548c27f151f 0x123c4748a9393ca) (w 0x178a54ac2c101be 0x44a2f3c5e70726 0x2a5e03981c10dc6 0x172a54cc0730381)) (q (w 0x29d4302496d92da 0x15cc1bc8571108a 0x440068106908b 0xcfc262844694eb) (w 0x2a762f885289537 0x92c37f4a9f888a 0x23a2550c30305fe 0x39a551c0d5091e))) (q (q (w 0x11743064aa58172 0x17f40fe8284954f 0x42a554c2010c7a 0xf841ae4aab91c2) (w 0x1a3c063810a955b 0x25de3b48976955f 0x123c549ca93083d 0x16943234ab18c2a)) (q (w 0x2ad6247841e9567 0x2ade08c811b126d 0x42a498c9310c8d 0x1da43c14ab9948e) (w 0x2af622f860c9577 0x2afe2a5865d0c15 0x2b062a385070a7d 0x2b0e0028003020d))))) (q (q (q (q (w 0x2b1618181ff05fd 0x1082563c9a906bd 0x2a9a55cc0d51572 0x25cc3984ac98cc2) (w 0x28bc50849738c5e 0x2a22565c269145f 0x104c2294a8988b2 0x243c2104acd81fa)) (q (w 0x2b3e07e884c921f 0x114a568c0ed0215 0x18b2275c45709d6 0x131447d4ad38bd6) (w 0x2b5e06a8ab095ab 0x2b6645b88f9083d 0x2b6e16688a30dfd 0x1ce228dc51b0215))) (q (q (w 0x15dc295862f1252 0x65414249298a06 0x42a56ec1dd04d6 0x1cea56fc35d146e) (w 0x16c14d4ae18ee6 0x5bc1464ae380b2 0x2e4019884c95cb 0x2b9e13482871422)) (q (w 0xd6a574c3c10b7d 0x16c449b4aeb944e 0x17c429645b18b5e 0x232e465835a95db) (w 0x1d5a577c5070a79 0x1cf42e58af18ed2 0x24a2579c5770a56 0x1112494c6150b4a)))) (q (q (q (w 0x100419f88e911f2 0x140c2d28af295eb 0x2bde2d2852895e7 0x18ca57cc5eb0a51) (w 0x1cc257dc42313ca 0x1c9439a47318ed2 0x2bfe4a7850c95fb 0x24c255dcabb0e79)) (q (w 0x95416f49318c2a 0x1cfa580c2ff060a 0x2b8437e473f8eb6 0x2b8626784fc8dfb) (w 0x2c0e1f384cd09f9 0x18ba363c6c70e71 0xce42a147398aee 0x114c29a829a960b))) (q (q (w 0x664076829a960f 0x1cce3ad87329613 0x1b82585c5470c1d 0xd7c2e886e195e2) (w 0xc0a578c07107c2 0x1bfc16f8b0d8442 0x94c16f4b0f8596 0x8d2588c2ff060a)) (q (w 0x2c3c16f824b0132 0x2c3e58882cb0dfe 0x31c31f85fd050d 0x2c4e20e842108ea) (w 0xb74170825503d1 0xa5a58ac2ff060a 0xb740f44b17835e 0x2c6e27884509633)))))))) (q (q (q (q (q (q (q (w 0x2c7601380290519 0x18f2572c0c715c9 0x169442c4b1f8b16 0x10044344b2190be) (w 0xcfc4374b2390b2 0x2c9e2d2852a964b 0x11142888a8b0e0d 0x1c1e281833f063e)) (q (w 0x251a545c9350509 0xa3413589478446 0x1482594c305050e 0x18041424b2b8056) (w 0x2cbe1f0835e965b 0x13fa598c6010511 0x19bc0004b338726 0x4d403f8ab68cdf))) (q (q (w 0x1c41af407f8266 0x2cde12686fe966b 0x2c361708b0d052d 0x1bfa59cc1b10535) (w 0x2cee182830305c2 0x29259ec4c50f61 0x123c318408d811a 0x2d060c88288967f)) (q (w 0xa6a5a1c22d052d 0x2d1613488b30452 0x2d263108b4783d2 0x16942e786e106b9) (w 0x140c2954b4b87c2 0x28c65188288969b 0xa725a7ca3b06b5 0x18125a8c19905aa)))) (q (q (q (w 0xb5414b4b53855a 0xa74115814e96ab 0x88414e422b85d2 0xcfc281852c96af) (w 0x2d6e103864296b3 0x1a4a5aec6610c19 0x90c3cd469392ee 0x90c42f49779126)) (q (w 0x2bf434b4b5f8f26 0x2d8605e860495fb 0x2ac606a84011561 0x2d8e44482430f31) (w 0x2d960ab82df0605 0x2d9e005800301cd 0x19325b4c057052d 0x1da439e4b6b9576))) (q (q (w 0x2db624d84308e7b 0x2dbe16782c703d1 0xb4a5b8c0df1569 0x14ea5b9c1db03c2) (w 0x2d5c1814b758a0e 0x100456c4b5785c2 0x2dde171829c95b3 0x1a8a5bcc6151529)) (q (w 0x2cdc58a46a38dae 0x9541824b379676 0x17e42914b3b8596 0x15b431e4b7b8c76) (w 0xbfc1438b290bfa 0xc7c4464b29859a 0x2dfe26288b496fb 0x2e0601782050329))))) (q (q (q (q (w 0x29c246bc3c911ad 0x59c5c0405380a6 0x18962b9862494e3 0x16f22e0c56f0b81) (w 0xc4c1a745bd8ade 0x142618b8508869f 0x1052198c3110661 0xc441994415862a)) (q (w 0xcd618883348667 0x6ca19bc311066d 0xc4c1a841b382d2 0x16fe2b785be86a3) (w 0x167a2cec56d0b39 0x15b42d0459f8ada 0x6560b381948b43 0x65a0c9c1670325))) (q (q (w 0x59c4a3419782ce 0x2ba62b78ae8928f 0x161a2c4c5650b11 0x15942c245878aca) (w 0x6860b081a08b0b 0xc9a0d1c1610345 0x159c2d943278612 0x14162b485048b67)) (q (w 0x24920bfc15f02fd 0x3d454d492581fe 0x2aa61688aa89537 0x2b72546c0df1519) (w 0x54c5884add83ca 0x23761bb88dc9623 0x2bc21d8c4c30761 0x159c2d84af18486)))) (q (q (q (w 0x2c3e0a98b0e8b63 0x24bfcb4512fd 0x1994000466d8cda 0x633580008ccb) (w 0x2da011c6770045 0x1ae40ec40b78d16 0x76635d81d88cd7 0xd9a33bc6e906cd)) (q (w 0x1bbc1b3468b8dd6 0xd9e37883668d73 0xed21c6c6f30719 0x1c4c23743b58dea) (w 0x1ba638a846e8d77 0x1412237c71708dd 0x1ca428246eb8e56 0x1bbe3b185f68a0b))) (q (q (w 0x2da2fbc7650bed 0x1dfc1da40b78efe 0x1aee3bf86ba876b 0x1ba21c6c7730719) (w 0x1dcc37746e98ee6 0x1a1e3ad86868ddf 0x17da011c75b0045 0x1c9434b45f78ed2)) (q (w 0x1a8636b86a08d2f 0x19aa344c6d70d11 0x1dac33b466b8ed6 0x19963b686648cef) (w 0x1a2a0ecc76d03b1 0x1d9c354468b8eda 0x1b5e3b386da8d53 0x1be2000c74f0001)))))) (q (q (q (q (q (w 0x1c6433646db8e32 0x1ae638c86b88cdb 0x52352c6d50d49 0xc5400a437186e2) (w 0xc461888014862b 0x5236ac7cd0029 0xc1c00a46f19086 0xc4e1898014860f)) (q (w 0x5218bc3170029 0xddc00a436b86d6 0x1bce3fe801486ef 0x5237ac8390029) (w 0x214400a46f9905a 0x1c5642480148e27 0x5238bc8310029 0x20d400a4719907a))) (q (q (w 0x1ca640a80148e4b 0xdea00ac7910029 0x1f441bd40138026 0x26004837a8e57) (w 0x1caa007c00f06f5 0x5b4284437b8fd6 0x1b560ae86d48a13 0xc1a378c7e90de1)) (q (w 0x5b418b43078f9e 0x1bae0b286ea862f 0x1bca282c1650a09 0x1f8437a46f38f8e) (w 0x1be63ea86f88deb 0x1c52389c7f70e25 0x1f6438b47158fde 0x1c663f287188e2f)))) (q (q (q (w 0x1ca2392c7dd0e49 0x1e2c00a47298f96 0x1cae504829c802b 0x2a423a7c36d11b9) (w 0x15d4291475b82ea 0x5d449f827a8ec7 0x99c13286ce8ecb 0x1d9e141827d02e6)) (q (w 0x1d964a488bf0ec9 0x2400780131099 0x2a3c13d4769913e 0x1dec3ba867d0e62) (w 0x1dae0ba85770c5e 0x18fa3b6c1ab0a7d 0x17ec3b9c59d0416 0x239c21884370732))) (q (q (w 0xe2449b477f8936 0x143c288856503e2 0x1e4619f881e8f17 0x111c20483410ccd) (w 0xf641c647cd8886 0x1604248831d0102 0x20942d2881e871b 0x1f460c3828887b3)) (q (w 0x1fae4b281a90629 0x13d23b9c7730c75 0x45c05b47fd87ce 0x26642e840b784ce) (w 0x1ccc28748158386 0x1dac13d85eb0d96 0x2c62416c57702ea 0xc1417f824b04a6))))) (q (q (q (q (w 0x20d617083029063 0x20e64188b6f0496 0x20b241ec3190869 0x114a3b5c76b0bde) (w 0xcc142482d81da 0x7a4421cadd04d6 0xc1417f8aa90446 0x2b4c28748499652)) (q (w 0x2642428c8bf119a 0xd7a46ec4050806 0x3544ab499187ba 0x28e41af4999890a) (w 0x28e652384249413 0x2a3e06a8a478226 0x5bc2884a91890a 0x107406385f1051a))) (q (q (w 0x81c2ce4ad3884a 0x244445f8ad295bb 0x2ca61ce8adc95a7 0x2524488896b04f9) (w 0x18fc100894092d7 0x287c38149418c86 0x287e22d860c8e07 0x1b3e0ce819f0d9d)) (q (w 0x652424c2cd1091 0xa141438033040e 0x2e06321863f0bfa 0x210e1358843050d) (w 0x94e129824b03d1 0x258a5c1c269050d 0xf6c1b34963895a 0x24bc2e843d387a6)))) (q (q (q (w 0x12bc26f43db89ca 0x24be34c875e895f 0x1fcc44f82530f41 0x1edc0a98798970b) (w 0x3e4000868c970f 0x3e60828ae68003 0x1a3635c87470b11 0xa625c4c90109bd)) (q (w 0x2e360818b8b85c6 0x2e463e08b8f84d2 0x11dc5c9c4ad09bd 0x2e5e23a895c972b) (w 0x43223bc477095d 0x107a257c0cd01de 0x1c6c48888eb117a 0x11d45ccc4df0e3a))) (q (q (w 0x2e76310863e9737 0x70a5c9c47b1725 0x38c2184b9f80e6 0x2e8e064866c9743) (w 0xd7a5d2c50315ed 0x192a5d3c073063e 0x3cc0884ba985ae 0x143c3ef4bab80c2)) (q (w 0x14325d6c15f02ca 0xc3c41b884f0aee 0x185439c4baf8612 0x2ece43188571763) (w 0x18c25dac4bb09c5 0x15dc4dc4bb78c32 0x2b3e0828ace9373 0x2ee610a82170c91))))))) (q (q (q (q (q (q (w 0x159433b87450b0d 0x91433586c29777 0x1b0e0f88586848b 0x14b25dec5690a1d) (w 0x3f43894bbf8be6 0x57c0df4bc1820a 0x1142964bc382c2 0x19c06c8112978b)) (q (w 0x2f261668b82978f 0x2f125e5c0330329 0x140c2864bc58086 0x2f3e1668a10979b) (w 0x1d225e8c5fd0c7d 0x1b0e2b286c30d82 0x2f4e2b585670c8d 0x10d25eac0731785))) (q (q (w 0x15d431d4bd78816 0x2ef62b28bbc97b3 0x2f6e2c181ef0c5d 0xc42512ca250c5d) (w 0x26945ed4bdd806e 0x6bc14f4bdb8b06 0x2f8625d84de97bf 0x1bd25f1c3d506cd)) (q (w 0x2f960048013001e 0x1c4a5f3c6970219 0x1b8c0e14be981c6 0x1fdc56d4beb8226) (w 0xb543254adb859a 0x2f760b38bdc97db 0x19223a6c74d0b65 0xe5c2524bef8c3a)))) (q (q (q (w 0x210c0f44bf18866 0x1ae43a3858497e7 0x137c45781108b0b 0x16dc0d7853c8e8f) (w 0x24007871697eb 0xbf25fbc86d0026 0xb8c17e4bf985c2 0x2fec5548bca97f7)) (q (w 0x2f2e1668bc9179e 0x2636271898d06bd 0x1142233c46708a1 0x12144304bfd959e) (w 0x30060cf852c97ff 0x279a5f9c99717e5 0x2e624f3c7270d32 0x1a640884b9981aa))) (q (q (w 0x301639184e49807 0xd6a603c3490a85 0x12ec5c84c098646 0x5bc4f94c0b90e2) (w 0x31c076828d0536 0x1a6435b81130222 0x137c4cf8727056a 0x185460582690916)) (q (w 0x3e414d4c0b80e6 0x1a5435981bf0332 0x2f3c063816f0226 0x3e616682691792) (w 0x22a2606c31f1521 0x21c40398c0b01f2 0x97c0a9830081f3 0x303e2d186469817))))) (q (q (q (q (w 0x1da2608c48b1151 0x2e6c3214c138b6a 0xa1c0ca8207018e 0x2e6e1348a111596) (w 0x189460ac2ad1085 0x10cc1cb8334982f 0x306600280e10862 0x18f260dc3730949)) (q (w 0x2e2445a4c1d8c42 0x307e25d87c29713 0x65257ecafd0225 0x1502610ca111596) (w 0x184c4834c238b6e 0x112c08886050d1e 0xad4508444b81da 0x1b8c0df490782de))) (q (q (w 0x5bc613c113184b 0x164c31e4c29818e 0x30b60f489971857 0x2eac2578bc70ccd) (w 0x10cc18c835a9757 0xc4c34a80e3146a 0x3b408083390222 0x116c60c8451089e)) (q (w 0x66c0e04bc78816 0x30be30a899e8337 0x30ce15a8c318976 0xcd2614c1991851) (w 0x12b435c4c358012 0x12b43764c37896e 0x12145cc4c39896e 0x2f0c51585109733)))) (q (q (q (w 0x442515c15f02ca 0x11d45164c25984a 0x102c22d842f0866 0x102c22d8430945b) (w 0x20b619c882c9877 0x1efa61eca030222 0x28d450d87ef178e 0xce407681110d2a)) (q (w 0x102c22d844f08a2 0x1b8e3718110978f 0x6640768c3f8382 0x310613482971166) (w 0x2632621cc0d1111 0x269a622ca2d0632 0xf744c64c4781c6 0x2a8411886fe9893))) (q (q (w 0x2c3e0a98b11161e 0x218a625c48309bd 0x295c166871f139e 0x3b411b811105fa) (w 0xa6a52bc8b31882 0x112c5088b831852 0x9a452b82d505da 0x14245c787b10976)) (q (w 0x287c3ea885d166e 0x197c305854b0c1a 0x30a62418c2e94af 0x1a4448888bf121d) (w 0x2e0c0b780c70226 0x1cc606490f9422 0x95412681e8981b 0x1acc4f9829a989b)))))) (q (q (q (q (q (w 0x44c16a86950896 0x31340b780c705fa 0x6d44218a111706 0x30a4446444b84d2) (w 0x1f8422582b5059a 0x14243db84bb110e 0x295c6068887171e 0x197c305854b0c1a)) (q (w 0x59c142444b80e6 0x112c07c4a5782d6 0x295c56583108897 0xa5c25d82ef145a) (w 0xa3c0398bc704d2 0x3064227855b0696 0x6d4205845b14aa 0x44c45784e285df))) (q (q (w 0x30a606384bb178f 0x1cc5c78b830f62 0x3012627c85f07ba 0x25e4602c7790916) (w 0xf7430a8c4f056a 0x3e432a885f10c6 0x243e18f890e98a3 0x1edc1ee8c291705)) (q (w 0x1cc4878889171e 0x13944678978921f 0x22341ee86150906 0x243c15a8c0d1112) (w 0x3e432a82ef18a2 0x122c47942ef8896 0xf742d286150aee 0x30a625d8b98919f)))) (q (q (q (w 0x313e07c8a1f189d 0xb345d98c0510c5 0x217c1ee8c4f056a 0x26825d9c0f9143e) (w 0x303444686150906 0xad41668c4307ba 0xbbc0398bb3121e 0x262c61e42ef8896)) (q (w 0x137c393871f0d32 0xf7418c88a70916 0x116c0398c45145a 0x243e32a84a90816) (w 0x2342516cc4310bd 0x15dc0898979025e 0x218c34c88cd0c2a 0x138c18f87270e3a))) (q (q (w 0x195451683dd131a 0xf744f384e2825f 0x1cc097888910ae 0x3122097c4a9121e) (w 0x17da487ca2d063e 0x19bc14386eb04c6 0x2cc02280c70836 0xad434c81110226)) (q (w 0x267c19087270e3e 0x120c4c684e3131e 0x222444683dd0c2a 0x11648787df106e) (w 0xa342fe8b290c79 0x1a6408980c7050e 0x2e0423a84df0e4e 0x2ecc2938045059a))))) (q (q (q (q (w 0x287c305855b00e6 0x112c17784a9025e 0x1cba022c0f9036a 0x113a097c4830aee) (w 0x15c428442ef89aa 0x112e489841e8837 0x6dc2e5450989be 0x17de3ac850f169a)) (q (w 0x1d0a397c4130629 0x2404323490f8d32 0x25e62d2891389be 0x4424f3c2e9162d) (w 0x1a4e07682b50d26 0xbf2216c42d0515 0x2e22349c8b30d26 0xb5417187b30976))) (q (q (w 0x310411b8692945b 0x122c32f8615145a 0x1a4e02280f900e6 0x2f24306842b08c1) (w 0x21cc1668b810cbe 0x6d426c865f0d26 0x2702349c0f9008a 0x21bc30a857707ba)) (q (w 0x1a4e02288670d26 0x214c17e82d51735 0x1ecc2158aa90976 0x2f243068b811842) (w 0x21cc32a82cd1796 0x11407c81b50d26 0x3e61dd85be808b 0x442349c4831175)))) (q (q (q (w 0x160428648bb80c6 0xce422749c1863a 0x2ca61cc8334945b 0xe9e1d583a70a51) (w 0xeae185830906b1 0xa5a25cc4b909c5 0xabc3124b9b834a 0x2f2e06084149767)) (q (w 0x128e253836d0945 0x138a253c48b11a5 0x3b414e4c0587be 0x169430a88f2981b) (w 0x169430a8a80987b 0x3106329860c9503 0x25b62bb861512d9 0x18ea277c4e709dd))) (q (q (w 0x126c21b4c438cae 0x31262c5863a988b 0xb1c5b78c4d1069 0xb543274b15962a) (w 0x17ac2f88afa8c9f 0x108c2f6863295f7 0x1cd439989590eee 0xcfc5a544238a1a)) (q (w 0x313e19f898e9697 0x314638d88c90885 0x137a629c4bb0f51 0x196458a4c5198a2) (w 0x315632a860c962b 0x174262bc6510c19 0xefc1a74c5987c6 0x104c2298c5b88a2))))))))) (q (q (q (q (q (q (q (q (w 0x169c19e852898bb 0x173c50584e498bf 0x318e18f895698c3 0x31964cf85ed18a1) (w 0x319e1448a310329 0x22aa634c5970c81 0x63428f4aed95da 0x152c3054c6b8b1e)) (q (w 0x14ec147853c98db 0x31c6283851e98df 0x1472639c5510c15 0x2d0a63ac5470a0e) (w 0x102c2294b438462 0x31e60d88ac098ef 0x2da61348b691165 0x179263dc65118e5))) (q (q (w 0x31fe2ba8c7d879a 0x6ca640ca1f1001 0x66414e4c8380ae 0x2e402b86f2990b) (w 0x137a643c299052e 0x141c6374c89935e 0x151c3054c8b8a8e 0x323e32a8a1e991b)) (q (w 0x1f3407880f70cdd 0xed2648c6ed06ce 0x23242d5833b0762 0x243429443b191d6) (w 0x2aa649c447076b 0x2c761178195163a 0x1694559877d0b91 0x325618c842e8efb)))) (q (q (q (w 0x325e281831f12a1 0x314a479c57711e5 0x1bc5a54c5385c6 0x326e0378b2e9933) (w 0x2a7e464895f153d 0x190c3108207168d 0x251a5a3ca110c7e 0xd724a3ca1105ba)) (q (w 0x117c5ae4c9d8dba 0x327e24d864296bb 0x1082096c12d027d 0x56441c4ca195fe) (w 0x328e0828c769073 0x143a338c6710841 0x101c6284ca58a06 0x11e623c84ab194f))) (q (q (w 0x11b6234846d083d 0x1b32654c5070c09 0x32ae13e8be797ce 0x10c2656c0731521) (w 0x432657c42f006a 0x3542428a399472 0x32ce069810c9963 0x322a524c0d51491)) (q (w 0x12cc5224cb58b46 0x25364a6827c948b 0x13ea65bc2b511e9 0x20a65cc65707e6) (w 0xef40a740838d02 0xc244d6468189fa 0x81c0c94cbb861e 0xc3406f8420997b))))) (q (q (q (q (w 0x19f439b4cbf8612 0x114a661c27f1983 0x11421dfc451077e 0x1b1413e4cc588b6) (w 0x117c5b64cc78ec2 0x10c41cb84329993 0x2fc65f884309997 0x280a666cabb0a51)) (q (w 0x1822667c74113a2 0x151c3044cd18a96 0x32ec0ba8cc299a7 0x113c02c84509977) (w 0x1822661c40b08b6 0x147a66ac45d0cba 0xccc2904cd78b16 0x336e02b845299b3))) (q (q (w 0x230628688c10b91 0xc2c1ac8a27175d 0xc2c57b4a278612 0x12a427a4af7861e) (w 0xc00580e4975f 0x337e037811099bb 0x18fa670c2ab0c7d 0x33840924ce3859e)) (q (w 0x2cce599864299c3 0x167a60ec58b1839 0x13244b44ce5841a 0x339e32d83b292d3) (w 0x18ea674c94d0841 0xe4c2178ceb8bf6 0x82c2cf4ced871e 0x1d044e883aa99df)))) (q (q (q (w 0x1694187830b0a52 0x185454643ab9076 0x33ce481864c99e3 0x33d62f483bb0bc5) (w 0x113a67bc1b50ab9 0x10442284cf9869e 0x148465e851c99f7 0x33f632b8932997b)) (q (w 0x33fe3b68b4315d1 0x3406286847517b1 0x182a681c2770ddd 0x11c426a4d058ca2) (w 0x342630182989a0f 0xa6a685c49b085d 0xdb426a4d0d8356 0x34462a58d049a1f))) (q (q (w 0x1be2689c6a90345 0x217400780090026 0x11441a5872e9a2b 0x91c496472f88aa) (w 0x12144e189ba925b 0xcfc0dc835a9387 0x11a41b341b996b2 0x117c3044d178716)) (q (w 0x120c30a88d29a33 0x347601b81929a37 0x147c68fc51d0406 0x162c499863b0bf2) (w 0x86c0d04d218ca2 0x1db2691c5290a5a 0x18544894d258a0e 0x120c5024d278906)))))) (q (q (q (q (q (w 0x12542088968940b 0xbc01281cc92d3 0xcc01381cc804b 0x185416089749a53) (w 0x34962a48d2492eb 0x111a383c4010e0d 0x243619f8b59121a 0x22dc464871b1489)) (q (w 0x7a2696c4b31a57 0x724310820717f2 0x10ac31f86431702 0xb343058bcf18aa) (w 0x1f9c0ae8bc90caa 0x34c60d582969a5f 0x13143ef890d0fc5 0x7543eb85550a9e))) (q (q (w 0x3b40b0804b020a 0x34be69780e69a67 0x2b2c13482870172 0x5743f382e1132e) (w 0x106c1578b609a6b 0x6a40d581e90daa 0x9a43f3815d0302 0x13c461487da96c3)) (q (w 0x195462a8305168e 0x2d845f981fd05aa 0x1f4c1428d350536 0xa1c56586d501c2) (w 0x5743f382e1132e 0x2d1e17187a504d2 0x9a41438acb1a5d 0x34be22f8c4097e7)))) (q (q (q (w 0x265c5a3800b17e5 0x2d1e0ae87e705c2 0xa145a3818d1631 0x1f9c0ae82e1132e) (w 0xb345654b1984d2 0x2da45e480b90daa 0x34ca58ccb191166 0x3fc3d280570392)) (q (w 0x2fce0ff8d28968f 0x1a4448888cd13d1 0x1cc18f8a2a9a67 0x1cc3718bc29a6b) (w 0x30960398c249787 0x231a5e1c0ed1785 0x39a463c073067e 0x75269bc7db16ba))) (q (q (w 0x12c02b8b47128e 0xa1405c86d516d2 0x9a43f38acb050e 0x1b561708b9a80af) (w 0x2f0c3e280570dfe 0x15e13487e702ba 0x2d143f3815d0dfd 0x6245b04b4780ae)) (q (w 0x1ccc3bb893a96c3 0x1fb43ed8577175a 0x1f7c30a865f0cc2 0x22cc16e81e9031a) (w 0x1f9c02b8b4502ba 0x1fd41348b47050a 0x120c3e9493b9632 0x1f5c5648a1f0fb6))))) (q (q (q (q (w 0x23ac3bb8b7f0c5a 0xb545d6872d0e66 0x63430a82e30f4a 0x57445982dd03d2) (w 0xa143f38057168a 0x2c643fa8269168e 0xd4c2714bc39276 0x1cf439185110a5a)) (q (w 0x1e043c18787117e 0x57c0b084bb0c96 0x6cc0058d3702ca 0x15dc3f6854b0fc6) (w 0xa6c5b082d51786 0xb8c3d282871596 0x7a40c687df0c2a 0xa145a2815d05ba))) (q (q (w 0x182c58c87f504d2 0x2d1c02b88b31276 0xcfc29640578fce 0x143a0aec16502c2) (w 0x2c9c3f147a58aee 0x24ee18f85108fcf 0x24ea3e8c0e30fa1 0x1fc258cc16502be)) (q (w 0x17c0eb405780ae 0x2bbe0d78aee964f 0x110a5a3c5750a1d 0x1b408949239246) (w 0x2f0e301828896c3 0x16fa69bcbd50f89 0x2dac2954d398792 0x34ee1cc833296d7)))) (q (q (q (w 0x191a69ec6b317a9 0x308a69fc6150966 0xb043e441a7834e 0x57c0b1827b00ae) (w 0x308e4a480570f92 0x350629e83c114b1 0x9fa6a1c5a30b91 0x15dc3f64d4581a6)) (q (w 0x15542ab87df175a 0x351e4a48d44975b 0x1f226a4cd410ed9 0x57c0b180571a8a) (w 0x353632f860a9a97 0x5743f18d4f8a96 0x35463f88c230e76 0x1f6c1ee871d1285))) (q (q (w 0x1fc4611860f08be 0x250e6a887ed0fa6 0x5743f1854f1a6d 0x308c39d86af1286) (w 0x58c4c9415d8fe2 0x5760ae80570f92 0x25724a1c26f052d 0x8342ce4c23856a)) (q (w 0x2c643ef420d8742 0x34de69e86ca9633 0x294e02b8a530f91 0x1fd269ec6531a31) (w 0x10d20aec15d147e 0x31c5424d518bf6 0x1d0c33e8d44950b 0x153c3ef87e316b2))))))) (q (q (q (q (q (q (w 0x57c0b181610aaa 0x5760ae80570f92 0x1f145ea8d470d5d 0x1f240af816302ba) (w 0xee427f415d80ae 0x5760ae87f097ab 0x6fc28883550a59 0x1b2c4af86b30e66)) (q (w 0x5940af81610d8a 0x351e2ab860a9a8b 0x34d43e24d538cbe 0x35342a887df1aa6) (w 0xc6406384329a6b 0x1cc6a28a2b04fe 0x15442a587df0fc6 0x1f4c205845b1392))) (q (q (w 0x197c6a987c51a6a 0x15c3e4815f02c6 0x352a0b1c15d0fae 0x29543eb4a2b9a6e) (w 0x27143ed4d3582ba 0xc642178d0b08ea 0x1c8c5d685110fea 0x14ac39d8741117e)) (q (w 0x153c3ef87e30b4a 0x28ac3e28d350aaa 0x1fb40b2815f02c2 0x1f5c22d840b02c6) (w 0x120c381415d82ba 0x1f4c2aa8b1882bf 0x31d43f3470382ba 0x1f7c06d84250632)))) (q (q (q (w 0x120c31685750aee 0x19843fa87db0c2a 0x584381860b0caa 0x1f4c0b187ed02ca) (w 0x257c02b87c902ba 0x256436587330d8a 0x15e33e877b0d9a 0x15e02b8d370f89)) (q (w 0x15c0ae8a530fa5 0x576170829c80af 0x2cca0b0c0370665 0xad417f4163893a) (w 0x1c0e55d8ab282cb 0x141202bc0570fe1 0xc3c3754505861e 0x1bae1d08ce4861f))) (q (q (w 0x33b23e2c40b1989 0x159468b47c98722 0x69e2a681a68fa7 0x2da3a7c4970e9d) (w 0x2c62e40b7819e 0x1a362b2868c819f 0x2f6a3ebc65b1071 0xda460d41ed83da)) (q (w 0xec626183b08fb7 0xfee1fe836907f5 0x3a6074800501d5 0x3482075c40f1831) (w 0xf441d843fd8aa2 0x1f7e0c08bce8763 0x2e8a3f1c5031359 0x10823f3c05701a2))))) (q (q (q (q (w 0x5f413f47ed9a06 0x1fd6563841c8fe3 0x95e2c982570bd1 0x144241cc5571a09) (w 0x257c51a87330372 0x10044f086fb0e02 0xe6432149ad8a06 0x27e62d189f89457)) (q (w 0xcfc20480f10889 0x2c6611b8c7e94a7 0x2cce13f8cc10a21 0x22da5d1c46309f1) (w 0x73a5d6c10d11c2 0x17d45494bdb8aaa 0x146419a4a938bde 0xcfc2944519806e))) (q (q (w 0x2f9260dc5031833 0xb443214be5910e 0x3c42214c5d8b26 0x331619f844498ff) (w 0x17c418e85790a19 0xf741ef879e99cb 0x26964d2873899db 0x3c00480130029)) (q (w 0x2f5427c40158f3a 0x341622c8d0a97ab 0x1a3268bc8bf0eb5 0x34862e485cf03e2) (w 0x191a69ac9031565 0x110a69bc61b097a 0x24da6a2c0f5097e 0x352e02b84bd0986)))) (q (q (q (w 0x35563b985970c75 0x18222ffc5ff0869 0x15c55b4d578ca2 0x1fe02b807e956f) (w 0x1d9a2d8c0570b61 0x15c367476780ae 0x1e2e02b878a8d9f 0x2372332c0570cc9)) (q (w 0x15c33748dd80ae 0x199e02b86668cdf 0x1afa336c0570cd9 0x15c36046bf80ae) (w 0x1af602b86bc8d83 0x762335c0570cd5 0x15c3e641d980ae 0x602b80008f9b))) (q (q (w 0x91249bc057126d 0x15c5d5424580ae 0x1b0e02b86c29757 0x17a202bc0571921) (w 0x15543074c91879a 0x153c2aa88829ab3 0x24dc18e850c9ab7 0x4fc01f81409abb)) (q (w 0x4fe33686be807f 0x224a6afc3430a59 0x2c962ab854f164a 0x14f26b0c8d90535) (w 0x358e28381ab0a92 0x359643381751001 0x7a26b3c3530a59 0x17f4310829b034a)))))) (q (q (q (q (q (w 0x140c2d28b6a9ad3 0x1af435481a09ad7 0x35b622e8c408343 0x1c926b7c3dd0b9d) (w 0x21ec0098009001e 0x35ce33783669ae3 0x35d620980fd08a1 0x12821cbc3971455)) (q (w 0x28ae31e86430c3e 0x73a6bbc17504fd 0x18ea6bcc1d50052 0x2bac2864d7b8bfa) (w 0x1cbc1a7845495d7 0x2eb607a8bac8e5f 0xa7414c81a51369 0xe741c984f6936b))) (q (q (w 0x35f618d8d72873b 0x1a4a6bfc0e30869 0x153c610469382ea 0xbcc3058c8d03be) (w 0x1146b84d8185d6 0x131407a84429b07 0x232417187bd1b0b 0x31d44434d878df6)) (q (w 0x361c2108319063e 0x3626200856d01b6 0x202c31e86931145 0x2f942a5854f1136) (w 0x15bc2b98c8b18de 0x15b41bc837506de 0x362443646938ae2 0x1a4e349887b08ba)))) (q (q (q (w 0x15dc03981751029 0x153c44d880b07ba 0x35c44518be50a96 0x2af431e8c8d0c16) (w 0x15cc11b869310ba 0x15b41bc837506de 0x360441182eb05e6 0x18f2349c2f30c1a)) (q (w 0x147a40ac56d0ae6 0x15b41b7851d02c2 0x13c52c4d818ae2 0x135e26b84fa809f) (w 0x227a6c4c1750385 0x16c29d46938d26 0x362e2b8856f0a7a 0x108a6c6cb4b10d9))) (q (q (w 0x108e160848f0aee 0x27ba6c7c5a51add 0xdd41b7856f04be 0x185446d49ef8ada) (w 0x8dc2d2896c9b23 0x25b6349889105aa 0xc7c5fb8a1f10b9 0x22fc46487e31536)) (q (w 0x5d40e186af0d5a 0xb8c61087bd1046 0xde41ba836f03be 0x54405806d0a16) (w 0x25b444d825f04b6 0xdbc1ba8379046e 0x205445186931122 0x25b617982eb113e))))) (q (q (q (q (w 0x35bc5fb8aa710f5 0x1e1438587591536 0x18542d286490f06 0xdd41b782e30f7a) (w 0x205445182d506f2 0x365622f8d809b27 0x15442f0861107ee 0x221c6c9889b04be)) (q (w 0x1a4c448889f12da 0x15bc11b82f305d6 0xfde2b6837506de 0x15443088d9513dd) (w 0x43a349c89f0cbe 0x66414b496d81b6 0x364e54c880a93df 0x2fda6cac0731015))) (q (q (w 0x12ec25987bd0206 0x35c41ee85a51262 0x157c32a86611146 0xde41ba836f046e) (w 0x5bc28f889b0a4e 0x66414e8d950386 0x15c42b682371b26 0x202c443869307ee)) (q (w 0x19846c78d709b27 0x364c35b875f113e 0xde41ba836f046e 0x363e44386931136) (w 0x33e26c0ca551b01 0x24c267cccc30816 0x287c43684b307ba 0x2e3c3de4d93846e)))) (q (q (q (w 0x18c40a981649b2b 0x1d5425d88cd0f7a 0xf742418d6f1262 0xfdc11b8d9310ba) (w 0x78c0ef82610c2a 0x226c2d2889f1b1e 0x2a620b2c8870d26 0x364e2d2852f0d8e)) (q (w 0x9a4347896d1045 0x27bc14e80ed153e 0x21740398d930332 0x2a9c436833f157a) (w 0xfdc11b816510f6 0x169444f8d8f1016 0x59644386931136 0x257c13e85f31831))) (q (q (w 0x1c1437d8d938cfa 0x217420080df083e 0x11d440a82b50936 0x365e2b9856d0c76) (w 0x35bc1ee89170eb9 0xdd41b78d710966 0x16946cb847506f2 0x1d762b9856d0c76)) (q (w 0x2fdc5538a1f0941 0xb3431d88230eba 0x8dc0b288a3102a 0xde41ba836f0ae6) (w 0x363c349889b0ada 0x27ba0b2c887113e 0x7040ba882304d2 0x195440a46938386)))))))) (q (q (q (q (q (q (q (w 0x1d7416088a28ebb 0x320c14c4917856a 0x9ec1318d8f852e 0x78c3578949122e) (w 0x5d444f852707ee 0x5d45cf81651016 0xc7c4d64917846e 0x228c56d8814973f)) (q (w 0x320c14b4d9783c6 0xfdc0f182691166 0x245c4114c838a4e 0x5960b2880b1906) (w 0xcfc47489a906b9 0x21742508aa710da 0x245e23a837906de 0x1bc48b8a1f1b19))) (q (q (w 0x365c41180d307c2 0x228c44f86550c76 0x542b68573046e 0xdbc1bc837504b2) (w 0x245e0b2825b1136 0x7cc1518469126d 0x317c10c862d0a1e 0x2bcc2bb89c10e72)) (q (w 0x185442085630a06 0x320e19f835895e7 0x14746c0831910da 0x36362b8856d0aaa) (w 0x19246c68af317c9 0x23344af88eb1316 0x1d543a98757117e 0xdbc1f089310b9e)))) (q (q (q (w 0x18542d2837906ea 0x96400a8237113e 0x245c1b7837906ea 0x560b2825b1136) (w 0x19840b2c15909fd 0x11d41e683dd10f6 0x23343af862d0ba2 0x98411b86af0d6e)) (q (w 0x18540f181df0a9e 0x2f942a5889b0aee 0xde400a88910a8e 0x228c349837506de) (w 0x2f941fb823718aa 0xdd41b783790a8e 0x22442a7880b00e6 0x56443d4755802a))) (q (q (w 0x174415a83dd05fe 0x8dc30a85770e72 0x1d7c35788cd07ee 0x34c14149178d6e) (w 0x1d7441182b502ea 0x252448b88a31b2e 0xfdc11b86930d5e 0xde42a38be51136)) (q (w 0x77c130837506de 0x202c039854b03c6 0x181c00a88910a9e 0x117430843f78eaa) (w 0x31bc52c887b0cc2 0x15bc1fb853b1b16 0x54448857106ea 0xa7c19c8a4c802b))))) (q (q (q (q (w 0x227a349c54307ef 0x15cc31d4015802a 0x29ec5f247558ada 0x1d761ba836f06f2) (w 0x245e28f8d1d0a39 0x35ca498c4090ddd 0x2cc1c084690752 0x1074220844506b2)) (q (w 0x158c200831f0842 0x102c68240b39082 0x126c2058cae8ac7 0x2bce1348296949b) (w 0x7ce0f981f90a1d 0xa6a682c21f126d 0x22aa422c269108a 0x347646488eb117a))) (q (q (w 0x1b3a3aac7551145 0x30e26c5c26504ce 0x12cc6274d8d8cce 0x366618f87e29b2f) (w 0x1d52576c33f15d9 0x23123aac4750906 0x259422b4d9b81ea 0xb5460649658206)) (q (w 0x6cc02d8ca2981b 0x336e02d8cda9b3b 0x2bb6464895f15d9 0x24da02dc05b069d) (w 0x116c6ce4d9f8b52 0x1e1c39189be9b3b 0x228c4dfc5a51a7e 0x31bc44884b30caa)))) (q (q (q (w 0x197c44d85710ade 0x3686305866110f6 0x36041ee88f3110d 0x31bc44885a50c2a) (w 0x197c44d85710ade 0x21ec52a885d0906 0x182c32a88a30cc2 0x3062479cda110da)) (q (w 0x34d438d85eb12be 0x12cc2d283dd09c6 0x368618f89989b03 0x1aaa6d1c8c91989) (w 0x369e6918da58cda 0x1b346d4c6971339 0x5d40698dab8506 0x153c2a3880b110e))) (q (q (w 0x1cc6d34dad91e6 0x294c089806300d2 0x1b34464895f0d2e 0xcfc131827d0d8a) (w 0x287c213886d0c0a 0xdbc2b984d90942 0x34c420857106f2 0x36b444885030c1a)) (q (w 0x10046c389e2884f 0x13c442e886d0606 0x109c43d845f08ba 0x208c23a82b5002a) (w 0x18ec40a860d059a 0x109e32a85730ada 0x148a420c16f0505 0x44c2148691130e)))))) (q (q (q (q (q (w 0xde41b784d90942 0x23a21b7c5710ada 0x21b418184011b0e 0x117c22e84f110ba) (w 0x202c039836f10f6 0x34c21388870aaa 0xad447980150c1a 0x15cc2b6863b08ea)) (q (w 0x195440a82cd1046 0x18542598a7686df 0x153c405850b008a 0xf741b788a30aee) (w 0x109e479854b1136 0x208c214c2c10ed5 0x226c2a7880b084e 0xdbc45188f30a96))) (q (q (w 0x142c259875c884f 0x1cc6cb475d87ba 0x155c2f2880b079a 0x542b6856f1136) (w 0xf743be481591e6 0x185425988150aee 0x15dc1ee8c3c902b 0x208c45f8d98930f)) (q (w 0xf345d380450dbe 0x226c2ab85e51016 0x116c42e8755130e 0x15bc306881510da) (w 0x228c47980150ada 0x109c448850b06de 0x32940db852a8adb 0x226a0dbc8bf0e7a)))) (q (q (q (w 0x21722b7c65f0eba 0x1df424184a919f2 0x22441ba83dd130e 0x17da1bac5770c2a) (w 0x1dd43bb895f0e62 0x21b22fbc5030ede 0x23cc303856f06ea 0x109c2b6865f1136)) (q (w 0x2ac21bac36f1146 0x5641828427856a 0x226c2bb8af10f3a 0x542a7854b1016) (w 0xc7c553886d11e6 0x15b63308abd10ba 0x202c2b7c48f1359 0x217418f88f30aae))) (q (q (w 0x228c2b68891157a 0x1984553886d06de 0x2ca3aac37510f6 0x18c46489d112b2) (w 0x2bac396873500d2 0x1d5444d85770a1a 0x15b44488503067e 0x228c553886d063e)) (q (w 0x198455e885d06de 0x2e92059c37510f6 0x77c4ed4375867e 0x286a00ac01503ce) (w 0x169469f87831316 0x22442aa880b067e 0x221c2a8889b0a8e 0xdbc45188f30166))))) (q (q (q (q (w 0x349c25d8d9483bf 0x2a3441141e78b4a 0x116c42e861503ce 0xdbc45181df10da) (w 0x151c44885511136 0x2cc443860d11e6 0x6cc005841483bf 0x15cc13488450c0a)) (q (w 0x15542b8837903c6 0x2a6a0f3c8f30a8e 0x36443de87830e16 0x79c00a82d505c6) (w 0x21ec55e8aa710da 0x226c1b788a303be 0x221c2a388910aa2 0x306200ac8f30166))) (q (q (w 0x1c2c39e88ab0be2 0x77e2598d3f0f06 0x6ca0f3c4bb1a69 0x363c14e860319b6) (w 0x79c3de82e30206 0x16941ee81df10da 0x181c330887b0c2a 0x151c44d8891002a)) (q (w 0x2cc44385550aa2 0x23cc0f1836f1146 0x2ce1ee892a802b 0xc7c0f1c3dd1331) (w 0x15ec2bc893686df 0x15b654f868e86f3 0x18b42b8c9e513c1 0x1d564c48ab28ae7)))) (q (q (q (w 0x1e0c2f8873d1831 0xcfc2d28ab30eaa 0x1d560ba827a8e7b 0xd3a339c6731389) (w 0x5d43d2475d80aa 0xc7c210477d8a06 0x9ee132827a8f3b 0x16be25b85af0c8d)) (q (w 0x1e9606d831f12d5 0x110209fc1ed027d 0x1ef619f8407097a 0x1442405c6cf0a59) (w 0x1392192c177064a 0x20561ea835f070e 0x24da411c6d105b5 0xf7426d48458576))) (q (q (w 0x3c407b866e90bb 0x21ee033866690db 0x221e30c82b90c5d 0x16452c4891926e) (w 0x228e30a8ab29137 0x23ce2e781f10b91 0x1392495c34f08ad 0x122c4e244818902)) (q (w 0x227a4c4c723130f 0xb8c1814015802a 0xa0c0b88766913f 0x276e0cc852e935b) (w 0x14aa53bc3f30bc9 0x16945598a8d8bd6 0x86410f852a95d7 0x7e60fc85d09b0f))))))) (q (q (q (q (q (q (w 0x365603080f7021d 0x22ca6cbc4010f39 0x369e3e18d9985c6 0x6fc0e182130345) (w 0x2f3c01980e69b5b 0x1b40e14daf9792 0x111402381be9b63 0x2e026d9c0f700c2)) (q (w 0x18ba6dac2cd0cb6 0x172444c46198c32 0x36e611b83009b6f 0x36ee2228355021d) (w 0xc044a089f5053d 0x26ea4fac0150cb6 0xcec6b94dbd8802 0x344c35e4dbf8642))) (q (q (w 0x2bac5a889449a27 0x2d2600a8b4896a3 0x7a26e0c1b10a7d 0xa6c16e82e102d2) (w 0x1d826e1c0150532 0x36b26e2c56b0ad2 0x8e435e4dc78d4e 0x2ea630e8ba89b93)) (q (w 0x27d26e5c5b70a85 0xa8c32549f597a2 0x86c2e64dcd8c3a 0x141210dc23b0382) (w 0x14143b04dcf8d72 0x90411d86bc8a0b 0x37461c585888ec3 0x9ea11fc23f1b91)))) (q (q (q (w 0x1b6c1f2427b8572 0x24610e80908db7 0x87615a884116f5 0x21062c58cfd0cae) (w 0x8762c5821d1265 0x372618d83411b7d 0x374e0b58169052d 0x37560b882bd0505)) (q (w 0x1961a0806506b5 0x141632285a50a09 0x1472322c5f90a39 0x7a26ebc5070a8a) (w 0x5416f41e9802a 0x268e00a89a285bf 0x25fa395c0150e55 0x544ca497f802a))) (q (q (w 0x1bfe00a86fe932b 0x2cda580c0151601 0x545884b37802a 0x2d9600a8b649623) (w 0x265a5b7c01516dd 0x545504997802a 0x2600a80089543 0x20c2424c0151091)) (q (w 0x544a04831802a 0x94e00a82529283 0x4a007c015001d 0x546164013802a) (w 0x30d600a8c34985b 0x3132587c015161d 0x5458a4c4d802a 0x1f5e00a87d6962b))))) (q (q (q (q (w 0x24b24a3c015128d 0x544da492d802a 0x5600a8d68936b 0x1ca26b4c663166d) (w 0x3fc14e4dd98012 0x6ee0ce81ba9bb7 0x376247cc8f91989 0x147a6ecc013001e)) (q (w 0x37762a981850b1e 0x24b26efc15705fd 0xe242e44de1858e 0xbfc16e892c9bc7) (w 0x24b441a4de5860a 0x20d66f282c716de 0x206a5e2cbc51a45 0x59c1444de781b6))) (q (q (w 0x140c2884de982d6 0x37b606d88249bd7 0x306a6f7c0db1039 0x15dc28946fd8dfa) (w 0x5a453a829a9be3 0x92412881e894eb 0x37ce07a8cb28493 0x348a6fac1891421)) (q (w 0x378444f4d238a06 0x80e1018642913f 0x7326f0c6170dd1 0xb740f44df78096) (w 0x37ee2d485ce9bf3 0x1db26fec2691a19 0x22026ffcd0d0c02 0x2f3c3fb4e019792)))) (q (q (q (w 0x227c6f24e0382ce 0x379632d889f82ae 0xb3c163892d16c9 0x37e61708df89c0b) (w 0x1c926bec3211af9 0x19ba703c0fb01fe 0x1922066c0cd01b2 0x1f946f24e098b5a)) (q (w 0x16b42e54e0b912e 0x383e5b782fe9c1b 0x1f92465c8cb0881 0x232a708c16b1a1a) (w 0x15346ff48cb867e 0x19162c586449bff 0x384e6bc8197039d 0x213270ac38106b1))) (q (q (w 0x14fa70bc0ff01f6 0x38662a78d419a82 0x173a70dcae90a79 0x28c46e14e1d9416) (w 0x1b5437f4e1f84d2 0x5bc45f8ca48dab 0x2914242844a9c43 0x37dc083444b8802)) (q (w 0x2fce5f982de948b 0x4400380e71bd1 0x388e32e8d469bef 0xb2c37f8df912a9) (w 0x28440c08dc29c4b 0x37e45cd4e259c4a 0x9a41438a310dfe 0x1b5613486d49c4f)))))) (q (q (q (q (q (w 0x2e436a8acb01cd 0x105c6fb84171c4e 0xa6c0b48e248dab 0x2b6236ac2690daa) (w 0x7526fbc4b30906 0x7a4128804f809e 0x1db41188ae90782 0x180414e854f11b2)) (q (w 0x2072712c29b04de 0x182c41285550aee 0xf62714c6611c46 0x34fc4518b251a9a) (w 0x38a440d84b31306 0x185437d8a2111d6 0x100421c848f156a 0x1bf42104983903e))) (q (q (w 0xf642aa881d140e 0x20a432a88390c16 0x209c200881f1306 0x1bf62428ad887b3) (w 0x3b4330881b0966 0x153c0d58e250c16 0x1f2c413843907b2 0x182a1ecc0d50daa)) (q (w 0x32d440f46d58a9e 0x28824c1cab30c8e 0x14f255ac48f01aa 0xfbc3b445b78b6e) (w 0x13443b443e987d2 0x32d62dc85e4964b 0x278269fc0d514a1 0x1e8247cc40111f2)))) (q (q (q (w 0xcec64e49e1815e 0x195c6244d4d8762 0x2be62d28af89c53 0x232a2b8c5710c61) (w 0x34ec28f48cb8952 0x17141ac4e2b8a42 0x1bc51a8b2e8b8b 0x2ee47064e2d8e02)) (q (w 0x147c01a8d3a9c1b 0x6040f44d3b8a42 0x9ae143828d04d6 0x1072717c2371931) (w 0x17ac5394aff95fe 0x15dc20e8aff12b2 0x3406680841c94e7 0x265269fc48f1a7d))) (q (q (w 0x28d41ae4e318666 0x38d62aa860a9c67 0x2ae257fc31f15fd 0x24443f64ab980de) (w 0x100466287070e12 0x1442383c503063e 0x22fc377842104ee 0x92402742779222)) (q (w 0x37fc13788d90782 0xf62027c1ab1a1a 0x1fb6454824996f2 0x324a6ffc1ab1c49) (w 0x35ca71bc4c3068a 0x6ac70c4e398682 0x26d616f89b49c33 0xc4a71dc6df1429))))) (q (q (q (q (w 0x37c2254e3d95c6 0x3ec07f87129c7f 0xcfc54f8c9c9c83 0x23dc4544e438b4a) (w 0xc7c5394e458492 0x391e138884c94e7 0x39264ac877912e9 0xcfc45585eb0769)) (q (w 0x38fc72243b58e7a 0xbcc4a14e4587b2 0xba414f42f3925a 0x250e53587c085d3) (w 0x13fa485c90b083d 0x274c38244ff87da 0x1fb47228d4694d7 0x306c2e28ca09c97))) (q (q (w 0x1b5444b8503067e 0x1bec380895f146a 0x38d44468b7d0842 0x36c12488a70802) (w 0x1fb472283d91c96 0x17162598ad88493 0x3242211cafb0845 0x5a40e747ed8aea)) (q (w 0x38d45be4afb82ce 0x10044e14c918842 0x392e00d835a9c8b 0x21fa370c6e10b91) (w 0x924726c65b0966 0x92432d887e9c9f 0xf642008e4f1386 0x125424e87689c9f)))) (q (q (q (w 0x394e1dd87689ca3 0x2eb272ac4950ed1 0x1bc0854bad898a 0x36c45b87110d32) (w 0x1f5c3d083d91caf 0x37943e084c501ea 0x395a72cc2490fe6 0x396443f4e5781ea)) (q (w 0x396e1ef84dc9cb3 0x26ec24289110e3a 0x20d420081530f42 0xbf272ec4b30fe6) (w 0x96c2c98e5f9bf2 0x1f0407a86fc9cc3 0x396406d84b31cba 0x1bf612483d91c9e))) (q (q (w 0x1bf4124862711ed 0x92472284b30493 0x16941da424987b2 0xc7c337830e876b) (w 0xc3e6748cc70642 0x184c48888bf1a01 0x100466287070e12 0x3402383c503063e)) (q (w 0x244445f82770c26 0x1cec3558bc484ef 0x9dc07880f70cda 0xc7c281870702fa) (w 0xcfc06d8401192e 0x172450584e28e0f 0x140c18f8276978b 0x325e230860c84ef)))))))))) (q (q (q (q (q (w 0x1e62663ce350f6d 0x331c71a87d71cae 0x38d43f04d019c0a 0x10e46808c969c0b) (w 0x1c2413b8e05082e 0x3406200833f0882 0x222417e85a50c9d 0x188441c8e35125a)) (q (w 0x11d47028d010c7e 0x9dc39f8787083e 0x1c24386870f1222 0xcfc06d84010882) (w 0x1eb43838cc684ef 0x1c1c702464f836a 0x193c44f81b50f9e 0xf6464b8277098a))) (q (q (w 0x9de20b84390492 0x1e6c07a831f1571 0x182c3eb87b91ab6 0x189c20087e51c16) (w 0x105c21c8c970daa 0x250213bc24904ee 0xc7c490464f8446 0x3b45a8470782ea)) (q (w 0x23244af88eb0886 0x227e5ab8e0e8f9f 0x2cd2490c071165d 0x15444414ab987be) (w 0x2c542ad4b358a96 0x21242788b8096a3 0x22bc5b04cc7859a 0x2e414d49d793ae)))) (q (q (q (w 0x76c07381b31a03 0x30845658d5b96ce 0x381616682691792 0x10e420b84d9192d) (w 0x17cc4a84e0b8caa 0x39160ba87078e0e 0x1d82727caab116d 0x395e6d681c30d52)) (q (w 0x55c17f82cf0e55 0xc7c3834e5985c6 0x39643db870782ea 0x36c20080ed01ea) (w 0x39766d98dac9cb3 0x86c5b181a3152d 0x1a343eb834106a6 0x39740ba88890fc2))) (q (q (w 0xe1c3458dd50d4e 0x32fc210841f088a 0x244446486b30eb2 0x1a5426184bd1292) (w 0x43c72786910d1e 0x189c20080731cb2 0x108210dc52701b6 0x1f5c18f878d1c5a)) (q (w 0x86c3e3880d100a 0x182c2a3854b08c2 0x100421c84170c1a 0x331210dc0db0caa) (w 0xb1c129468d9556 0xb8c0a988310606 0x3d42628e4e9557 0x38b60ab8b1496c7))))) (q (q (q (q (w 0x1ee41718157113d 0x38b43db489f8fca 0x383a716c55b0fc2 0x298c2204e0f9ba6) (w 0x393c076889f067e 0x173244fcb630802 0xd4c4bb82670a0a 0x1f9444987d71b92)) (q (w 0x374434684bd0802 0x19dc35c8dd50e8a 0x108420f8445070e 0x24444648759197e) (w 0x1a4434786951292 0x1cc3138401021e 0x141625e84c301b6 0x2d3c2e6c3091af9))) (q (q (w 0x141407b80f1087e 0x31ec44f84c3097a 0x1cc5b187071c5a 0x100421c841708c2) (w 0x182c306821b01b6 0x2d5c707443f8caa 0x1c1e17181570a0b 0x1a345b180ed0f52)) (q (w 0x200c3eb878d00de 0x86c21f88070f8e 0x86e32a840101b6 0x325a21fc0730d19) (w 0x28d4490489f8caa 0x1f5c210878f0e02 0x25de3e58a07104a 0x25dc1668a57198d)))) (q (q (q (w 0x182c06a8abf0a8e 0x14124bbc6550c1a 0x1a34171815701da 0x370a282c81f0f56) (w 0x2b2c0c6868d954a 0x9a45e48bcf1c0a 0x25dc5b18505059a 0x1954200841700e6)) (q (w 0x6346fc450581aa 0x2f3c6638acb190e 0x1f1c16682691792 0x141432a860d0ff2) (w 0x105c705821b113e 0x363a10dc2770872 0x1d6a13bc29713da 0x190c33e88bf0aea))) (w 0x110c23a87110e12 0x282c40115b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340227052891329839108),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9335182999372845826198),(17,128450877253388956818538501),(18,792726454290980997),(31,10551960982613777399815),(34,1026920227353051177),(39,72846340961480782017478806),(41,113260906021007),(43,6936846556150277352341345514569732),(45,126457663250599),(50,1477228511097069575),(63,386578382959305069783817540949021254909969),(65,14315015698960621871108),(70,82209907429036403093209095),(72,9961593115210722435078),(89,1585329197751697495),(91,15237379929192672706579),(102,1842018981268070406),(103,1035946675980648595),(116,14228553877),(117,1026939476591943827),(124,131957436063918),(149,14631198875),(150,86441664509200697687007254),(151,126035128889805808591347780),(159,4237626170582651432904893260144566382616428548),(174,11745411222),(175,4612122914324513988628),(176,116561924366501),(177,77380587521266241387331744),(178,9445746396616225063057),(191,10773348923201055662084),(201,810742502202318980),(202,1026915284316102788),(203,1026919682631049348),(205,10920688690259443122183),(208,32038674249289998237229062),(209,1324114368627269638),(211,1085494517078286505),(217,1035923583082487942),(219,8539926918379562255679575762018345),(220,886464203846024866999950450725),(221,10920936388789107236900),(236,1769972931565568044),(239,563010433473847383),(241,62128917225540),(243,4501514517374382506015),(244,102266259734690),(246,14021128846212858257453),(249,1603336999258267693),(252,13577312588992682000429),(257,9445872506202152607909),(262,131957302001805),(269,1139547602036645973),(270,6247616059698279057990599152410644),(277,999895335282401430),(287,14610298719827592028177),(290,33853833920188962826453008),(292,141298586280021),(297,102266460979345),(299,77380587593332631719485585),(309,6936791018916199809172),(315,9445768898119808204968),(316,27807507699143586621849612),(317,1387177408666705956),(327,1121523314164293729),(367,105014904504479),(370,1612349146651205702),(372,801736952080752790),(375,554663032026981189669787058334),(377,1157522422356033698),(387,80273342496835),(391,166074744438572086273830992015817189769222),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(402,13134536697925339521029),(403,11953940565911115702276),(408,125358554316997),(409,116561924366468),(410,125358017388676),(411,125358554259588),(422,226507784724567),(423,126457663250566),(424,126458200121478),(435,15053020595190753755202),(437,923326993851793540),(439,62129185759317),(440,932334193106534532),(442,1612350795918647383),(443,986377388634980484),(444,2292182188181463838263381710028846),(445,119860593524899),(454,1878069770868858897),(459,1153060606586691772),(462,8744770122914773704864),(467,1612345298024800335),(469,126451421151299),(472,227056735150159),(473,1153060609606779061),(474,508963389050642514),(479,972895731106570390),(489,123314603042287727034376258),(492,92914571714612),(493,7464798320405253933127126395519024),(500,1117016417277452433),(507,103370500236973927715029079),(509,131956429430928),(510,76473745654667421699965096),(522,981902380739747986),(525,15436906723),(529,20771479613850100410051053039454167060),(531,103912238145621),(532,563012082606710825),(534,66801010733996155004666020),(543,3800421137434477248532),(548,436896998315573301),(549,53332153114644),(563,74961665957369359715942550),(566,1531276106215890964),(567,126941712488478997090025498),(571,1585320401255964703),(572,563003285842878486),(576,1585320400853270605),(593,138553499295956),(595,563017030879158366),(599,153937332396051),(604,1585320400517718047),(619,5192853998051469872759626200776862),(629,8302003222551192674454),(631,9335178524913900683425),(639,77380144799410672119685280),(642,348491184375750782338392744673744083140628),(644,3579091739247865643028),(652,128106796458149),(653,3394583760612337287176),(667,15385147558008749203476),(689,1139534415213011140),(694,10367565622014466637846),(695,37782732347147742702239785),(696,37783433323425292444385340),(697,37783433354955438108090450),(706,2271899778577775274351287710793772),(707,13429788193594314162220),(708,13429788191944442740780),(718,1080994217999302828),(719,1135039063399170220),(720,1135037413527748780),(727,1720442134777831503),(728,33551491928950896100589612),(729,13503521126143398363182),(731,8892375605650314879142),(734,131957436235982),(735,131957436039342),(736,131407076245678),(738,3579082729299831341076),(739,115459352469611819148615729),(742,32039855016569794759639046),(750,1265544484197122068),(755,9445818464106941358256),(763,115154353777909426801123369),(767,1022438075987951764),(780,1711436585125773371),(785,1017933926738911410),(786,138555311210682),(802,9335183037310225391812),(807,77380587498734498214191266),(818,1769950938648330244),(819,1787965337157812228),(820,1711436586065559605),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,107606942218116409841975316),(825,508960090380992520),(826,1711436584052219964),(827,14352044320389790793794),(828,11400542730254677229576),(829,3579091736498750930966),(830,3547445),(831,188572754493532),(832,5192853998655858964055549866664086),(835,3481873),(836,3547409),(837,14499618272979467206722),(838,954860989081362564),(841,6937173413731375992848760355668055),(843,3514649),(844,3547417),(845,3416349),(847,3514653),(848,3547421),(849,3547423),(850,3350821),(852,3252519),(856,2892073),(857,3481897),(859,3547433),(860,14942340130748496445506),(861,124826092304153396034289690),(862,1783483730447679532),(863,1819512527466643500),(864,1842030525603495980),(865,307042983687456031321362907180),(867,2941225),(868,11400650838089163833364),(871,2150190453584585897409895756611588),(874,140754200354985),(875,3252549),(877,122407871739043814562168848),(880,1481746407194722384),(881,19931512840),(882,10920927384338228887560),(884,126035018123768025208995866),(885,138554573168781),(886,14610298737421724516418),(887,1878068121400131634),(888,80273342496875),(889,756685010740740136),(890,1026900988382969956),(892,954843394345042004),(894,136350783955029),(895,103915996954786),(897,1616859344019447902),(899,1153060607928557718),(901,3449175),(903,3514711),(905,1134987379439861884),(906,1080944183911415920),(907,963850593599782998),(908,1035908187637710950),(913,3514721),(914,1008886589873487968),(916,810728206269186100),(917,127006345101462),(919,549710667369995814319500083332),(920,3449189),(921,3481957),(924,14020088513050473963580),(926,549501283859152983),(927,3481959),(931,436900847075639304),(933,2271904730338006202848682145497134),(934,14610325770565971460142),(935,9445872508950864920789),(938,11363649245956354228265),(940,3481969),(941,107605761626495690282967060),(942,126457663250575),(944,14610330271413866733609),(945,1031448572636463213),(946,15385039458423552778281),(947,51177427936563469212387987541813526534),(948,136354073264332),(949,4612194980714644938793),(950,1044962122311188649),(952,1265562076852731924),(953,77380587633869427754893516),(958,107599010140683813456879657),(959,633901773527669425848832401556),(965,59152694578462176571797440854736879652),(968,1035926876180766772),(974,1531279404348096532),(978,1878056575655444533),(979,711649014467035166),(983,1335446),(990,188023401308247),(994,1121518367436087446),(996,9445872495206566863053),(998,119998505593084561080893444),(999,15237519568273140277330),(1000,959366238378991749),(1001,15053034108739421585474),(1003,139103321735313),(1005,138553499295951),(1007,139100369035433),(1009,13134545706772720951337),(1011,222655533981702),(1013,7785287196512965771396),(1014,9445818460804647592017),(1016,11363649242107861958661),(1018,3394583760616229994504),(1022,77380144799411771899838671),(1029,487301963791058876397327476192998517260292),(1034,1585447395251560456),(1041,1765445692438200350),(1046,972895731105456151),(1048,1153024869572804753),(1050,1153060604170485920),(1052,139104932995241),(1054,990909030103941189),(1056,6247608628430823146992894694826004),(1057,1026924081684324520),(1058,2535563670948496279326199803920428),(1060,77380587534757796332716192),(1062,136349240836228),(1064,15385147566807594008612),(1070,1585329197751713884),(1078,1842020080779714564),(1085,14647012054641986838534),(1091,1711436585125765173),(1096,517249969098023311461261407400700556984364),(1101,117661570228375),(1103,1139547609956532436),(1105,1720443784716410974),(1109,1540287703718486098),(1110,1265559329550417942),(1111,2892057),(1112,436900847075622920),(1113,12752167062),(1114,210015110283326),(1115,1540282755446382614),(1116,114860497212369227316109380),(1117,18790662151),(1118,210013029818430),(1119,3416421),(1120,34156213174253781957345348),(1121,1265563178176659478),(1122,423386198426435592),(1123,463924093771915295),(1124,3383639),(1125,8227711775470338473992),(1126,3416445),(1127,563012082741321825),(1128,37783433354953239219109968),(1129,4612235516962065334364),(1130,4612235513113774637133),(1131,131401304367238),(1132,1071984270166614182),(1133,1720442135448969278),(1134,262468981064678267941168398340),(1135,102265185853589),(1136,2810137),(1137,1265563178176757782),(1138,1540282755446104086),(1139,77380587570808037050065044),(1140,1531274456680013844),(1141,3383679),(1142,3137917),(1143,153937332322312),(1144,3121521),(1145,1657386792661942317),(1146,169328817643570),(1147,141303955292256),(1148,3800484193329906098198),(1149,136350247157790),(1150,3137879),(1151,22078996488),(1152,3137889),(1153,210562987049040),(1154,1544781406935744532),(1155,12147204133),(1156,3449141),(1157,29319919527918515348176916),(1158,3800484194429417340950),(1159,2941209),(1160,3416405),(1161,549499634189058140),(1162,9335137996365948010692),(1163,71335183677961894102401192),(1164,1724931989905834064),(1165,210015110414430),(1166,3449173),(1167,27808430166961558508437516),(1168,1477242804748230673),(1169,14094852763866106617878),(1170,11342700679),(1171,187473242849360),(1172,4612194981816908087334),(1173,69521425950599287017750662),(1174,102266461036706),(1175,3023129),(1176,15385134050510213890067),(1177,9445872508951536042172),(1178,1153060608666992819),(1179,262470492037476332793191841836),(1180,117110606307475),(1181,1603336999258464292),(1182,12751913107),(1183,1603336997244919844),(1184,77380587498732848208527522),(1185,1116979577395879989),(1186,1720437186975481918),(1187,105015978401969),(1188,3416373),(1189,508960090045857833),(1190,1535760461839351828),(1191,2924885),(1192,30528992889958886600376340),(1193,1071984270166769833),(1194,104465350074518),(1195,3579082728199984545812),(1196,3514709),(1197,127554691555464),(1198,1153060607593250925),(1199,3383655),(1200,2941285),(1201,210013231210558),(1202,999917328065151135),(1203,210013029646387),(1204,1139534415481462938),(1205,15384967400829514850324),(1206,1261054628464869384),(1207,37783433282875301464145940),(1208,563017030140600370),(1209,1607853794636169276),(1210,208915598680117),(1212,4501514517374382620764),(1213,2793769),(1214,2531625),(1215,815240603667447956),(1216,1540284404713799750),(1217,7748497031952146771630088902131764),(1218,1387154318989631508),(1219,193522436022369),(1220,235853633691745),(1221,3449161),(1222,436900846270709768),(1223,436900846270726152),(1224,1477242806694608904),(1225,68725181423666),(1226,76171182117838041390874820),(1227,1139514621721690274),(1228,53332018856004),(1229,67103426624810402723315854),(1230,18790817812),(1231,4612235510914550038588),(1232,4612235510914415722556),(1233,623994323909329235074650570885),(1234,940942028867029695485570416676),(1235,12148048020),(1236,2793801),(1237,193520556744784),(1238,6247244621162532862840330308976646),(1239,194071990353982),(1240,563017030140936245),(1241,10920927384338698674214),(1242,774712055513211030),(1243,3579091739247999860806),(1244,1711436585461653596),(1245,1531277205324841013),(1246,13134568224770857803817),(1247,4612194981816639930455),(1248,1603350193599430733),(1249,436900846606368821),(1250,193521630584924),(1251,209464549187676),(1252,1153058409375523029),(1253,8191210140627843006487),(1254,1333121018595975206),(1255,193522435891294),(1256,3514697),(1257,29058301960),(1258,180325276237865),(1259,4169401061502011736081),(1260,963862685744357416),(1261,1612380483202375750),(1262,137454121820307),(1263,1531279404817883156),(1264,74961075454363176883257360),(1265,186923755470933),(1266,3121493),(1267,127005539819679),(1268,114860497212360430753120276),(1269,27917451272),(1270,140750106255527),(1271,12752142375),(1272,102770058275970783453151252),(1273,1333157301674344456),(1274,5192923324204900807452212732362902),(1275,27917623316),(1276,9445818460804647608401),(1277,436899747497435206),(1278,153934379532305),(1279,117658348167263),(1280,508960090515619908),(1281,180324605132841),(1282,15385147560759206117436),(1283,1026919676791791668),(1284,43985028677640),(1285,3023201),(1286,125906699329709),(1287,4169419077553211744326),(1288,12617949348),(1289,436899746759098376),(1290,1477236208819634246),(1291,2531609),(1292,563003285842878534),(1293,1477242806694625321),(1294,23690649608),(1295,140754200223957),(1296,37783433354950489835978772),(1297,15200680126069894455316),(1298,114861087508179586625601596),(1299,1135032458006888515),(1300,12138340443856163864596),(1301,77380587570810235804811452),(1302,999917878962176071),(1303,103366241173637),(1304,99517749108884),(1305,1387155418031472676),(1306,3481929),(1307,2695449),(1308,414377899525849108),(1309,1481731012152557588),(1310,11275468809),(1311,16980582632),(1312,436899746758688776),(1313,9335097462319832473764),(1314,529891535785952985963042103442),(1315,414377899525832712),(1316,186923486978116),(1317,103365905481887),(1318,9335065929974877429893),(1319,1950105371452784676),(1320,414377900465373204),(1321,188023401275411),(1322,136904768676053),(1323,12617949347),(1324,117661570228358),(1325,18790916104),(1326,226506979418206),(1327,238718270457413640),(1328,18790645765),(1330,8560320698775009263749),(1331,18790817814),(1332,68725987065909),(1333,22884286472),(1334,14020088513050473963612),(1335,14020088513050473570349),(1336,125355601207437),(1337,4612194980716792684626),(1338,117659690885278),(1339,77380144857966263972266129),(1340,563009333559541840),(1341,4612194980717128302672),(1342,563012082607071326),(1343,72543961856062238917140564),(1344,4612194984565821653040),(1345,1044961022799618212),(1346,990910679572062229),(1347,1661854653530554376),(1348,1013428127954141332),(1349,9445872506200005189796),(1350,1612356293946564646),(1351,50583239688200),(1352,53332018757640),(1353,4612100396326377119764),(1354,563017029469773877),(1355,26391030841364),(1356,162730942472230),(1357,188023401275423),(1358,1612349146651058246),(1359,15237506057473788264470),(1360,9445588749185166082193),(1361,186925366042709),(1363,140754200305879),(1364,1153060604975915181),(1365,1153060603700699281),(1366,1477242804882251784),(1367,226509394722824),(1368,68725315903548),(1369,1720442135448969310),(1370,563017030879060050),(1371,262466865186185465618499887131),(1372,1477234008655208465),(1373,3137895),(1374,140754200305877),(1375,136905372786913),(1376,1121523316177813670),(1377,117658348609669),(1378,140750240456864),(1379,187472101801992),(1380,16711950551),(1381,12617949317),(1382,118761685827731),(1383,136353871487108),(1384,153941761490952),(1385,126037453485803870320500804),(1386,1116981224717148247),(1387,68725181661244),(1388,3468402264857574031380),(1389,103915996954748),(1390,1080994217999302821),(1391,360326454573170696),(1392,77379554463065167451390111),(1393,13356122247),(1394,103366240018453),(1395,1116996073828835462),(1396,131957435981998),(1397,14094924823110016024614),(1398,1860043277261791270),(1399,1071984270167023791),(1400,508966136084504593),(1401,12752167078),(1402,3800443658184345960468),(1403,196820165517379),(1404,1612356294147891270),(1405,127555161366691),(1406,23958028296),(1407,3984951637365872042066),(1408,9445818436614452674719),(1409,77380144799408473029337248),(1410,1071983720075149383),(1411,70428452361209934345814166),(1412,11945697303),(1413,136904701681880),(1414,140749435166880),(1415,1153021021282099345),(1416,1153024869572796561),(1417,841876607301413200737071677508),(1418,139104395477152),(1419,127006345150639),(1420,9445818464098685952049),(1421,68010268703105347361185942),(1422,2542568099300901199494519804879232591740412044),(1423,9445872513900143747260),(1424,1080990368634101844),(1425,1035945576267300947),(1426,9150598493086273863839),(1427,1044931881915940873),(1428,130307430326404),(1429,8560320698771720708229),(1430,124807187701924),(1431,1477242804748034056),(1432,124806717800596),(1433,30528992813381748808515604),(1434,1121528814003601508),(1435,1153054007906025632),(1436,127005539614855),(1437,1153054007906115744),(1438,954849988797194324),(1439,1711436586065502268),(1440,1031423832416747653),(1441,16040476847),(1442,12148138134),(1443,1603411766250586148),(1444,9335183004320849477782),(1445,4169428079251954999304),(1446,1612349146651205670),(1448,76473155309316913847615648),(1449,1017928977191755954),(1450,11946737727),(1451,140749233717398),(1452,1612345298226176038),(1453,9445872497403912102053),(1454,16711950549),(1455,8855391997672062066729),(1456,153934379515921),(1457,391859898905952264),(1458,9445746372424016085151),(1459,14228299911),(1460,12752167047),(1461,4058747620860099018790),(1462,9335065929974743187604),(1463,139100905914530),(1464,1531292598487629877),(1465,138551150149807),(1466,1071984270167023814),(1467,11141374102),(1468,68725315903541),(1469,77380587570812985120686244),(1470,1135032458745126981),(1471,1720443782971244575),(1472,77380587534779238151790760),(1473,12617949332),(1474,136351925542928),(1475,1026909232437641232),(1476,563003286044246078),(1477,11946680470),(1478,14429864095),(1479,14429888671),(1480,136353871732766),(1481,23623114843),(1482,193520556793941),(1483,1153060605445120093),(1484,53332622876734),(1485,104465551450281),(1486,1153060607593251003),(1487,3800484193329906098217),(1488,8117540287063797440645),(1489,633900261816965561004399952032),(1490,1612350795918647366),(1491,1477236208819634217),(1492,210013029621791),(1493,14647975849154721423391),(1494,47834460315668),(1495,9445746396616225063007),(1496,1711436585461653564),(1497,138555311210687),(1498,193520556703775),(1499,1711436584052031547),(1500,210014908588079),(1501,307042983687519092713074475052),(1502,195720251220004),(1503,1612345296145506342),(1504,1135025313731870844),(1505,116010624778388),(1506,4169459615997507649616),(1507,436900846270316552),(1508,16980025492),(1509,981902380739747991),(1510,1603340847884836932),(1511,16980025508),(1512,1153060607593250995),(1513,25636462686),(1514,9445746396616225054880),(1515,990910129817288852),(1516,1153060609606778989),(1517,9187509969790390550692),(1518,108312969494662),(1519,1040435979474034838),(1520,193520556802079),(1521,123314344747334449559617602),(1522,1026940575633997924),(1523,20736819220),(1524,76170185763930494244798588),(1525,216195324518236168),(1526,210019539697758),(1527,210014103388219),(1528,76170591758970140204089492),(1529,472950222987739239763055648901),(1530,1085495069049110703),(1531,981902380337037398),(1532,140750106263727),(1533,140750106263711),(1534,9150584978438899777668),(1535,136353669718109),(1536,13208332681418425835527),(1537,29058318344),(1538,193520556818449),(1539,8781690634858913194150),(1540,1477236207812411397),(1541,9445818437715709124753),(1542,11140587543),(1543,210022760923230),(1544,138555108892765),(1545,9150670559477277343948),(1546,1130528863346401448),(1547,9298289542015040790696),(1548,1612349146651181143),(1549,1612349146651205719),(1550,9445872508951535780027),(1551,1134993975838253151),(1552,1026924081281597608),(1553,1153060607592603709),(1554,22542538801174),(1555,184668477859201032),(1556,53332018708511),(1557,9445872513900143411373),(1558,633901773896662832675353378978),(1559,563003286044246076),(1560,563003285909766175),(1561,851249055560073247),(1562,1026940575633998021),(1563,14942340134597927993410),(1564,14610298741271156064322),(1565,1121517267924459668),(1566,4612194984565821636688),(1567,216195324652470280),(1568,139104932864216),(1569,9335178533710866424028),(1570,9335065929974743072916),(1571,117110136406149),(1572,9445872513900143747292),(1573,1585335794821480533),(1574,132503634845858),(1575,3800466180030908203016),(1576,3579091739247999860758),(1577,860279894314836008),(1578,16980582616),(1579,139104932995288),(1580,13577312604388260708369),(1581,69521204589670402033369222),(1582,9445872508950931742893),(1583,1612350795918622799),(1584,4169459609949858037808),(1585,3726679202636424151060),(1586,37782510954696409709248534),(1587,8412530547011919970436),(1588,9335178527112722612397),(1589,8892375604550803300525),(1590,140754200436967),(1591,9187550532977523703905),(1592,1062977070912282788),(1593,140754200436965),(1594,1121526065091354820),(1595,972895731307823254),(1596,1121523316177813639),(1597,139104932995301),(1598,9445818464107209556049),(1599,1540282755446358035),(1600,9445854479155769032744),(1601,1477237308465479748),(1602,12751912999),(1603,7010564481112278597672),(1604,549492487162134590),(1605,1121527164602982497),(1606,140754200355045),(1607,139104932782293),(1608,6896653166713195934289671603503124),(1609,33249260510085932839911446),(1610,990910679573217349),(1612,508963388580560913),(1613,180327490813969),(1614,226504764604424),(1615,9445872506202488479932),(1616,32644723813297375276466196),(1617,972895731307823239),(1618,1603340847884836900),(1619,3579091739248268337174),(1620,1126026915805282482),(1621,270245118055989268),(1622,53332018757673),(1623,990910679573217413),(1624,53332018757654),(1625,18790916118),(1626,77380144848943670346776751),(1627,169337474687026),(1628,76473450434700800018350225),(1629,3726544073204777164820),(1630,70126147164355531113824388),(1632,2924853),(1633,1121518367436087431),(1634,1540287703248683030),(1635,633901773084934052880525361314),(1636,9335174021313602404500),(1637,972894631594926228),(1638,1724939137335443526),(1639,197367035363369),(1640,1153058409979633880),(1641,1153058409308528856),(1642,1121528813937500375),(1643,9335137996365948010660),(1644,70126147164364328817426564),(1645,972895731106242695),(1646,12080816263),(1647,18790662161),(1648,77380587633858427940462738),(1649,1153060609606779053),(1650,1603343596529541197),(1651,1139548159779504309),(1652,25692699239116721896177684),(1653,1153060608667254995),(1654,131951059804241),(1655,1135039063399170237),(1656,8389304373),(1657,495449291633590334),(1658,9445818463007429746864),(1659,1117020816129425449),(1660,75264118773202451481403598),(1661,999919528296767638),(1662,9335137994716412084412),(1663,72544367765507105959067817),(1664,97867676164243),(1665,126035018141776923609833493),(1666,2251609936497372893390938420232236),(1667,1008928926910234782),(1668,14161526934),(1669,9335065929974743187652),(1670,127005539770518),(1671,1008928925903593630),(1672,139104932995303),(1673,32040297616812779986280454),(1674,981901280825409620),(1675,126041880375618785197236244),(1676,1153058409375604949),(1677,563009333559541845),(1678,1860043277261791294),(1679,584377824689863841435209760933),(1680,61147003104704680988997221355635703874),(1681,108209708004950944006864902),(1682,127008962560169),(1683,563010433071169621),(1684,792726454291046533),(1685,436900846740611094),(1686,53332153114646),(1687,139104932864213),(1688,127006345150633),(1689,10367633169961428942868),(1690,4501514517374382620752),(1691,210014103625815),(1692,131957435777167),(1693,8560320698774942154901),(1694,1139547610493493461),(1695,68725181661206),(1696,8560329705974331129990),(1697,1657456062096048208),(1698,1540281106178916383),(1699,140754200436905),(1700,70126220951341720818466950),(1701,262472003526792244406432153644),(1702,508954592018030600),(1703,16712081639),(1704,1130524467044843668),(1705,16712081577),(1706,77380587633869427217891501),(1707,1139547611097530584),(1708,136904567357609),(1709,69521056849064283098751108),(1710,484580037223544979833145699940831188074540),(1711,1612345298024448007),(1712,1071984270166507670),(1713,130857387729065),(1714,8412679160296561352741),(1715,13208332681419164262438),(1716,1085491217402445984),(1717,4169428086951623770150),(1718,139104932864215),(1719,1657386792662081584),(1720,1008926177124515936),(1721,262470492037476332790507159556),(1722,122060287959187),(1723,11363649242107862130708),(1724,1044931881915957381),(1725,1153060608667254963),(1727,8117526774614708363397),(1728,62129319977047),(1729,564568365803740094410720460841),(1730,188022327492639),(1731,1612345298024652847),(1732,10920927384338698674184),(1733,2150190453584401461496005454520324),(1734,262472608284849956897687650308),(1735,1035932379846656168),(1736,1720443784716410942),(1737,1072180899670762143335433281556),(1738,1261055727171174407),(1739,1531279404482338836),(1740,12148007062),(1741,423386198426509320),(1742,75264118741675602070536359),(1743,18777597050402363529304283675741339692),(1744,55531847458896),(1745,1860043276791988246),(1746,1328598175166021636),(1747,1135006621967024158),(1748,28790038548),(1749,270245117452124180),(1750,89471357796387604540751878),(1751,139102449475730),(1752,1333091880732491793),(1753,103374078441400680801665031),(1754,9335079445721897148584),(1755,13577884562641187070032),(1756,1153025970829262897),(1757,103373488145590323974946836),(1758,1531277205459083317),(1759,17614096576441723279861470218716069894),(1760,1044962122311188615),(1761,11946786966),(1762,227056332455986),(1763,118485651254114999571906566),(1765,8892371099300029391014),(1766,210013029638203),(1767,262474119626695511910847709250),(1769,1556643),(1770,1387137825308483604),(1771,1085497268072390852),(1772,981897982156111924),(1773,104464746012807),(1774,1085493419445690537),(1775,1153045212417196191),(1776,126035128804232467466305562),(1777,13577312605486631723077),(1778,1139534412125585567),(1779,1008905279020638229),(1780,12148039828),(1781,1603338098971279396),(1782,1080962874132307989),(1783,1026919677798555669),(1784,13134644792563807584292),(1785,153937466794015),(1786,125906699329705),(1787,4612122915425703084052),(1788,12819202210),(1789,13577312601638340788271),(1790,127005741097110),(1791,9187518997880366186646),(1792,1008905832266432608),(1793,12148039804),(1795,1008893737839919200),(1796,1720442135448633391),(1797,1139547601432666197),(1798,14094969864054763257903),(1799,1153060605579870368),(1800,92919672520806),(1801,70126110063690805182537894),(1802,1477231810236170308),(1803,136350113390724),(1804,9187519004480455909510),(1805,72544109506583723806933158),(1806,1589832798251384880),(1807,12147933332),(1808,1878091761571389541),(1809,136905372737705),(1810,75264155630635960069537942),(1811,99517145038996),(1812,9335178533710396661980),(1813,8560320698774942154884),(1815,797199263364472849),(1816,623994323909329235074583462020),(1817,233651590184968),(1818,140754200338601),(1819,4058747620859629395990),(1820,2150158273491163044394182490865668),(1821,1873552976028237894),(1822,896314193254432900),(1823,53332153114677),(1824,1134994527406293116),(1825,4169428079254102523912),(1826,30528513261094473681936404),(1827,136351455428740),(1828,187475121938485),(1829,1477219165248200709),(1830,1157564209098907735),(1831,3468379745755697676296),(1832,1139547060267884750),(1833,1117024113858846924),(1834,9335169517714511872204),(1835,6003873049170070558240544252821510),(1837,1585320401457348625),(1839,1153024870512427170),(1840,77380587593335379156344994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696131,get4 s2696131 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696131 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6e1418c230eb5 0x223a4bbc31f1941 0x38d42a38809087e 0x1eea21fc977110a) (w 0x195407680f50e0e 0x182c06a843e8e0f 0x19542b485650802 0x86c70588790e0e)) (q (w 0x10fe2dd81e88437 0x1c1e1318b5512cd 0xb7a4b3ca17021d 0x25de31e82fd0b26) (w 0xc02531c1570f51 0x24b40ea4aa596de 0x23ac575495b92b6 0x20403f4aeb92be))) (q (q (w 0x1bf4407407f826a 0x89e1138aee8103 0x2d825a7ce1b0a7d 0x26ec3d087050d32) (w 0x2eb43e088fb02a6 0x1bf2611c0db0802 0x2e8a37ec80f0436 0x2b525d1c4a908ea)) (q (w 0x3d43e04ad58966 0x11d45548ad917f6 0x325e5e78b81032a 0x209a650cdf9052d) (w 0x21fc72684011386 0x2f2265fc21b0cb6 0x385c4594d7d818e 0x38fc4134dc985c6)))) (q (q (q (w 0x37e45c283009ba3 0x190c31f85970c42 0x2b64445806d08ea 0x36c3f985051c9e) (w 0x2d843d04505904e 0x134434c814f0136 0x127420f87690e0a 0xb8c4fa8475092a)) (q (w 0x141407680f50f82 0x1fcc2008dd110fe 0x86c4138c2301b6 0x2b663ef8df88a0b) (w 0x384a5c2c2e31ba5 0x285c1414e05834a 0x19f410889ac9c17 0x1a0626886809c27))) (q (q (w 0x1fcc0b18e5513e9 0xc6c2358dbe82c7 0x33a4187844111d2 0x1b3413188c912b2) (w 0x6bc4d6829f0d8a 0x100415a8b6f0422 0x22543f9884b113a 0x21fc3408162861f)) (q (w 0x3dc078830f1ba2 0x105c2318e4f01da 0x1f041718c230872 0x209c06d807316c6) (w 0x3b46dd41638436 0x1bec34086991192 0x23a43b487f50e0a 0x11d424a849d079a))))) (q (q (q (q (w 0x12cc43f84f909fa 0x105c23184010952 0xc3e5b187c10872 0xad45b78e130e21) (w 0x3dc19f85050882 0xb8c1878e4f02c6 0x1cc6118b630f82 0x1fcc425889d0802)) (q (w 0x1bf410d882701b6 0x31320b1ccbf0436 0x8dc5f5430f983a 0xb340c68df905fa) (w 0x2f3c0b780730fe6 0x212456a8c9688d7 0x9a406a8a2f08d6 0x1fcc0b182cd036a))) (q (q (w 0x11ae10d80810436 0x37243e080f51c9d 0x1cc1348d7d145e 0x11ac7268081059a) (w 0x7a2040c1630436 0x2fd432181638b26 0x86e31f85f90c42 0x147a235c7331949)) (q (w 0x202a27ec91703fa 0x582282c26704ca 0x17e428e851f072e 0x15442c58651163e) (w 0x1a062a28c7082c3 0x2d8237ec4d109e9 0x18408847f58d22 0x168c645881c9017)))) (q (q (q (w 0x2d8e0398bc695ab 0x26b20d1cda50345 0x2d8a611c6911292 0x6bc1744b6387ba) (w 0x165c1018a4285d3 0x290e2598b628407 0x29322d3c5a71b3d 0xc3446e4a4d88b2)) (q (w 0x1b0e0f886c291bb 0x3512175c2eb128d 0x116c67c4947880e 0x29d60b58a7498e3) (w 0x25fa135ca5704d5 0x15941bc497f9bd2 0x325e32c8e6086f3 0x331a2d3c5670b4d))) (q (q (w 0xf446a64cbf8cb6 0x13e2a6804e87a3 0x30825d6c0d51759 0x9a456582871ab6) (w 0x2bb60cc8aec998f 0x18fc321862102c5 0x33a6688882482c7 0xa02235c46b0d95)) (q (w 0x17f414f4cc19982 0x2c962658b2499f3 0x349402783c11135 0x2674407404f9ac6) (w 0xa140c68b489137 0x161a5a4c269163e 0x1040484d458e92 0x2460b9827e8083)))))) (q (q (q (q (q (w 0x33426a6c2c91085 0x180414c4cd18ca2 0x141c68f86809ab7 0xa7c16a864c9a3f) (w 0x14fc2a086010b46 0x2604221833901da 0x367e25988c911d6 0x2e764cb8b9d03d1)) (q (w 0x297a6d2c5f90c7d 0x36ee0398a5f82ea 0x36fe40188751036 0x5d44a488bf0eb5) (w 0x1d6c348889a8eb7 0x238e471810c9b93 0x99c0788be704fd 0x102407888e297cf))) (q (q (w 0x230e461810c91c7 0x200a68bc9491a2d 0x374640787ff1a7a 0x1dca6f4c75b13d5) (w 0x347c67e4e138c3e 0x138a68fc5450b16 0x84c3614e1b9c3a 0x9fc372881504ca)) (q (w 0x345c3598a350e4e 0x1a4434a86991292 0x5d4039811317d6 0x290c31388890d87) (w 0x20545218824902b 0x217a40aca3f0a96 0x37a2521c87d1a5e 0x1f543eb4e1d80e6)))) (q (q (q (w 0x5d40398beb16be 0x395a716c85710aa 0x1a5446486b31b66 0x44c2fa82650d1e) (w 0x21e40ba80731b7e 0x2047168d2f10ea 0x206a6d9c0811486 0x36cc716c8171a5e)) (q (w 0x149c40a8a3f0a96 0x22bc08648158102 0x12d407a8db389c6 0x1bc555878c9c7f) (w 0x1f1c71f8bc70f52 0x200c1ee843913b2 0x19546888d2f101a 0x28fa727c0810ffe))) (q (q (w 0x205672788150a8e 0x304a361c6270d85 0x13f42f1874f0652 0x15142c584650a3a) (w 0x1b0c44544fd8a0e 0x218421c88a509fa 0x136440788270102 0x12cc5b1880e89fb)) (q (w 0x39345b144fd89fa 0x13f432c88a5101e 0xcc21b44fd902a 0x347c6e4888a8d87) (w 0x218424d880f104e 0x222a609c65b0102 0x92c4a04d1f8eb6 0x15d45bd424b8602))))) (q (q (q (q (w 0x2fac2e8831902de 0x1cc12183e11242 0x1fcc3eb887e9243 0x1d6451a89210f42) (w 0x196c3488d1f0d2a 0x204430887f0936 0x209c60988a51136 0x205427e887f101e)) (q (w 0x205604c8b6e89fb 0x34121e9c66f07a5 0x6bc0f4489b875e 0x134404d814e96f7) (w 0xbfc32783048137 0x149c7088e248c9f 0x1643b64c138356 0x65a682c54f1c32))) (q (q (w 0x37260e78d79040e 0x1da2708c3dd1c7d 0x7a270cc497093e 0x168c49142238446) (w 0x1c6c2a088c911d6 0x12cc33d84e30672 0x35260d58d489c4b 0x1a5271fc3d70b91)) (q (w 0x195436a4e339c66 0xac5ee81cc9c9f 0x24b469484650866 0x3ec70b860304de) (w 0x24941718b77052e 0x17a2492c7f30356 0x229272ac25b192e 0x38941e68e5507ba)))) (q (q (q (w 0x395672787f30356 0x381403a85071a91 0x2dbc17b815b12b6 0x20d472a82cf058e) (w 0x249443f87f30356 0x10e40408e4f10c2 0x22941ee8e249a93 0x21fc0d58d490cb2)) (q (w 0x251c02b4d499c9e 0x7340b785130af2 0x1a41aa87a104b2 0x2324085805f00de) (w 0x1c6c19d8699117e 0x138c33d87270e3a 0x1524452888b07ba 0x12d407a8d490a9a))) (q (q (w 0x10e443f89250f82 0x2184425889d0356 0x2dba1aac0811c9e 0x96c02782cf1c0a) (w 0x13e32d849b0436 0x36942fe8cff0a79 0x391a10dc1ab0c7e 0x255414b8d790096)) (q (w 0x2dbc17682f712b6 0x6ac027821b058e 0x1fcc32d88350936 0xc8c02b404f9c9e) (w 0x251c2218b2f19ca 0x1a5445f88c9146a 0x42c1e886910d1e 0x1524452888b00de))))))) (q (q (q (q (q (q (w 0x3d4262804f0a9a 0x37943eb87c10f42 0x212c3f9886106aa 0x20421c8e4f113a) (w 0x23641fb404f89fa 0x191c16a85a30a82 0x12cc6cf85ed117a 0x1db210dc8eb1192)) (q (w 0x38fa1aac3170626 0xfde69b83670af2 0x13f615b82bd0d7d 0x5f43f88323127d) (w 0x101c67286ec82fb 0xec42a0c4430f9a 0x29d22bcc8c90966 0x99413e47f1970a))) (q (q (w 0x150c3008296924b 0x22f419c85a305aa 0x23ac22184471246 0x2c14220493f9192) (w 0x256e32688bd0b46 0x248651a87591241 0x17f43098c0f0d25 0x23244758bed0bf2)) (q (w 0x176c46c46938c26 0x4c1884a759af6 0xcbc194837b001e 0x2e1649f868e960b) (w 0x30d400983150869 0x2fb61bd800f0012 0xd7c1ae831d1c71 0xc2c1868440981f)))) (q (q (q (w 0x1f341d7874c8617 0xa72186c4471246 0xd0446243af80b2 0x19946e3444180c6) (w 0x30d636c83268e9b 0x202a67fc0d3009d 0x3dc220480b81ee 0x1a4e0d786928883)) (q (w 0x248c221821f1179 0x33fc413430d861a 0x117c669877e917b 0x23ac186477f8ca6) (w 0x33443bf430d9192 0x2b54491477f88be 0x12cc40988210af2 0x2a62409c8eb1192))) (q (q (w 0xa743c781990486 0x1fe432a82e31556 0x3b407a8c130f56 0x1c6c35b88bf1026) (w 0xf7427187270e3a 0x34425987cb0872 0x20440b877f1036 0x13c45e8ce9018e)) (q (w 0x101c221404f99fe 0x90c0e0477f897a 0x1d94063883c9027 0x2a14141483d8eb6) (w 0x37e439547658eca 0x2a164be8282917b 0x2dbc31c82f71969 0x17a42c98df895ab))))) (q (q (q (q (w 0x31f426e4cd385fa 0x9f263ec4750c72 0x1a3c4a488c911ca 0x34c674ccb30d22) (w 0x2bb411a4cff81ea 0x2b5463e83bd0e36 0x31345b78e190b72 0x239a56ac7f3058e)) (q (w 0x8d46948d790ba6 0x255456a81451c2e 0x2dbc1718835034a 0x174e3f982c7189a) (w 0x34c0398c230225 0x212c0698ce901ee 0x2dbc10882b5113a 0x174e2e9880f0fe6))) (q (q (w 0x2d8434c87271cb5 0x2b560698475101e 0x303a3fac75b0fe9 0x1374191833b08f6) (w 0x1c41ef8ab906ba 0x1a5434c8a350e4e 0x2bb63ad86909573 0x302c3d08ad50fe9)) (q (w 0x34c259880f05c6 0x2b5612d82fc8feb 0x31746d28dcb1739 0x6041424c0f859a) (w 0x10b621685229847 0x25dc16f85fd1845 0x31f6166825b15aa 0x33a6554830f0329)))) (q (q (q (w 0x334a694c06f0f41 0x63470c83eb0aba 0x97c17e8df918ba 0x149c5e78b3702b6) (w 0x179262ec2cd0fe6 0x38642c983eb0b6a 0x2b8c17e8c0f1bf2 0x56c426825f0362)) (q (w 0x9a459b80e101c6 0x136462e88951792 0x33a2607c2cd0fe6 0x2f3c1348bfb145e) (w 0x10d262ec2cd18fa 0x24007831501ca 0x1654582837b0026 0x32cc50b8d7686f7))) (q (q (w 0x2a6c4034c7d81a6 0x32cc3478d111192 0x2602669c7a901ea 0x3b448649818bea) (w 0x33a614b82990332 0x1a3c63e88c911c9 0x35da63ecdf301ea 0x1a3c4a488c91302)) (q (w 0xcfc03981130d22 0x231c3db498181a6 0x1ee269bccd31302 0x220a63ecd1118fa) (w 0x334c69b8c7d1a22 0x31f663d843913fe 0xcfc669ce330225 0x1e34403806f07be)))))) (q (q (q (q (q (w 0x1f1c0698aab1a22 0x38ca4c0c9811a6f 0x1cc1ef8b61067e 0x1f840698aab0f32) (w 0x9123cccd371302 0x12cc55c42458426 0x1e6c41d888f0226 0x1fc45558d1100e6)) (q (w 0x5d421c80d317ce 0x1f8459a860a8fc3 0x31ec63e8d370f32 0x2d6436386e48f33) (w 0x1f8670581128d8f 0x18f247fc8ff06b9 0x2c740ad498195ba 0x25dc61685930bb6))) (q (q (w 0xa342fe8a710c7a 0x313421582fd050e 0x21246a68b810c16 0x31ec1668a570c1a) (w 0xa342fe898092ef 0x2e0424f842b050e 0x26f24c0c60d059a 0x17ec2ba84350632)) (q (w 0x17cc5a38c4294af 0x126c41e87550bf6 0x18fa41ec175117e 0x20f415a8c9f14ae) (w 0x22fc24d875b018e 0x306c4fc89d4907b 0x295e2628cfe93f3 0x32d255cc3c50bc9)))) (q (q (q (w 0x2b761638b6f189a 0x65241ec9491079 0xb341348bcf145e 0x5dc1918510963b) (w 0x58e5b7816282ef 0x257c2238b0916b1 0x35c2288c33f1192 0xa125f3c497093e)) (q (w 0x5ae0b3816b059a 0x2a6a2ebc5d709f5 0x16445f64c2d9192 0x1d6a473c74f11ce) (w 0x1a6452d4bed81a6 0x31f605c80e49887 0xb34611859d193d 0x167624d87730bfa))) (q (q (w 0x308e68f8db5104d 0x32d603980d31bd1 0x1a140474d119006 0x1a162fd8d0a811f) (w 0xf9c18c88cb09e9 0x33244738c4507fe 0x1bf2465c45f0936 0xffc45546fd87ce)) (q (w 0xc6427a8d0b0952 0x28d44ea835b079a 0x44c34786951192 0xcfc03988cb018e) (w 0x117c24d8609166a 0x14543424609900a 0x145624d8c9f0c7e 0x2c141bd8ceb1a15))))) (q (q (q (q (w 0x145469e46858936 0x13146cd451588be 0x2cd65e5860491cf 0x207a5e5c273009d) (w 0x12242724c45809e 0xb345c04cc987aa 0x137c16a89ae99d7 0x280e19f8a02935f)) (q (w 0x1f3a5ecc61317b1 0xed23e7cab30bda 0xa5a1dac73d0bda 0xc8c4c8473d8362) (w 0x19c436406b80d6 0x191c10f85b280cf 0xffc64a835a8b67 0x148a323c8ab067e))) (q (q (w 0x3740be418f831e 0x5f619d854081bb 0x15062b285671b6d 0xd741ac801d064d) (w 0x35c065866e9323 0x1f3e47587ce992b 0xb3456c865915a9 0x2b660c48bce95ab)) (q (w 0xe3e1c9838f0a39 0x13ea68fc4a90769 0x3fc14f4d3782aa 0x2dbc1768b9a9a93) (w 0x5ac3e54b9b8c06 0x30260348c089b37 0x36c2204c40918fd 0x5f42234c7f8486)))) (q (q (q (w 0x2d6e5ad8b9c82fb 0x2d6a5cec49b1b69 0x29843364b5b932e 0x6c46a447e78fce) (w 0x2bce0d58af294c3 0x22544528e4d0769 0x156a6a4c6550cb2 0x203c3ccc60b0f32)) (q (w 0x1fd26cfcd491006 0xed43e088a50ba6 0x222c23284b3118e 0x367c6a487990872) (w 0x144425e878a8ba7 0x1a3c1318265117e 0x296c6df8beb0d22 0x34445f383a501a6))) (q (q (w 0x5d403986c7033a 0x174c41988750a06 0x21da2e9cd9f1a92 0x35242e988950f32) (w 0xf7c259898e8ba7 0x231c3d58aab0f1e 0x1f2c3fc879100e6 0x35242e9881f1036)) (q (w 0x1841a388c48ba7 0x11ec4db478b81ee 0x3444368367080e 0x1e66697880e8f1f) (w 0x1b7c39d824d13f1 0x222c2ae883d02c6 0x195c19f849b0fe6 0x20f406389ea8feb)))))))) (q (q (q (q (q (q (q (w 0x1cc32b86091196 0x18262e987990fea 0x1cea32bc4d91ba1 0x229424d837517da) (w 0x20432b8d191116 0x174c304855b1a92 0x182469788948c13 0x2ebc32346098ba6)) (q (w 0x37644648a3507da 0x44c37e868f0d2a 0x232c47380c70f56 0x34f42ad874f00e6) (w 0x1fe43c8865308be 0x126c3048827103e 0x95c58e45d38ba6 0x263c1e683df0f42))) (q (q (w 0x203c2ae80730966 0x25dc2e9833f10fe 0x252c45242578ba6 0x182c19f887f101e) (w 0x95e6a482570ab6 0x182a2aec9771129 0x22542e9855d0ab6 0x174c5ce8d4904ae)) (q (w 0x303a2aec04f04af 0x15762ae87f318ba 0xf740398d7d178d 0x13c259880f114a) (w 0x157643f82570aba 0x3b44b182d51165 0x2324475857900ae 0xc8c38e871b117e)))) (q (q (q (w 0x26341e884e3063a 0x227442584b300e6 0x22941ee880f1116 0x196412b804f10fe) (w 0x2604027455d8aba 0x19444bb804e8ba7 0x182432a85d28c13 0x34bc2aec2570aba)) (q (w 0x95c6da804e8ba7 0x4ba2aec55d0936 0xf742a0412f863e 0x17d44a846099132) (w 0x191e0ba831f1666 0x2d02329c05b0539 0x3424228465781c6 0x53c40a8c0a8dfb))) (q (q (w 0x16d45ba479185c6 0x21ac564889c8f33 0x3f408286f08feb 0x20f6242885a902b) (w 0xb543dd81030531 0x15ac5e986490976 0x15546ce48cb8ace 0x29545a2829b1616)) (q (w 0x370a4a5c26908b6 0x2d144cb8a11031a 0x2f3a3f4c2690fd2 0x1fa63f488150322) (w 0x1f4442d831f1961 0x254613480ed102a 0x2d344b1cabb1195 0x343414d888f0332))))) (q (q (q (q (w 0x114404895112ef 0x9a42b387e9110a 0x25da3f4c86b10f2 0x346c42d49518ace) (w 0x20543dd87d10976 0x11440489510206 0x9a44358565110a 0x102c1978d7e8fa3)) (q (w 0x346c469885b08ea 0x40c40a87bb0976 0x288a40ac56b0aca 0x216c06388eb0906) (w 0x15944a58e1f1196 0x1f4440a889d04d2 0x21ac43c87e91142 0x32bc23a87468fa3))) (q (q (w 0x113c37880ed0952 0x116c5668ca308a6 0x11d421246f18816 0x22641a9891107fa) (w 0x2d8c5e388a10d22 0x1cc2b28d1b0226 0x202406d8647110a 0x1d1e44e85691042)) (q (w 0x40c22b86031715 0x1d1c25484bb0f76 0x202403986f110b6 0x20f44894747913a) (w 0x115c22984a908b6 0x15ac0818b8b0c06 0xf7469a47e98ace 0x393c40ac899111e)))) (q (q (q (w 0x216c68d88a11072 0x1594301845308b6 0x2dac447483d8ad6 0xa6c68682d50332) (w 0x15a42b3883d0532 0x20f63f487bb0976 0x15ac2a785571029 0x22641ee8db2902b)) (q (w 0x36c68d88a11072 0x3b440a8a5510b6 0x1fa43dd84bb107a 0x227441085650e8e) (w 0x262c50a88848e8f 0x138c447871f1a4a 0x20e444c83dd1a6a 0x295442d8d1b1142))) (q (q (w 0x1fa62b58565102a 0x180c44789630a61 0x259422b81990356 0x12a425d87bb0206) (w 0x1fa63f485690ace 0x137c450847507f9 0x228226fc5651a36 0x107c23a848307fa)) (q (w 0x1eec081845707fe 0x226426f84a90976 0x244451a87271436 0x44c34886950d32) (w 0x216c06d8647110a 0x1fa440480730de2 0x227441085690e8e 0xa3c298888e89bf)))))) (q (q (q (q (q (w 0x257c171829d0332 0x159c2b284831446 0x14c606d83390ad2 0xad4378c985083d) (w 0x5844a4891108ea 0x44c442869107fa 0x20e440480730c8e 0x208442d80db0ad2)) (q (w 0xff63ac8d2082c3 0xd8c4e28a0f0e42 0x20fc2b3836506c2 0x584242889907ba) (w 0x1f1442d85311142 0x12a425d87bb0206 0x2f4a1b0c3391042 0x15942534363999a))) (q (q (w 0x159c1b143658ad6 0x116c66843638ad2 0x282c304416182c2 0x58444c83dd09c6) (w 0xd944508363111e 0x227426f833906c2 0xb944b08bbc82c3 0x4321b0c56702ea)) (q (w 0x341c657436381b6 0x21e43e8816086cb 0x346a0b0c86b0fea 0x12cc53444df8aee) (w 0x306c0bd85a68a63 0x1c3445f873f194a 0x17b430b84450e12 0xcfc2bb862f0c32)))) (q (q (q (w 0x15a63b7872d1382 0x16d42268ae314b1 0x15ae29e853f0536 0x2c045b282c51899) (w 0x25345b846099676 0xaac092461781be 0xfe230cc143017e 0x21841b683730e9e)) (q (w 0x25a40a18cfa8e8f 0x13d43a3808110e2 0x50e24a84f902aa 0xdcc1fc85db1aad) (w 0x187c0a1863b06da 0x125427c815509ea 0x7960f281248287 0x190c16e85df05f9))) (q (q (w 0x33ec05f8619024a 0x13e40a184f512d2 0xc7c50445db892a 0x176c3ca886700de) (w 0x187c71483f301aa 0x20424a84f5079a 0x176c0ac83f88bb7 0x13e427a836d06e6)) (q (w 0xaac46f45db892a 0x187c2068b6d08e6 0x31044304473892a 0x125430f863f08e6) (w 0x4c20a1c5db0286 0x190a098c28303ea 0x440f24473859e 0x176e30f8ce083cb))))) (q (q (q (q (w 0x177e6fc8bdf03d1 0x30c22b834f19c6 0x176c00580bf0246 0x12541b9815703ca) (w 0x1324208861f12d2 0x164c23941e58cb6 0x115c1a785df0c33 0x2c05f81230186)) (q (w 0xdb41b983f90bb6 0x177c1a740bf8822 0xdcc00581230186 0x49415589f48187) (w 0x11346aa8df90186 0x2fc65c861f06da 0x196c4b4814309f6 0x338205fc4c9092a))) (q (q (w 0x187c05f845701fa 0x132424a841112d2 0x94c55240bf8cb6 0x29d414f40998132) (w 0x2641fc805311ae 0x53c22b8055069e 0xdcc09082e30206 0x25a405f841106da)) (q (w 0x132424a865b09f6 0x13240a1845d0fe6 0x18fa029c1e50cb6 0x20440c40559736) (w 0x145c0cb4099902e 0x177205fc1d5039a 0xa5c08480c384c6 0x48645e81af01da)))) (q (q (q (w 0x20040cc8243152d 0x31242aa829710de 0x1e9413e886704c6 0xbb408986911292) (w 0x182c31f8853056a 0x34c03788711a5e 0x12541d988190f2a 0x56432d861f00a6)) (q (w 0x49603787928247 0x50e3e08d2f0f61 0x33fc0f2ce2d104d 0x18fc15a8143098a) (w 0x187c24a83b309b2 0x48c04081570cb6 0x2c3406181128247 0x1cc15a8b6f01aa))) (q (q (w 0x21c4697863f10a6 0x1f6440c88351002 0x196c30f84950766 0x2d2a061c12300a6) (w 0x1e4c5218b5f00e6 0x218442c87d7162a 0x50e04084d90faa 0x1e8445282371695)) (q (w 0x37e43eb8b150606 0x34bc3f9889500e6 0x390a1a7c65b0286 0x48c1a743f99396) (w 0xecc027863f059e 0x30c32d861f092a 0x1fcc41a880e869f 0x1fc441a87fe8bb7))))))) (q (q (q (q (q (q (w 0x196c2ed8c4108be 0x48c029834f0bb7 0x2122029c0c30102 0x2d4430540c3906a) (w 0x95c32d883510c2 0x20d4091c0c3009e 0x50c3ff42578cb6 0x13c32d88350287)) (q (w 0x6346fc82fe869f 0xfe22eecbcf059a 0x13ec3e083cd077a 0xed403984a9098a) (w 0x2f5422f8895114a 0x18ec167837b1bf2 0x126c2ed8c490c7e 0x95c2ee804f069e))) (q (q (w 0x95e32d843900a6 0x196c2fe8b0d16dd 0xc0471787a0869f 0x22544528df90496) (w 0x190c28a8cfd0b2e 0x1774027849b069e 0x177402781430cb6 0x48c12b865b106a)) (q (w 0x1fca091c65b106a 0x2d6a0a1c7d51a5e 0x13c6738bcf0d26 0x2314347833f112a) (w 0x126c32d806f19be 0x131407a81590f42 0x48c69784d911f6 0x24b417e424b8286)))) (q (q (q (w 0x9a43ef8dc284af 0x32fc3068860869f 0x2f246d780b9069e 0xdee12581430cb6) (w 0x310408484f115d9 0x196c3ff886100da 0x1ec407a81590f26 0x794069885702ae)) (q (w 0x50c09184d906f6 0xf8472143bd8496 0x196c6a3812510be 0x21641de88610f26) (w 0x3d40ac837b009e 0x50c09181570f62 0x38d4430437b8496 0xef61bd824b0cb6))) (q (q (w 0x1a54278892110bd 0x21840848c4118f6 0x196c26c81e501a6 0xdec0ab87b101ea) (w 0x1e4c1de87ff00da 0x92c0a1812302b2 0x1a543598c7e83cb 0x5bc5a4810910be)) (q (w 0x2f3c16680c70172 0x1b40f28bc91b5e 0x3d41bd83bd0ffe 0x56412587b10f26) (w 0x196c0a1812302ae 0x50e4f682968247 0x37e417e830f04c2 0x9a4166865b031a))))) (q (q (q (q (w 0x189c70187d7179e 0x214c6ba8dae83cb 0x36d465f849b09ce 0x189c70181e50186) (w 0x327a061c1230cb6 0xb3c43085631652 0x196c55380fd1b86 0x58a125c271000a)) (q (w 0x3b4437819902ba 0x1abc0848c7f037e 0x1b4069875b0d22 0x219c6b2849b02bb) (w 0x206442988010f2a 0x30c091865b0496 0x2a9c430424b8fae 0x48c130c65b10a6))) (q (q (w 0x29340728b6c86f7 0x5721dec40b08b2 0x20043ca88671aca 0xdec24d83bd1032) (w 0x48c32d87d70496 0xef43ea415d8186 0x70a125c0110fb2 0x5d403986e50426)) (q (w 0x30c125815c87f3 0x1334342415d8246 0x102c22c8a4d17fa 0x14c697849b90e2) (w 0x30c0ae837b0cb6 0x2b6424d40c38246 0x30c09180530cb6 0x34bc438415d9a5e)))) (q (q (q (w 0xe5c2ce437b8246 0x189c70182cd15aa 0xe5c009449b8cb6 0x35d414c84cd05da) (w 0x20d41de827101fa 0x11642b1849b0496 0x14c32d815d06f6 0x370a061c0c30246)) (q (w 0x9a43ef8daf01fa 0x48c061826082bb 0x31416e81288187 0x9c420980fd0532) (w 0x22545d288a48247 0x44c347895f1116 0x92c1038b268497 0x190c2cb8c970ab2))) (q (q (w 0x16c266845109e2 0x20d46b684eb0672 0x92a130c65b01aa 0xce42ac81d700be) (w 0x13c42cb8c9708aa 0x15431e84ef0306 0xbc413085fb0fd6 0xa646e1829b05da)) (q (w 0x35441a8d6d1a1a 0x14c32d8de50246 0xbb44aa8b6e80ab 0x13bc58d863e8497) (w 0x1542fe86030496 0x95a02ac65b106a 0x24b212bc26f0522 0x106a130c2fd0566)))))) (q (q (q (q (q (w 0xa4622786050a66 0x17c14883ff0a35 0x165c10381cf039a 0x9846fc82f1052a) (w 0x13bc31f847509e2 0x379409388350c7a 0x196c12b80ed00a6 0x60c012820e824f)) (q (w 0x13c431a844f0626 0x2cba012c5fb09ce 0x222c3d088a5063e 0x95e0858695146a) (w 0x165c10381cd00be 0xa54012864302c6 0x24b417e82e11bf2 0x1f5c6b681270c42))) (q (q (w 0x3b432d80d5106a 0x14c6f28123020a 0xf0411a402580aa 0x113c18980090786) (w 0x49e24e84e709e2 0x13d41db83930011 0x34a412b4261889e 0x133400485910b2a)) (q (w 0x1da2130cd6d04c2 0x35b4130837106d6 0x752130c12701aa 0x2fa148cd7900f2) (w 0x349412b40bf80f2 0xc7c5e641a7834e 0x106405b85cc84af 0x2b7c03f834308fa)))) (q (q (q (w 0x241f08b2f074a 0x222c2a98595114a 0x1e840d3889504ae 0x2fc425882711f6) (w 0x1a6c45f8a350522 0x42c348868f0d2a 0x15d4130844d1a52 0x69414b81271af6)) (q (w 0xbdc5b78b9b0422 0x9415a82cf05da 0x48c02a80ed020a 0x1f5c0ae80e901aa) (w 0x196c26c8de5106a 0x2043fa841700a6 0x35b43f98d6d0186 0x1561e085e4804b))) (q (q (w 0x15d436f88bf04ad 0x1bc18f8643165e 0x21bc433886909e2 0x351c71a8e4f0c1a) (w 0x1f5c3ca865b106a 0x20443880810fb2 0xd3a03fc0250186 0x2de5e48daf0172)) (q (w 0xa5c0cb82711489 0x69456188711c6a 0xbb417b8b6f0496 0x20d405b807f059e) (w 0x196c01287d91bca 0x960618081082e 0x846c58343177d 0x37544d6827d0506))))) (q (q (q (q (w 0x21a44a4896b12be 0x44c09086910d1e 0x37e440c80d50422 0xad416782cd16de) (w 0x1fe040882f0fb2 0xbfc14b84f117a1 0x2de32d82e113da 0xbf470784f11281)) (q (w 0x219a05bc0b70cb6 0x2fe321875b0b2e 0x8dc2e683e10119 0x101420183a510de) (w 0x107c5fb8b15060a 0x11d424e84f1084a 0x1e543fa80530cb6 0x14e04087d90fae))) (q (q (w 0x2fc2cb8db51031 0x14c400865b0c86 0x1a4434a89110d0e 0xb8c3d98df90226) (w 0x2004039807f016e 0x196c30687f5004a 0x14e06180810fb2 0x31c06d8bc91031)) (q (w 0x14c438407f8102 0x14e061808100fe 0x196c32185971845 0x1fe1708b6f1bf2) (w 0x222c5e78d17104d 0x2362ba8597040e 0x148c413816f13e1 0x17e418f888b03ca)))) (q (q (q (w 0x291c18c808d0c7a 0x2524488807f08ea 0x2a9c06a81130d22 0x14c01280c30cb6) (w 0x1b41708b6f1bf2 0x24dc11c819a80ff 0x9f415b831b0b9a 0x107c2fa84050806)) (q (w 0x252448886b31baa 0x44c52386910d2a 0x212c23a8e51074a 0x2502046c0db00da) (w 0x18fc17e85fd0286 0x67c40988a4816f 0xc644d688951082 0x1d6c445896b0242))) (q (q (w 0x30c04087f50cb6 0x1fc0298d6d1096 0x1a5435986911292 0x2fe108806d0226) (w 0x2dbc05f82cd104d 0x35405b82b5059e 0x14c6b680c30cb6 0x2aa417e40b780fe)) (q (w 0x209c16681e5163a 0x1fd432d80b7011a 0x1fc01280c30102 0x1f5c0298d6d0f42) (w 0x203c0298d6d0fe6 0x960298d6d004a 0x141c2a1816916f5 0x2fdc0408d1480ff))))))))) (q (q (q (q (q (q (q (q (w 0x12dc2d5864c811b 0x2fe2268350816f 0x30e08280fd0621 0x1e0a057c159015d) (w 0x16945408781036e 0x4862bb85031146 0x2992091c2cf05bd 0x312093c1911662)) (q (w 0x316209827101fa 0x5761898315089d 0x66e36087490b11 0x14820cfc65f166d) (w 0x29fc43141a78a8e 0x1cac1188d60836f 0x31320f2c1db035e 0x140c2b4423984de))) (q (q (w 0x98605c81068497 0x300a159c65f0c19 0x6da16ec78901ea 0x1364230889f0566) (w 0xb745bf41b78872 0xb7616a82e30f62 0x284461081fd05f9 0xb7414b81af0dfe)) (q (w 0x217c214881704d2 0x14c3308863157e 0x6d421c88570faa 0xb760db885500e6) (w 0x275465285a31631 0x28d43998c1b0386 0x1b14365895f0d66 0x34c160885f0506)))) (q (q (q (w 0xcfc03981750852 0x55c59e8ce885e3 0x156c165819f1bf2 0x205c134860b198e) (w 0x6d442b87d505e2 0x218c33082dd10b2 0x10e40db885500a6 0x3b4063897e80a7)) (q (w 0x218a0cfc1110226 0x69442c89971252 0xad43ea81990356 0xb745f9829685bb) (w 0x1f545658187134e 0xb7450842f184d2 0x1f544da829b0302 0x3ec37c42dd84d2))) (q (q (w 0xb7617882dd01fe 0x217c16e8ac301cd 0x389a178c4391c46 0xd3e02987ff0faa) (w 0xa6c42c81991219 0xbc21a8c2691bfa 0x13141a783510172 0x217c16e87b101ea)) (q (w 0x6dc42a88571c46 0x74a16ec0530ffe 0x324c0cc8b210aae 0x216419f8503121a) (w 0x974092811085e3 0x2154330860a824b 0xd9c45d866e84bb 0x1c3c5298cc519ca))))) (q (q (q (q (w 0x1d0425e868f0e5a 0xdd46498e37153e 0x9742ab885f1642 0x3b442d882b002e) (w 0x97642c833f0a06 0x2c84128855703a9 0x13141788c93032e 0x6a407f804b0f62)) (q (w 0x140c19f825d0df2 0x1ffc0db885710b2 0x94607682dd00a6 0x94412ec6610da9) (w 0x14c3ff81b710aa 0x1a4031866e84a3 0x331467283670222 0x1a3c396870f14a6))) (q (q (w 0x38dc54f8741097a 0x217c59083751926 0xcfc281885b1056 0x215471182f190b2) (w 0xd4626183f6869f 0x1e1460483b50cde 0x257c39f89d10ea6 0x217c59083750e82)) (q (w 0xd3c07880f71c46 0x9446ff8859067e 0x215c3ea885b1056 0x1ffc0db88550872) (w 0x3ec5c5425180a6 0x37242f1434f84e2 0x6642d1868f024a 0x324c288865d0aae)))) (q (q (q (w 0x3d426282f1121a 0x140c19f834f0f62 0x6dc42a88570a4e 0x9c416e80530ffe) (w 0x1ffc12e885904a2 0x14e0db885500a6 0x49632385f10f39 0x6de0b4816d0a7d)) (q (w 0x2bea128c5511979 0x5a42a1425d84b6 0x346a042dd82da 0x3852178c16d02d2) (w 0x59c28f434f870e 0xcf41ac437b82da 0x162c2914359874e 0x24da1cbc16d02ce))) (q (q (w 0x12a451643a7875a 0x36446068a9e875b 0x2a0a1dec8eb0b4a 0x1c621fbc16d02ce) (w 0x286c37944199b02 0x14f416e854f0672 0x19344a285a30fca 0x1c6c38f88eb1316)) (q (w 0xf740b6816909c6 0xb8c3d384bb05aa 0x3400387f31ba6 0x350c2a1416d8022) (w 0x49606d812485bb 0x115618d857d1171 0x1fc40b68ac90fb9 0xe461c884f882db)))))) (q (q (q (q (q (w 0x44006816d1099 0x124c27c416d800e 0x143224ec4c90937 0x139e2f8847512ba) (w 0xd52275c10308ad 0xd4c28644ef8a9e 0x1c642a7853a89e3 0xc5c32689450b46)) (q (w 0x115227ac16d0626 0x151c4264455891a 0x14ec11685be891b 0x18443d422d8a7e) (w 0x6fc13382650ec2 0x13e60ba8d771366 0xdc4116848d0ac1 0x170c18b816d0626))) (q (q (w 0x116c21945158356 0x9a437f82868a67 0x1be406d87290ac7 0xc5418880c70a66) (w 0x1b944bd81248ad3 0x195417e458980e6 0x210c14281fd0c4a 0x9a437f8c210c0a)) (q (w 0x15dc62a87128b23 0x1abc37c8d1708b6 0x164439486e50b12 0x1bcc28a80730ad2) (w 0xc540cc81af0356 0x123437a82d506ee 0x5b41898371045a 0xbba28ac5c3062e)))) (q (q (q (w 0x2f1a177c6610c0e 0xf7425d856981b6 0x2a9c50f8d710df2 0x1cc08187a705de) (w 0xdac1bb8315053a 0xc4c28a822d05aa 0x170c0b68371062e 0x8b424685610de6)) (q (w 0xc5c0b6831306e2 0x13bc42642ef8b86 0x360a177c16d05de 0x10e42a786f31592) (w 0xbbc579872889df 0x1ca4277856105aa 0x170c116848d05de 0xddc1b88313062e))) (q (q (w 0x2132177c16d06d6 0xf740f3448d9592 0x1e9c302861309df 0xc5418b8b8f04d2) (w 0x12346b882ef0e32 0x5b41bb836b06e2 0x115c08187a6891b 0x265228ac4a90976)) (q (w 0x162671a85550caa 0x1be42c8c07312d9 0x115c0ae80ed08b6 0x2f922cec3150626) (w 0x2e9c0c985c90ec6 0x6cc37c81db07ba 0x40c229829d08b6 0x1b743a9859d09aa))))) (q (q (q (q (w 0xc4c18883170d1e 0xdc45648d71062a 0x6d40b6837706d6 0x1cc2b4459d8e52) (w 0x116c37c856987ba 0x23ac451871318aa 0x1c642d282d50b3a 0x35c4246872905de)) (q (w 0xdac1b887691592 0x1dca246c16d06ee 0x184c32a8c8f0942 0x23ac4518ab30e26) (w 0x1234379858914ba 0x1c6418883170b86 0x1da45648d7105de 0x5b41bb836b06e2))) (q (q (w 0x1da45648d710a2a 0xddc1b883150626 0x1bd2177c16d06d6 0x168c3798c8b174e) (w 0x251432684f50e32 0x1c6c38f88eb1316 0x116c37c83dd09c6 0x1e9c26a84bb02ba)) (q (w 0x5b41b883770206 0x1be20aec4d905de 0x115c22d84a91732 0xc54189815d08a6) (w 0x35c20aec16d05de 0xddc1b8815d1592 0x10ba0aec16d06d6 0x57442642ef88b2)))) (q (q (q (w 0xc7c247842282bb 0x9cc07244238aee 0x13d660b8604891b 0x170c28ac54f0459) (w 0x5b41b88313062e 0x16762aa89948b13 0x5745fb85890831 0x5b41bb836b06e2)) (q (w 0x16245ae8d708b13 0x5745fb83d90df2 0x5b41bb836b06e2 0x7846c745db84e6) (w 0x18140f0cbb30c4a 0x177618b852704d2 0x1c641348b0b09e9 0xc5c22f8d0b0bba))) (q (q (w 0xddc18883150bb6 0x287421a44f582da 0x189c24584a5138a 0x15742a3822c894b) (w 0x177425287128bbb 0x1cc18983170b86 0xc4418a85db0de6 0x13d46b8815d17ee)) (q (w 0x5b41bb836b06e2 0x2fdc27a8d710832 0xddc1b5837102ba 0x176c0f0441982da) (w 0xddc0ae8419011a 0x9a4302837106d6 0x78618b816d062a 0x15d42bb8c7517c9))))))) (q (q (q (q (q (q (w 0x18942a38c14894b 0x9a430281e1045a 0xc5418983170b86 0x57420c808d0bb6) (w 0x5b41b8836b06ee 0x7862478572811b 0x1c4c0468b790e51 0xdc40ae8bf70102)) (q (w 0x10660b6837706d6 0x13d61ee812f1c75 0x18ba2edc5150e31 0x23343778ca504ea) (w 0x18541ba873b117e 0x2fdc38c85030aee 0x1ca41bb837102ba 0x189c2ce86f5011a))) (q (q (w 0xc5c0b6831106d6 0xdc418985150b86 0x9d62e1831702da 0x14566b8845f1a15) (w 0x1c4c02787191b02 0x2fdc18a831104ea 0xddc1b5837102ba 0x106437c808d02da)) (q (w 0x10f4160824a84eb 0xc1c1ba83b512be 0xdac1b8815d17ee 0x234394816d06ee) (w 0x167437a871304ea 0xc5c0b6831106d6 0xc5c2e185db0b86 0x92e0b683710626)))) (q (q (q (w 0xddc12585890a29 0xc541b583710622 0x92e20c86f902da 0x18c43bd8d930edd) (w 0x151c38c86150b4a 0xb043b58be5132a 0x342c23a80c70e26 0x170c22f842f0866)) (q (w 0x2fdc18a8311062e 0xddc1b5837102ba 0x1be4046872902da 0x23612586f30832) (w 0x11d421a80c716c5 0x1c4c30a84a511a2 0x1c6411685470aba 0xc5c2e18d810966))) (q (q (w 0x1be418a83130622 0x2fdc12586f30832 0x2346b883dd02ba 0x5b41bb836b06e2) (w 0x92e2d28c18811b 0x1582046c08d1099 0x9d62a1853b0356 0x59633183f302c9)) (q (w 0xc1e2f685eb15fd 0xaec1618e0d0d81 0x1066183862c862b 0x10ca21ec0cb0cc9) (w 0xa02219cccb0a32 0x185a252c6c91526 0x1b8c0e145158582 0xf5424384e48a33))))) (q (q (q (q (w 0x162601b86c28ac3 0x14722cec65f18e5 0xf3c33d45db8b1a 0x102c29945dd8962) (w 0xdc01985328bbf 0x9bc0f445338816 0x1b8c37245eb9b86 0x126427f460780e6)) (q (w 0x34c160828289ff 0x18d61bf83268c2f 0x1974308c5510c21 0x69e28381a68c9b) (w 0x351233dc0d51b51 0x12cc61746858d82 0x1b0e4578a668d27 0x8cc04f46c989c6))) (q (q (w 0x14342f885728467 0x15ce53687750e62 0x152e2a58b9f103d 0x1b8e4128d811889) (w 0x1b8a379c82918f6 0x26437985d31072 0x20a22e9c8290872 0x1b8e2e98819191e)) (q (w 0x20e450381e31049 0x1b8c40b86551c6a 0x2ba46b041e39052 0x29aa0f2c44d03ca) (w 0x1b8e0f187f900e6 0x1b8c5248c7b140d 0x2092371c0d51052 0x35424286e30ce6)))) (q (q (q (w 0x1b8e0f187f900e6 0x113c076833911fd 0x1bce205845b0f8a 0x12a4364882d131d) (w 0x1cc41283dd0de6 0x78c3fc845b0816 0x116c62b85d31032 0x174c40c86e3102e)) (q (w 0x333c29641e39052 0x35b404c45d38a06 0x78c40d8829082e 0x26469788168133) (w 0x26641481e31036 0x2af440b848f0a95 0x155c2a887f9103a 0xbfa0f1c6610132))) (q (q (w 0x205c0ab82e3084e 0xed42628abd0f56 0x20640f188250cc2 0x182c04c881f1592) (w 0x6641de41e38cc2 0xf0c3ae43bd8a5e 0x152e1a1835a884f 0x17862f0824d0b81)) (q (w 0x257c39884f105c9 0x13c6281876f0eea 0x207438d88eb1305 0x185424184df09b6) (w 0x2072371c3dd0132 0x23344758a6d1306 0x2cc379c71d0e36 0xd7a394c0990c2a)))))) (q (q (q (q (q (w 0x2e421a474780d2 0x1ca624587288e93 0x1bce04c86150de5 0x18423aec23905f9) (w 0x17842f446118cbe 0xb8c08186fc8bc3 0x12a425d87ab0dfb 0x122c37984e08ec7)) (q (w 0x1b8c40b44e18132 0x1d8c1ee84e08dc7 0x12cc39444e1904e 0x26427086f39032) (w 0xacc41244e1904e 0x209a270c82709c2 0xad434947299aa6 0x206404c82fd0916))) (q (q (w 0x8e441384e108b6 0x1544171881d19d2 0x207c463860b0f56 0x1fe432f87cb18da) (w 0x116c40c84b30e52 0x1fe211cc82709c2 0x16745038729195a 0x8e611c8817104e)) (q (w 0x266a120c2410ba1 0xa3c02d83730786 0x40c301829d08ae 0x12ec3d58b8d05c6) (w 0x138422d86e30952 0x1bcc4138239104a 0x209c11c88250132 0x16c564881a80b7)))) (q (q (q (w 0x18540f04239904e 0x206455e88170802 0x323440e85770472 0x16c40d866103c6) (w 0x31b441288270132 0x16c40d866103c6 0x2dbc187405b904e 0x16346eb41e1849a)) (q (w 0xf2411941e3960a 0x1a403186668467 0xd0c19e85cc8473 0x116c205844e861f) (w 0x78632c81e0867b 0xa4e301829308ad 0x343a0ddc16f0375 0x16cc32544e186d2))) (q (q (w 0x12dc1e784da8b67 0x36446e841c8ba3 0x10761a5845281b3 0xa6a068c0d10cdd) (w 0x58a371c27101fa 0x198c53b41638cb2 0x12a44c746f384be 0x1ca622984510672)) (q (w 0xc4a3b1c7db18e1 0xcf466187c50172 0x87c6e682da867b 0x1b4c30a864b1236) (w 0xcf461d46d38d72 0xcf6205845b195e 0x13da25cc3cf0971 0x26ea1cfc395073e))))) (q (q (q (q (w 0x19f406f879d930a 0x37e38e89110e4e 0x1eae45f88cd1449 0xcca3ddc2310b7d) (w 0x19c2018c0310736 0x22fc488831f0aee 0xe6e06b843c8667 0x88e15481ff0445)) (q (w 0x206221ec05310a5 0x2141d1467181a6 0x3cc33340858656 0x63471547cb81de) (w 0x8c414f47d18a0e 0xa1a3ebc1af15de 0x22ca3eec2690552 0x2f605e87dd0182))) (q (q (w 0x22ca060c0fd14b1 0xab41578b830172 0x9a428380bd0c0a 0xa2c07087d0817b) (w 0x7a40c6851f0416 0x141348507035e 0x34023e8c0bd0022 0xa2a3eec7d104d2)) (q (w 0x1f7e0c6851f0416 0x1f7c0f480c10fad 0x14fc29e83c10fba 0x2c00880bd0fa2) (w 0x2d0205ec2690a0e 0x2d4a060c1911a76 0xdcc14581e9082a 0x147c52c8d3b0b1e)))) (q (q (q (w 0x7a21e0c0030322 0x1f7c145859f0592 0x148428f8d3b065a 0x6c418981910782) (w 0x14f429d8aef02d2 0xf0605e82690a0e 0x141c0c68d3b0fbd 0x2b8c29f441584d2)) (q (w 0x163e13485070362 0x1f462ea860b1099 0xdc4188822d0a3a 0x2f4283858f0626) (w 0x9a428380c10782 0x175430587f28183 0x5b43f7851f0b1f 0x141c1e080c102ce))) (q (q (w 0x2c142ed800e8183 0xa7c1578605081a 0x9a429c8a5900b2 0x141c5fa8c6b03d2) (w 0xabe2da80c105e2 0xf060d881911099 0x10362908a650621 0x10342ea860b0781)) (q (w 0x2f4157853f0362 0x147406082f10a0e 0x14fc0d8840d17ba 0xbc405e8507055e) (w 0x64420642af8182 0x14f429d81b10626 0x30417880bd0a0e 0x14e604687148783)))))))) (q (q (q (q (q (q (w 0x2ba22eac40d0322 0x6c429f80590fae 0x2f413485070baa 0xabc1e080c105e2) (w 0x1f4429d40c18782 0x6445ee83130a3a 0x141c05e840d0baa 0xdec2c7853c855f)) (q (w 0xabc0b4816d0fde 0xd2c6e041698a0e 0xb242da859e855f 0xcb4145851f0012) (w 0x141c188803517ba 0x5743e887148593 0xb24290851d0322 0x6bc20a81e90c46))) (q (q (w 0x9a429f853b036e 0x3041578169017a 0x18dc2cf415d8a0e 0x7a430281af0b6e) (w 0xa2c00486230822 0x148428f8d3b065a 0x9a420a83130322 0x141c1578169017a)) (q (w 0x2f6060815d0692 0x1c0b383f719b1 0x3041578169017a 0x5b43f740bd8a0e) (w 0x1664044820e8183 0x1b8c71e86ff031a 0x9a41708df905d6 0xd467785228113)))) (q (q (q (w 0x38f40c88b41145e 0x30413485070dc6 0x22405e85350a8a 0xc4c0c88bcf052e) (w 0x304134834b0dc6 0xd605e85350a8a 0x2b8c14d82e3020d 0x28c2044c269052e)) (q (w 0xa5c14d8df90172 0x151406082690112 0xd601a80bd0a6a 0x1fa044c3c50f75) (w 0xb1437f807f9686 0x3041348b831462 0x57601a80bd0a8a 0x5a631283730b7d))) (q (q (w 0x5b66fc86ff1419 0x150c2a280c10462 0x2f401a85070362 0x6de0d88269052e) (w 0x3044598b4502d9 0x1fa107c0bd0a8a 0x28bc16286ff0596 0x6dc10780b90a72)) (q (w 0x1514060826902ba 0x2ce201ac035017a 0x40c3d4407f820a 0x1ffc0408800817b) (w 0x6de582851c82bb 0x83e3ff89931021 0xa2e430808110e1 0x1092162c59b08e5))))) (q (q (q (q (w 0x87c48d40d981b2 0x12643b442c9916a 0xe5c06042f18926 0x97612e80c08627) (w 0x255205fc059017d 0x55404d432d85c2 0x5560b58ad48137 0x49a0b3c16716b5)) (q (w 0x15143cc412781c6 0x5b6170816c82d7 0x2b720cdc5650335 0x198c304434b8cb2) (w 0xe5e19d85dc86f7 0x5f21e0c30b0f99 0x2f4c369417d8616 0x2a4112809e8617))) (q (q (w 0x37e469840a98162 0xfde0048538844b 0x10366e28dcf0ddd 0x1202208c4b312f1) (w 0x3f4495441587aa 0xb0447a44738016 0x133c1c88ae08903 0x163e0cd85c88723)) (q (w 0x7a22cdc5ff0a41 0x16d6300826f1bba 0x16de1ae863506b5 0x152a24dc4cb0935) (w 0xd6437688dd0472 0x3312265c403080a 0x1f0a2a5c401120a 0x23dc30545d59716)))) (q (q (q (w 0xd422eec4d90bb7 0x1e1460483b510da 0x257c39f89d10ea6 0x22841ba85a50e82) (w 0x229c19f888d109e 0x153c2aa8557112e 0xd4643988110bba 0xf6448880db1921)) (q (w 0x100466287090492 0x225c12486d48bbb 0xd4443188110bba 0x23dc306424990e6) (w 0x1364124845f06a3 0x136447b8aa68493 0x3d46d342498492 0x1c1434c810f01da))) (q (q (w 0x1cc44680d51b2e 0x218c22e88730492 0x25fa2eec09908be 0xa6c3e181b316ce) (w 0x9a407680f5168a 0x1a3c4774609806a 0x225c3048cc51192 0x6d404c85dd006a)) (q (w 0x21cc200824900e6 0x177622f886308ba 0x100466288e10b21 0x11b41d485cc8c13) (w 0x28d421088ab13aa 0x1a3c34a89111192 0xea619f84010d22 0x11b62008a3b1405)))))) (q (q (q (q (q (w 0x3c407b83a90225 0x1cc45088970c12 0x36c22e88730492 0x176a1d4c45f10c6) (w 0x177426c83a90a8e 0x22345be8e448753 0x10042ee80db0752 0x117422f887310c6)) (q (w 0x17cc52742498492 0x5d409286470e0a 0xd421d4c0db024b 0x8b2124c4d90492) (w 0x3d42ea422d94b2 0x6ac2b5435181da 0x175612488a88ad7 0xd442ea8d2b1101))) (q (q (w 0x12cc454809904d2 0x10044e185d51102 0x2662ea88810966 0x28422eacd81112d) (w 0x10142e645db95b6 0x1776212841f0806 0x218a311c2690535 0x32fc4394635890a)) (q (w 0xea440c850b0fb2 0x18de0da841708c2 0xc7c31b848f148d 0x123c212463780e6) (w 0x219462088708c8f 0x21cc06a8637008a 0x18de1d488190a16 0x29ac31b831f0c8d)))) (q (q (q (w 0x22c231bc0d500e6 0x19c089464780e6 0x6742954067821a 0xcac21b45a98b52) (w 0x10de32e8aa68657 0x4be4e2812f0e39 0x1b4e1e7833b131d 0x1b5616a848b1911)) (q (w 0x332377cbab0dd9 0x8e4089811101e6 0x12e425783670dda 0x18b2066c477082a) (w 0xe0e24384db0706 0x157a20ac0f5088d 0x12e628e85230316 0x131e26084c70ddd))) (q (q (w 0x66a120c57f0481 0x210c626419b83e2 0x136e12d82cd03c2 0x16a377c9331701) (w 0xb3402d47158dfe 0x18de31b88528f33 0x229a3e6c0e117d1 0x319c3e8c59d1b02)) (q (w 0x220421c82691586 0x33a23ebc7cd0492 0x92444082690966 0x1f5c7208657111a) (w 0x2c5c5a281ad112e 0x6b6454826905c2 0x225c259890d1119 0x1f345b481b102da))))) (q (w 0x1fdc0cc81ad0ac6 0x924440826906a2 0xf8c67941ad9152 0x229c05385a50f46) (w 0x924440865f05ea 0xa785aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25994340227052891329839108),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9335182999372845826198),(17,128450877253388956818538501),(18,2072801),(24,14228693133),(26,15504023733),(31,10551960982613777399815),(32,9961593119610983661583),(34,1026920227353051177),(39,139103724535895),(41,1121521665768611924),(42,77380144848943670346965168),(43,6936846556150277352341345514569732),(45,1474612),(50,1477228511097069575),(51,15090697708023262289940),(53,12101573074643205824517),(63,127008022872199),(64,16979255381),(65,14315015698960621871108),(66,71334740884036637108084869),(68,131957436178623),(70,80273342496881),(71,14610172612438741082118),(72,11363433067675876753413),(76,138546787311701),(77,8301967182756440096913),(83,349852148927384902892594086129473732534366),(84,515045321926098099812703469702),(87,8301971678658546483336),(89,1585329197751697495),(91,1720437186572705854),(94,968366288995155998),(95,126458401448087),(96,1966243),(97,968382232652865668),(98,118207835963539),(102,106395802780203537243062303),(103,1035946675980648595),(104,1842008532887683078),(108,841831266642862133021472489478),(110,1603450798913003525),(111,1589824000480477237),(116,14228553877),(117,1026939476591943827),(124,131957436063918),(144,4612194981816908365865),(145,1139515721770090655),(146,454910295165706260),(147,1044961021927006341),(149,14631198875),(150,86441664509200697687007254),(151,4612194980717128286293),(152,93097766131205431198171156),(159,4237626170582651432904893260144566382616428548),(161,1153025970829410479),(170,139104395632809),(174,1139528367697362984),(175,4612122914324513988628),(176,876630),(177,1139543211641258146),(178,1085491220020134033),(179,9445872497403442348197),(180,9298289548613519884462),(181,1085494519158923462),(182,125906900656290),(187,1603336999258103813),(190,7221384604042931439805398318759940),(191,10773348923201055662084),(199,8707894651363544899717),(201,810742502202318980),(202,1026915284316102788),(203,1026919682631049348),(205,37480722248663321169764398),(207,153943775895560),(208,32038674249289998237229062),(209,30830043577577798159613956),(211,1121523316177797284),(214,76170185763940941014466647),(217,1035923583082487942),(219,71335183677961896652873934),(220,886464203846024866999950450725),(221,10921215642202641129513),(236,1769972931565568044),(239,563010433473847383),(240,1139543212245262498),(241,72846304058987637320040653),(242,72544109506578777078554790),(243,4501514517374382506015),(244,102266259734690),(246,14021128846212858257453),(249,1603336999258267693),(252,13577312588992682000429),(257,77380587552798587014054061),(262,131957302001805),(263,9298113868633150472232),(269,15238055567002373464151),(270,6247616059698279057990599152410644),(273,105016045478050),(274,1040429382001565858),(275,1044962122512343215),(277,999895335282401430),(278,72544109506583724813828230),(281,131402243891334),(284,218257487446025),(287,14610298719827592028177),(288,13577366650331427348521),(290,33853833920188962692194320),(292,138555177050236),(293,1612350795918622807),(296,616566985794377865346520776836),(297,102266460979345),(299,1603340847884836949),(302,15570641059),(304,963857191810539654),(309,846776247426293908),(314,74962256325246109626417350),(315,9445768898119808204968),(316,27807507699143586621849612),(317,1387177408666705956),(325,139104865665236),(327,1121523314164293729),(328,8560081976655522955398),(329,999917328065257639),(343,1044962122311327879),(345,16712081624),(354,1153060607593390253),(356,210015110283311),(366,911193692718942752470580691024),(367,105014904504479),(370,1612349146651205702),(372,1040429382202810518),(373,12819275953),(375,8302025743299115630788),(376,1117016417478811854),(377,1157522422356033698),(387,554002134573219925),(389,7748189982017836973216184903639070),(390,1022572326136232493918474911748),(391,32040334654437557770166290),(392,887298196832829572),(393,139103590449315),(394,8296451425309334873990044362555453),(395,124804368744580),(402,13134536697925339521029),(403,11953940565911115702276),(405,8117540287063461625989),(406,11745435798),(408,125358554316997),(409,15385147569556373020692),(410,125358017388676),(411,125358554259588),(414,9187478468785342161058),(421,76473450484232698465853602),(422,226507784724567),(423,180326148710470),(424,1135004970954448919),(426,70126220694607953212260484),(428,13209345994085242626116),(432,3948067158065498464297),(433,153937332576278),(434,554664543184246700757000372357),(435,15053020595190753755202),(437,923326993851793540),(439,62129185759317),(440,932334193106534532),(442,1612350795918647383),(443,986377388634980484),(444,279807395833728110513388732462),(445,8892344052960837501087),(449,114860939934234693262360653),(454,1878069770868858897),(455,1044961022799651021),(456,77379554463065167250063519),(459,53332153065494),(461,1769950940997263366),(462,8744770122914773704864),(463,8302034751047588905101),(467,2150170653798176453410861072367660),(468,55531041890345),(469,126451421151299),(470,972895731105652807),(471,109414159007879),(472,227056735150159),(473,1153060609606779061),(474,62129319952471),(478,1022646675922774602043146035270),(479,972895731106570390),(480,14648255077280829849604),(488,62128246087688),(489,2292174757820739162940198124306436),(492,92914571714612),(493,7464798320405253933127126395519024),(500,1117016417277452433),(507,8855419053362740609158),(508,1333121018596024361),(509,131956429430928),(510,70617752574672206583436846660133158978),(516,188022797295635),(518,567659611894114294978831787170373013356594),(520,4501514517374382604375),(522,1540282755446259743),(524,14020088505353087189077),(525,15436906723),(526,8523368657784918950023),(529,37783101282028115703799828),(531,15436669071),(532,563012082606710825),(534,4787215711312250152694669966196900),(537,8597155632980245651604),(539,136905372737751),(542,1121521665903853652),(543,8818584112559025389730),(544,6308945927),(548,436896998315573301),(549,53332153114644),(554,14021056788619625930829),(563,74961665957369359715942550),(565,1391671665398423588),(566,3800421139085556785172),(567,126941712488478997090025498),(569,8486502191235264528531),(571,1585320401255964703),(572,563003285842878486),(576,169333179719730),(582,81923415244853),(589,77379554476576516424859807),(590,77379554476576516559511712),(593,138553499295956),(594,37782326446705681499455508),(595,563017030879158366),(599,153937332396051),(604,614090803742624650714901151877),(611,693278462039296963375651954719),(613,487338849928801524487330248098301910466564),(619,5192853998051469872759626200776862),(621,1139543209024037026),(623,4612194980717128302677),(624,123160269267102),(627,881490688558545325553915420740),(629,999917328870719647),(631,549501283859177503),(632,14056914439506230026321),(634,4612194980717128228934),(636,51181281710768431140497359612051505172),(638,1819512527668027438),(639,77380144799408472895103136),(642,487301963791058876397327453678848872620036),(644,3579091739247865643028),(648,15237812302249389178967),(650,562996688168853554),(652,216195324518252552),(653,3394583760612337287176),(664,68725987008565),(665,1121514519010779269),(667,15385147558008749203476),(668,131951194325124),(672,202326246514768),(677,3800421139085556629524),(686,1139536064345866327),(688,193522435891277),(689,99517480583316),(692,4169401061504964796457),(693,72846340961487382308602025),(694,10367565622014466637846),(695,37782732347147742702239785),(696,37783433323425292444385340),(697,309521886228293919864236187716),(700,68628616100021671072724894395131936772),(706,2271899778577775274351287710793772),(707,13429788193594314162220),(708,990910679572848773),(711,61147003104704680988952183158996320300),(712,1261054628465025046),(717,70126147137343280272146580),(718,16712081637),(719,1135039063399170220),(720,1135037413527748780),(723,279808000370424893023302664236),(724,13208377720165357707305),(727,1720442134777831503),(728,33551491928950896100589612),(729,115465919339359775612452942),(730,8892362066260640735394),(731,99143871148965503038455812),(734,131957436235982),(735,131957436039342),(736,131407076245678),(738,3579082729299831341076),(739,115459352469611819148615729),(742,32039855016569794759639046),(744,193520556802127),(745,3800484181234002763814),(746,9298194909241214246999),(747,633898146713357626210938224800),(749,99517480599676),(750,102762605791365006471888902),(751,1121514519011033236),(752,77380144848956866030076110),(755,9445818464106941358256),(757,95669055668374),(763,115154353777909426801123369),(767,1022438075987951764),(771,454892702174330902),(772,3800421139084550152214),(776,136905372770520),(779,169333179719716),(780,1153060609002799277),(785,12148064406),(786,138555311210682),(794,1135023662652203101),(795,963886875268530217),(802,9335183037310225391812),(803,436900847075794964),(806,1121528813736173784),(807,9445872497403912011936),(809,1035941177349095574),(811,1031441424804364421),(818,1769950938648330244),(819,1787965337157812228),(820,1711436586065559605),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,117659824472085),(825,508960090380992520),(826,1711436584052219964),(827,14352044320389790793794),(828,11400542730254677229576),(829,28790399017),(830,3547445),(831,188572754493532),(832,1085497268072390820),(834,307042983687591149206392651820),(835,3481873),(836,3547409),(837,14499618272979467206722),(838,954860989081362564),(841,563003285909987388),(843,3514649),(844,3547417),(845,3416349),(847,3514653),(848,3547421),(849,3547423),(850,3350821),(852,3252519),(856,2892073),(857,3481897),(859,3547433),(860,14942340130748496445506),(861,124826092304153396034289690),(862,1783483730447679532),(863,1819512527466643500),(864,1842030525603495980),(865,23689764886),(867,31133566489221897969254408),(868,436900846270488598),(871,2150190453584585897409895756611588),(873,436900846740561928),(874,860256256492576862),(875,3252549),(877,122407871739043814562168848),(880,1481746407194722384),(881,14429765779),(882,10920927384338228887560),(884,126035018123768025208995866),(885,138554573168781),(886,14610298737421724516418),(887,77380587593326033307607208),(888,102770058275970783923052564),(889,1085498367919530129),(890,1026900988382969956),(892,954843394345042004),(894,122060287959199),(895,103915996954786),(897,1616859344019447902),(899,210017861746739),(901,3449175),(903,3514711),(905,1134987379439861884),(906,103915527094324),(907,963850593599782998),(908,1035908187637710950),(913,3514721),(914,1008886589873487968),(916,65289927304980062171430920),(917,127006345101462),(919,549710667369995814319500083332),(920,3449189),(921,3481957),(924,14020088513050473963580),(926,127006345150599),(927,3481959),(931,180325276221445),(932,8117526774614708117651),(933,2271904730338006202848682145497134),(934,6003845802397697481859374094794756),(935,9445872508950864920789),(938,11363649245956354228265),(940,3481969),(941,1032519373351505834276999733268),(942,9445818437715709288610),(944,14610330271413866733609),(945,623997043918613871498832306389),(946,69292256807205571728195901653097193508),(947,51177427936563469212387987541813526534),(948,136354073264332),(949,4612194980714644938793),(950,1044962122311188649),(952,1265562076852731924),(953,77380587633869427754893516),(958,107599010140683813456879657),(959,188022595969046),(965,463922444504473607),(967,17614238570640713928269063855381078037),(968,5192923329040677746770841338822801),(972,16980090932),(974,102770058298488782059905044),(978,1878056575655444533),(979,711649014467035166),(981,15385147566807593812028),(983,1335446),(989,131957436039359),(990,188023401308247),(994,1121518367436087446),(996,9445872495206566863053),(997,1787965338030366724),(998,9298118379386046562428),(999,1860048775423967319),(1000,76171514145662836664967255),(1001,15053034108739421585474),(1005,138553499295951),(1008,270245117116448776),(1009,13134545706772720951337),(1011,1824111785142272006),(1014,9445818460804647592017),(1016,1753251),(1022,77380144799411771899838671),(1029,153937466695687),(1041,1765445692438200350),(1048,1153024869572804753),(1052,139104932995241),(1058,2535563670948496279326199803920428),(1062,136349240836228),(1064,15385147566807594008612),(1070,1585329197751713884),(1078,1842020080779714564),(1091,1711436585125765173),(1096,517249969098023311461261407400700556984364),(1101,2251609936497299083896645445173292),(1103,1139547609956532436),(1105,1720443784716410974),(1109,1540287703718486098),(1110,1265559329550417942),(1111,2892057),(1113,12752167062),(1114,210015110283326),(1115,1540282755446382614),(1118,127005137059990),(1119,3416421),(1120,34156213174253781957345348),(1121,423386198426435604),(1122,423386198426435592),(1123,463924093771915295),(1124,3383639),(1126,3416445),(1127,563012082741321825),(1128,37783433354953239219109968),(1129,4612235516962065334364),(1130,4612235513113774637133),(1132,1071984270166614182),(1133,1720442135448969278),(1137,51682885140499),(1138,1540282755446104086),(1139,47833453682696),(1140,1531274456680013844),(1141,3383679),(1142,3137917),(1144,3121521),(1145,1657386792661942317),(1147,141303955292256),(1148,3800484193329906098198),(1149,136350247157790),(1150,3137879),(1151,43985162911752),(1152,3137889),(1153,210562987049040),(1155,12147204133),(1156,3449141),(1157,29319919527918515348176916),(1159,2941209),(1160,3416405),(1161,549499634189058140),(1162,9335137996365948010692),(1163,71335183677961894102401192),(1164,1724931989905834064),(1165,210015110414430),(1166,3449173),(1167,27808430166961558508437516),(1169,14094852763866106617878),(1170,1387141674538803220),(1171,187473242849360),(1175,3023129),(1176,15385134050510213890067),(1177,9445872508951536042172),(1178,1153060608666992819),(1179,262470492037476332793191841836),(1180,117110606307475),(1181,1603336999258464292),(1182,12751913107),(1183,15238051027663786270742),(1184,77380587498732848208527522),(1185,1116979577395879989),(1187,188022595969055),(1188,3416373),(1191,2924885),(1193,1071984270166769833),(1195,3579082728199984545812),(1196,3514709),(1197,945889561695021247652740915262),(1199,3383655),(1200,2941285),(1203,169876023050248),(1207,37783433282875301464145940),(1208,563017030140600370),(1209,1607853794636169276),(1210,208915598680117),(1212,4501514517374382620764),(1214,2531625),(1219,193522436022369),(1220,235853633691745),(1221,3449161),(1222,436900846270709768),(1224,99143871148965503710101574),(1226,76171182117838041390874820),(1227,1139514621721690274),(1228,53332018856004),(1230,18790817812),(1231,4612235510914550038588),(1232,4612235510914415722556),(1233,623994323909329235074650570885),(1234,940942028867029695485570416676),(1235,12148048020),(1236,2793801),(1237,193520556744784),(1238,6247244621162532862840330308976646),(1239,860254605547389020),(1240,563017030140936245),(1244,1711436585461653596),(1245,1531277205324841013),(1246,13134568224770857803817),(1247,4612194981816639930455),(1248,1603350193599430733),(1250,193521630584924),(1251,209464549187676),(1252,1153058409375523029),(1254,1333121018595975206),(1255,193522435891294),(1256,3514697),(1257,29058301960),(1258,180325276237865),(1259,4169401061502011736081),(1260,963862685744357416),(1261,1612380483202375750),(1262,137454121820307),(1263,1531279404817883156),(1264,74961075454363176883257360),(1265,186923755470933),(1266,3121493),(1267,127005539819679),(1268,114860497212360430753120276),(1269,27917451272),(1271,12752142375),(1273,1333157301674344456),(1275,27917623316),(1277,436899747497435206),(1278,153934379532305),(1279,117658348167263),(1280,508960090515619908),(1281,1477237308465381417),(1282,15385147560759206117436),(1288,12617949348),(1289,436899746759098376),(1291,2531609),(1292,563003285842878534),(1293,1477242806694625321),(1295,140754200223957),(1296,37783433354950489835978772),(1299,1135032458006888515),(1300,12138340443856163864596),(1301,77380587570810235804811452),(1303,103366241173637),(1304,99517749108884),(1305,1387155418031472676),(1306,3481929),(1307,2695449),(1308,414377899525849108),(1310,11275468809),(1311,16980582632),(1312,436899746758688776),(1315,414377899525832712),(1317,103365905481887),(1320,414377900465373204),(1321,188023401275411),(1322,136904768676053),(1323,47832782774303),(1324,117661570228358),(1325,18790916104),(1327,3726481021160122384392),(1328,1040435979473903751),(1329,1013402285939949598),(1330,8560320698775009263749),(1331,18790817814),(1332,68725987065909),(1335,14020088513050473570349),(1336,125355601207437),(1337,4612194980716792684626),(1340,563009333559541840),(1341,4612194980717128302672),(1342,563012082607071326),(1346,1337602078234935316),(1347,1661854653530554376),(1348,1013428127954141332),(1349,9445872506200005189796),(1350,1612356293946564646),(1351,50583239688200),(1352,53332018757640),(1354,563017029469773877),(1355,26391030841364),(1356,162730942472230),(1357,188023401275423),(1358,1612349146651058246),(1360,9445588749185166082193),(1361,186925366042709),(1363,140754200305879),(1365,1153060603700699281),(1366,1477242804882251784),(1367,226509394722824),(1368,68725315903548),(1369,1720442135448969310),(1370,563017030879060050),(1371,262466865186185465618499887131),(1372,77380144848951916751347888),(1374,140754200305877),(1376,1121523316177813670),(1378,140750240456864),(1379,187472101801992),(1380,16711950551),(1381,12617949317),(1383,136353871487108),(1384,153941761490952),(1385,126037453485803870320500804),(1387,68725181661244),(1391,360326454573170696),(1394,103366240018453),(1395,1116996073828835462),(1396,131957435981998),(1397,1860048775423967270),(1400,508966136084504593),(1402,3800443658184345960468),(1403,196820165517379),(1404,1612356294147891270),(1405,127555161366691),(1406,23958028296),(1409,77380144799408473029337248),(1410,1031444175731146949),(1411,70428452361209934345814166),(1412,11945697303),(1413,136904701681880),(1415,1153021021282099345),(1416,1153024869572796561),(1417,841876607301413200737071677508),(1418,139104395477152),(1419,127006345150639),(1423,9445872513900143747260),(1424,1080990368634101844),(1425,1035945576267300947),(1426,1117016417612955807),(1429,8560320698771720708229),(1430,124807187701924),(1432,124806717800596),(1434,75566202636138020875944087),(1435,1153054007906025632),(1436,127005539614855),(1439,1711436586065502268),(1440,1031423832416747653),(1441,16040476847),(1442,12148138134),(1443,1603411766250586148),(1445,4169428079251954999304),(1446,1612349146651205670),(1447,8855482117502895767718),(1450,11946737727),(1451,140749233717398),(1452,1612345298226176038),(1454,16711950549),(1456,153934379515921),(1457,508960090515382292),(1458,9445746372424016085151),(1459,14228299911),(1460,12752167047),(1463,139100905914530),(1465,138551150149807),(1467,11141374102),(1470,1135032458745126981),(1471,1720443782971244575),(1473,12617949332),(1474,10368110592204464644118),(1475,1026909232437641232),(1476,563003286044246078),(1477,11946680470),(1478,14429864095),(1479,14429888671),(1480,136353871732766),(1481,23623114843),(1482,193520556793941),(1483,1153060605445120093),(1484,53332622876734),(1487,3800484193329906098217),(1488,8117540287063797440645),(1489,633900261816929527805709639773),(1490,1612350795918647366),(1492,210013029621791),(1493,14647975849154721423391),(1494,5839167519),(1496,1711436585461653564),(1498,193520556703775),(1499,1711436584052031547),(1500,210014908588079),(1501,307042983687519092713074475052),(1504,1135025313731870844),(1505,116010624778388),(1506,4169459615997507649616),(1507,436900846270316552),(1508,16980025492),(1509,139103723774005),(1511,16980025508),(1515,990910129817288852),(1516,1153060607592718445),(1517,9187509969790390550692),(1518,108312969494662),(1520,193520556802079),(1521,123314344747334449559617602),(1525,216195324518236168),(1527,210014103388219),(1528,76170591758970140204089492),(1530,1085495069049110703),(1532,140750106263727),(1533,140750106263711),(1534,9150584978438899777668),(1535,136353669718109),(1536,13208332681418425835527),(1538,193520556818449),(1539,8781690634858913194150),(1540,180326685523973),(1541,9445818437715709124753),(1544,138555108892765),(1545,1121523315170943126),(1550,9445872508951535780027),(1551,1134993975838253151),(1554,22542538801174),(1555,184668477859201032),(1556,53332018708511),(1557,9445872513900143411373),(1558,227056064061471),(1560,563003285909766175),(1561,851249055560073247),(1562,14315123807345938309124),(1563,14942340134597927993410),(1564,14610298741271156064322),(1565,1121517267924459668),(1566,4612194984565821636688),(1567,216195324652470280),(1568,139104932864216),(1569,29058572296),(1571,117110136406149),(1572,9445872513900143747292),(1573,1585335794821480533),(1575,3800466180030908203016),(1576,3579091739247999860758),(1577,860279894314836008),(1578,16980582616),(1579,139104932995288),(1580,13577312604388260708369),(1581,69521204589670402033369222),(1583,1612350795918622799),(1584,4169459609949858037808),(1585,3726679202636424151060),(1586,37782510954696409709248534),(1587,8412530547011919970436),(1588,9335178527112722612397),(1591,9187550532977523703905),(1592,9187514498681872752846),(1593,140754200436965),(1594,1121526065091354820),(1595,972895731307823254),(1596,1121523316177813639),(1597,139104932995301),(1598,98966181159044),(1599,1333127614860394513),(1600,9445854479155769032744),(1601,1477237308465479748),(1602,12751912999),(1603,7010564481112278597672),(1604,549492487162134590),(1606,140754200355045),(1607,139104932782293),(1610,1842008535035191302),(1612,508963388580560913),(1613,180327490813969),(1614,226504764604424),(1616,97868078956706),(1617,972895731307823239),(1618,1603340847884836900),(1619,3579091739248268337174),(1620,1126026915805282482),(1621,270245118055989268),(1622,53332018757673),(1623,990910679573217413),(1624,53332018757654),(1625,18790916118),(1626,9445872497398072647721),(1627,169337474687026),(1629,3726544073204777164820),(1632,13171245513746675957780),(1634,1540287703248683030),(1636,23623114829),(1638,1724939137335443526),(1641,43985162895368),(1642,1121528813937500375),(1643,9335137996365948010660),(1645,972895731106242695),(1646,12080816263),(1647,18790662161),(1652,7010564445374929158231),(1653,9445872501804106162344),(1654,131951059804241),(1656,8389304373),(1657,495449291633590334),(1658,9445818463007429746864),(1659,1117020816129425449),(1660,138001461330070),(1665,126035018141776923609833493),(1666,9187519004480455909527),(1667,1008928926910234782),(1670,127005539770518),(1673,32040297616812779986280454),(1677,563009333559541845),(1678,1860043277261791294),(1679,122603130642519),(1680,61147003104704680988997221355635703874),(1681,108209708004950944006864902),(1682,127008962560169),(1683,563010433071169621),(1684,16644177929),(1686,53332153114646),(1687,139104932864213),(1689,10367633169961428942868),(1690,4501514517374382620752),(1691,77379554490089513994674321),(1692,131957435777167),(1695,68725181661206),(1701,262472003526792244406432153644),(1702,1139536062601142440),(1703,16712081639),(1704,1130524467044843668),(1705,16712081577),(1708,136904567357609),(1709,15235268758),(1710,484580037223544979833145699940831188074540),(1711,1612345298024448007),(1712,1071984270166507670),(1713,130857387729065),(1714,8412679160296561352741),(1715,13208332681419164262438),(1716,1085491217402445984),(1717,4169428086951623770150),(1718,139104932864215),(1719,1657386792662081584),(1721,262470492037476332790507159556),(1723,11363649242107862130708),(1724,1044931881915957381),(1725,1153060608667254963),(1728,62129319977047),(1730,188022327492639),(1731,1612345298024652847),(1732,10920927384338698674184),(1733,2150190453584401461496005454520324),(1734,262472608284849956897687650308),(1736,1720443784716410942),(1738,1261055727171174407),(1740,12148007062),(1741,16979877940),(1744,55531847458896),(1745,1860043276791988246),(1746,1153060608063275196),(1749,270245117452124180),(1750,89471357796387604540751878),(1756,1153025970829262897),(1757,454892702778335252),(1758,1531277205459083317),(1761,11946786966),(1766,210013029638203),(1770,1387137825308483604),(1773,104464746012807),(1775,1153045212417196191),(1776,126035128804232467466305562),(1777,13577312605486631723077),(1779,1008905279020638229),(1781,1603338098971279396),(1782,1080962874132307989),(1783,1026919677798555669),(1784,13134644792563807584292),(1786,125906699329705),(1787,4612122915425703084052),(1788,12819202210),(1789,13577312601638340788271),(1792,1008905832266432608),(1795,1008893737839919200),(1796,1720442135448633391),(1798,14094969864054763257903),(1800,508960090045538324),(1801,77380587588826833874542796),(1803,136350113390724),(1804,1139547059999383758),(1805,4169459609949992255536),(1806,77380587498685011130130452),(1807,12147933332),(1808,1878091761571389541),(1816,623994323909329235074583462020),(1818,140754200338601),(1822,896314193254432900),(1825,4169428079254102523912),(1828,187475121938485),(1829,1477219165248200709),(1833,1117024113858846924),(1835,6003873049170070558240544252821510),(1839,1153024870512427170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696131 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc19f83cd15bd 0x29c182815b0156 0x92444084b305c6 0x1cc5c2810a814f) (w 0x14402580a7112e 0x176c06387cd14e2 0x28c40b682eb0966 0xa5c14d81db0596)) (q (w 0xd4444081ad1942 0x20443fb88a90492 0x2a2444040a784d2 0x195c1448045006e) (w 0x9a40828bc10f9a 0x116444041ad90e6 0x5b43e6804519b6 0x6b4459829b1c3e))) (q (q (w 0x9a405388730816 0x1272053c8110fee 0x12d436441ad88b2 0x12762458634860b) (w 0x2aca20ec41d0a71 0x126419545db95f2 0x26ec2f689a08657 0x139438e89110582)) (q (w 0x27fc4d746358906 0x122c0828b6901fe 0x1f5e30a80e30a72 0x21f44378d2d10bd) (w 0x3d45c587be8fbb 0x26443147df81da 0x120c20f47e590e6 0x57e06d815e8fd3)))) (q (q (q (w 0x1fae2408a1714b5 0x1fbe06989670901 0x29423fac9490901 0x1d6c6bb84750bea) (w 0x36c1b186911292 0x1fd63fa86908eb7 0x11ae2ba846b0c2d 0x12cc62885ed1911)) (q (w 0x5341e3814a8fef 0xf1e13389308297 0x1fe608280fd0a71 0x16a3aec75d04ed) (w 0x19f430b481381a6 0x205e59b805a902b 0x136026804b0539 0x1bba40cc2c114ad))) (q (q (w 0x55632c8155059a 0x219a0ecc1d91045 0xf7426f890b0802 0x197c2df46ef8906) (w 0x147c194859e8b7f 0x64c2a38507034e 0x20764d484249037 0x176457d85b50ad5)) (q (w 0x141c2a38bf51c6a 0x6c41d78c788ad7 0x16d66828c12875f 0x76c283816913b9) (w 0x176601a881b03ba 0x31ba2cfc59f122d 0x206e2a385071a72 0x2aa1ddc3bb07e9))))) (q (q (q (q (w 0x141c63783bb1036 0x16d2055c4d90a8e 0x6ac6ac8d2503ca 0x32a21ddc5470a0e) (w 0xabc5ee82710826 0x35621fac5470a0e 0x17641b8456b8ad6 0x2ba41b48c791346)) (q (w 0x3042a385070b7e 0x29622eccc8d0caa 0x16ec1188ac1075e 0x2c2c22d85d9035e) (w 0xebc0f28a588bb3 0x6bc2dd82311582 0x151c2838c6f1616 0x2c2c26c846083cb))) (q (q (w 0x217c5788792875f 0x28f4089481b8ffe 0x206c21087050d32 0x15d410080ab1026) (w 0x181428f802b07fe 0xa4c1fa8e310062 0x77418c8169075e 0xf1429f859f132a)) (q (w 0x7942df8ae906d2 0x141c63780350bb2 0x323432a859d0a8e 0xda4001822c8063) (w 0x69c4ca82070326 0x2ae2a3850718ea 0xc62ce83bb0061 0x23dc0b4ccf110a9)))) (q (q (q (w 0x3234330803500b6 0x77431289dc834f 0x29642cf853906e6 0x14ec194832f0362) (w 0x69c2ec80ab0a7a 0x167401a85470a0e 0x5a2055cc8d0caa 0x23dc2a380ab14aa)) (q (w 0x3234330803500b6 0x5a612488808157 0xeea018c0310155 0xc60188d630ad6) (w 0x18043b6844d0b69 0x183c0d58297053a 0x30417940ab8a9e 0x69e2a7860b0356))) (q (q (w 0x77610282f50159 0x7a40cb82a904d5 0x1e41aa80b903ba 0x35e40e781d50096) (w 0x182c0d580c1034e 0x34343dd83c901f2 0x8c4574876d0c02 0x1e62a780310156)) (q (w 0x73c14881dd0449 0x182c0d580c1034e 0x29641e183b70156 0x1642a7860f089a) (w 0x1e44a98d6111b2 0x111a03cc54f0356 0x279420c40ab8cfe 0x12a41ff844e81f3)))))) (q (q (q (q (q (w 0x13d426f8a730672 0x1cc61341978906 0x66437f8a1102de 0x9a41308b450536) (w 0x2b2a0d3cb67018e 0x2e2c05c80e70dfe 0x9a406081a713ce 0x123c07c89e2834f)) (q (w 0x279c37f40f98aee 0x140018e1f020e 0x2b240d3828718ce 0xc413480790182) (w 0x241c319400396ba 0x1ccc3bc8513000b 0xc1c4f1870112b2 0x2d743ff831f091e))) (q (q (w 0xc400188050aee 0x1dec5d8400380f2 0x10a46788856834f 0x201421187fe83bb) (w 0x2d7440982c103ba 0x1e4018800300b6 0x77601282488007 0x25243b240038006)) (q (w 0x123c54741e582ea 0x3104116c249044b 0x20340398889063e 0x8b2118cb5d10be) (w 0x8c422e886f0102 0x20340398889063e 0xc40018b5d10be 0xb8458b400380f2)))) (q (q (q (w 0x2034022887c845b 0x14e43eb8b388463 0x157407080e3114e 0x1f7c11687dd0ac6) (w 0x10e4134887d0182 0x157442f42318462 0x14c443e426b8102 0x229c001823100b6)) (q (w 0x9ae018807904d6 0x2c1a148c7f90839 0xa463fc829104e2 0xaa63e284a91361) (w 0x40c3df86c317c1 0x32bc23a82a901da 0x323c45386150522 0x21f422d8a550816))) (q (q (w 0xc118805b101a 0x9ac437803100f2 0x9ac1d4885e84d7 0x2224001823100b6) (w 0x8c603c880d0062 0x23fa135c4bb16c5 0x1ca407686c9075a 0xea444642a980e6)) (q (w 0x102c1ee82a885e7 0x2014241812e86ab 0x12ec05e87c4825f 0x32bc23a88d10952) (w 0x295414883dd0c2a 0x4bc3ff845b0816 0x2f640288110aee 0xf746478da10ffd))))) (q (q (q (q (w 0x114a05ec805017a 0x4be14e8603051e 0x8c403c80310179 0xefc1b28290817b) (w 0xd962058a550f8a 0x40c5c682e3025d 0x25244098d76825f 0x5d403981bf0d5e)) (q (w 0xa4c254856910ae 0x98c14e8199051e 0x2e3c5c682e300b6 0x204c52f428f88b6) (w 0xeb602d82630527 0x66437286b11769 0xf7402d83ad0536 0x90c04743ad80e6))) (q (q (w 0x6f40a0803f0f96 0x1a8c55b810b007f 0xc8c18e86990d6e 0x263439385ad0b56) (w 0x12ec5da816f19e6 0xb540cc8a11018e 0x22cc31182cb1462 0x22f40f583ad04d2)) (q (w 0x1cc1ee882b0182 0x116c42b87b108b6 0x11dc1e9408f851e 0x1a5c39184af176a) (w 0x297c65d86cd00c2 0x5d406d80171466 0x9c40d8805b011a 0xa6414e88b304c6)))) (q (q (q (w 0x18416a8c2880c3 0x2f41b7808e80c3 0xc4118843902c2 0x16b455b803e8283) (w 0x33cc05b816f0216 0xb540cc8a11018e 0x22cc31182cb1462 0x12ec41b81eb04d2)) (q (w 0x1a8c35b869900e6 0x2ed438d88eb0e4e 0x37bc5b1403f87ba 0x2634190831b007e) (w 0x1edc25d83dd00e6 0x8c4147808f0282 0x2f4018843902c2 0x1fa2047c0c1117a))) (q (q (w 0xc8401f89111bde 0x26341c4871d07fe 0x1cc68d8c4b0e52 0x1edc44684bb07ba) (w 0x1f0a01fcc55025e 0x22f401f8061032e 0xfe62a812f0182 0x218c1ee84bb14f5)) (q (w 0xd9401f88570f62 0xc047812f18aa 0xc421c81610462 0x11402d403f817a) (w 0xaa2047c3a900c3 0x311a05bc45b0816 0x8b437f412f8a66 0x1b220a0c2691596))))))) (q (q (q (q (q (q (w 0x1edc0cbc3dd0976 0xea405b8862837b 0x1ec205bc88d07ba 0x19540de875b032e) (w 0x65e08180ed191e 0x2f40cb8429016d 0x50402d80310462 0x6f4060803f0ff2)) (q (w 0x2f401f80ed0206 0xc1201fc2310062 0x14c444640b781ea 0x9cc01f8867009e) (w 0x10a411840bd8062 0x32c02381a2832f 0xfe4372806b1436 0x1a6435b89d1021e))) (q (q (w 0x1ae03987370e6a 0x1a9c6d685790d59 0x5d450d83410736 0x35c03588a100e6) (w 0x68c2bc86dc8347 0x1ae03588a101ae 0x9fc27c826313dd 0x1a4434a89490d66)) (q (w 0x1f0c171806b021e 0x13c05b8a271142 0xf740ba82730a4e 0x11c72b406b80e6) (w 0x9fc27c8a1b04ca 0x1a544a486b3146a 0x1cc0ba810f0d22 0x1ac0b0882f0ce2)))) (q (q (q (w 0xfc05e81970a4e 0x1ae018823104e6 0xa746bb81990cf1 0x1f0c1a882e304c6) (w 0x1cc139804f016e 0x8dc1ed41a381da 0xb8c5c582fd0bfa 0x1c9c3af8bb50f66)) (q (w 0x22f432a82cf13a6 0x3b406981a310e6 0x1cc1ee80c100d6 0x8c401f80bd032e) (w 0x2f61718dda80d7 0x29e20cbc04f1001 0x20441ee857713b2 0x8c401f8273032e))) (q (q (w 0x1e4018806b100a 0xb8c70887a880d7 0x50463380c7190e 0x65e13480c11002) (w 0x12cc30a86d516d1 0x29c63380e1011a 0x3042ae82690282 0x1bba053c197008a)) (q (w 0x14c04080990966 0x1140a08c67018e 0x65c13480c1014e 0xc401f806b00b6) (w 0x269201fc23100f2 0x1162bb88bf119a 0x14c24784011441 0x21d42bb808d01c2))))) (q (q (q (q (w 0xc8c0be4053818e 0x1e0c45f870b1be2 0x1ed45bf84c50f02 0x2ce405e82d501da) (w 0x21d402981b116d2 0x158c0a0861510f2 0x8b437f8a1102de 0x14e43280c104d2)) (q (w 0x2204040855d10a9 0xa42029c86500a6 0x116c2058a55025e 0x29e060814080d7) (w 0x28ac29a84e108ad 0x104c32a8b8f0c16 0x7a40468a11040e 0xa6c5a28b39132e))) (q (q (w 0x3046a680a70ff2 0x236029806b04d2 0x1ccc3bc80051be1 0xc1c4f1870112b2) (w 0x21d42bb831f091e 0x1ac42a808d02d2 0xea443a400580a6 0x200c002805b00a7)) (q (w 0x16c214880280d7 0x21d41188079000a 0x2360018031007e 0x13c43288f7143d) (w 0x1ac42a808d1102 0xfc0188231000a 0x2152001c0790006 0x353c00140058752)))) (q (q (q (w 0xc624189e28007 0x10ba01fc20b0b41 0x2242027c40b08b6 0x19f40d3406b94de) (w 0x15dc18f87aa80f3 0x29e0f98d5c811b 0x185418f85770ae5 0x30632a8cea817b)) (q (w 0x120c56982b51409 0x50618f87fe825f 0x2e8407185891785 0x68e00783f6832f) (w 0x68a0d3c63710cd 0x16ac67941a38026 0x2b920decc390dda 0x2341998df1056a))) (q (q (w 0x2152046c31f117e 0x11ec65341f381f2 0x9cc14942318956 0x127c0d1427f80e6) (w 0xce450041a3892e 0xa4633b8c34851f 0xa4e45188ed1761 0xaa630a84830821)) (q (w 0xb8c5ab8ac50bd5 0x1f1c06d8af501da 0xc0c0918810860b 0x97c0a98b1112ea) (w 0x2a444ac8a3d0ef2 0x197c3e3848513c6 0x13741ab8d228247 0x19b44af871d0d56)))))) (q (q (q (q (q (w 0x3cc37d891100d2 0x12144f18a9101de 0x48c3d484bb1962 0x48e00188070ff6) (w 0x1d14108811d0cd5 0x58c256861b0d76 0x1fec4088bbb0b0e 0x4762e187c71012)) (q (w 0x15c43d482b51621 0x7dc08e8615019a 0x1bec38087331276 0x20243fd84cb01b2) (w 0x1c74348865f0f8e 0x1ffc51e806300d2 0x1cec281814106b2 0x33636f8003100e))) (q (q (w 0x39206cc3eb0695 0x116c61d80cf195e 0x334076855d1002 0xc3488113021a) (w 0x34c31d85fb100a 0x197c63d80c100b6 0xa9c34240cd8aea 0x4d4099827d03f6)) (q (w 0x34c066869b1292 0x30410882b500b6 0x204463d81630c86 0x197c2e187c71012) (w 0x314c64440cd8aea 0x197c131827705aa 0x18544b886150006 0x12a419e89d8819f)))) (q (q (q (w 0x1f1c0af899f0ffe 0xad406740e58c2a 0x33e02d80cd01ca 0x20044ec833f0f1d) (w 0x16bc06a87ff143e 0x1a64475811319be 0xf7c27287270e36 0x1fec587878d147a)) (q (w 0x201c32f87c71012 0x30cc3ae40e58006 0x1ea425d8c8905aa 0x33430a80cf01ca) (w 0x336001865f0f8e 0x201406085811021 0x157464040c18b3a 0x160409188110ffe))) (q (q (w 0xe2432f8c73100a 0x30606680c100b6 0x1ffa066c2ad0c49 0xaec2d840318062) (w 0x267c46a89fb0b06 0x276419f81df11a6 0x122c30a87fb1002 0x2012067c003100e)) (q (w 0x287c06780e58b3a 0x30412b40cf8cbe 0x201401887010e66 0x33c3ff84a30b3a) (w 0xc40386270916 0xb3454540319006 0x5bc32f812300b6 0x1ccc12b893b0aea))))) (q (q (q (q (w 0x50424289e30e02 0xc40385030ffe 0x157464788008183 0x200c060850b1022) (w 0xc601880e51022 0x35b440840c196ba 0x2eb45238801091e 0x298c0ac80d5147a)) (q (w 0x33e06087ff0062 0x2002072c4370061 0x3043ff80e5175a 0x476247830481cb) (w 0x2a9c400815d0132 0x3943d4837b00b6 0x1934402831f019e 0x197c00188070f8e))) (q (q (w 0x33e06087ff0062 0x1f1c1bd811d00b5 0x26432f8003100e 0x33c22e815d1002) (w 0x298c06087ff0062 0xc601880e50f52 0x2bd402d80ed1b31 0x204406a848f060a)) (q (w 0x201c0ab86610102 0x2d743ff40c18006 0x2c1421740c18182 0x3045648800819f) (w 0x3961b68e128183 0x200408ec4c50769 0x201c06087a91592 0x306018880d0006)))) (q (q (q (w 0x48e00184ef100d 0x83a0a0c9191145 0x2e3c5c6805b04c6 0x48c40087a908b6) (w 0x201c31386151b02 0x203406088030006 0x2ee463041238062 0x57632482a30d7e)) (q (w 0x57435c831b1331 0x20243fd82bd07ba 0x200c55984ad0b5e 0xc40385a50182) (w 0x27120aec031101a 0x304401815d01be 0x31820aec031101a 0x16c16682fd046e))) (q (q (w 0x169432482d502ba 0xf7409188110caa 0x3604400845b0ffe 0xc40380c11006) (w 0x28420aec031101a 0x182c31e855b0a2e 0xc40018655059a 0x36c493841e82bf)) (q (w 0x184c2f6815f00b6 0xf74091881102ba 0x3604400845b0ffe 0xc40380c11006) (w 0x1ffc2428031101a 0x200c6c0880108b6 0x203400188070182 0x1c8c4d541238062)))))))) (q (q (q (q (q (q (q (w 0x116c3ff81230f0e 0x201c6c083dd1002 0x203406088030006 0xb2c14241238062) (w 0x8dc525415d831a 0x12ec3d483dd18c2 0x201c2d286151226 0x120c018880d0006)) (q (w 0x26820afc0c11006 0xc4406861507ba 0xad406088030906 0x8f4422415f82be) (w 0x26843c6857f0afa 0xf740a98c3d18c2 0x12dc25684bb0f52 0x57c2d286151226))) (q (q (w 0xc40388090ff6 0x200c2418031101a 0x1d8c19e415f8182 0x122c48984a913b2) (w 0x169440186270f8e 0x1ffc30a8003100e 0xc440680c102be 0xc462a88108063)) (q (w 0x17b448940318246 0x48e517805a8183 0x57e03480d7021d 0x16a0fbc8b300b5) (w 0x2b2c02d41fb84da 0x8f632c8618841f 0x9b6382877b13d1 0x123c13686a10269)))) (q (q (q (w 0x6060c0805a84db 0x16a142c28500b5 0xa1c02d42898512 0xa9e165805a850f) (w 0x16a146c28d00b5 0x38c02d40e181c2 0x61e0c3805a81c7 0xb4a134c26900b5)) (q (w 0x62402d42ad84e6 0x6360c6805a8313 0x64a0c8c19100b5 0xb4402d419384e6) (w 0xb36508805a8597 0x16a168c9a700b5 0x265c02d42d39626 0xc1e573805a860b))) (q (q (w 0x16a199cb4500b5 0x2a8402d43519682 0xd96596805a86af 0x2dca1b7cb3100b5) (w 0x2e4402d438984e6 0xeb6569805a8737 0x16a1d7cbc900b5 0x2e0c02d43bb979e)) (q (w 0x3ae075805a8787 0x16a1e2cb8f00b5 0x2da402d43c9961e 0xece1d9805a87a7) (w 0x3a2175c2eb00b5 0x387c02d40e984e6 0xfd6700805a87b7 0x37b21fbc2731bcd))))) (q (q (q (q (w 0x37d402d43ff84e6 0x10666b4805a8823 0x16a20ec42d00b5 0x67c02d416782ce) (w 0x49e093805a833f 0x9421bdc37b00b5 0x9cc63e425184e6 0x108e2b1805a8843)) (q (w 0x16a214c93900b5 0x9cc66e416d82da 0x10b632b805a84e7 0x16a01ac03500b5) (w 0x1f3402d442f8c46 0x11de26d805a888f 0x16a0aac15500b5 0x65c02d412f825e))) (q (q (w 0x236046805a832f 0x216202dc15d00b5 0xa0a0aec8610006 0x3ec38b449f82e2) (w 0xfe449b40ff81fe 0x1bc52d44a38b0a 0x12be03986728957 0x2c7a265c5f10a55)) (q (w 0x107a26dc5510c8a 0x35c04844cb8996 0x95c4a789e28123 0x18f431f857508ea) (w 0x116420580ce89bf 0xf341f189e0819f 0x32606488e289eb 0x2cfa040c0810131)))) (q (q (q (w 0x37e417d40998582 0x252448886f089f3 0x145e3998dea8a27 0xdea28fc3050599) (w 0x17cc2d4437b82ae 0x14ae6ea827d0ece 0x14da299c23b1bf5 0x22a229ac2c10916)) (q (w 0x8ec27e45478a62 0x158e0b6829c8a9f 0x26b22b4c7f903ed 0x202c64a456b833a) (w 0x385c6ad406780ce 0x12cc2d289228ae3 0x248a2b9c8c911d6 0x15e647588c90966))) (q (q (w 0x6822bfc4bb1751 0x6341664047808e 0x686199830503d2 0x2a322c0c3f31a6d) (w 0x10922c3cbb90426 0xc440745898c56 0xbe017808a8063 0xb4a2cfc4c90ed1)) (q (w 0x244418f83ad09ce 0x1c0c5d242d3917e 0xc7c28b8700875b 0x1aac69144e793be) (w 0x104620880308a2f 0x5cc29586cf1abd 0xa0c2f9826504ce 0x195413b452b84fa)))))) (q (q (q (q (q (w 0x9a4001879902da 0x168628989ea84ef 0x12822d4c8390061 0x397a1b9c36906e6) (w 0x58c126823d0ca2 0x35946d544a18fb2 0x34c41c85ab8062 0x31ec25082b50f32)) (q (w 0x3746c589cc8943 0x22fc3598dbb057a 0x1a5443385ab1292 0x34c089859d0d22) (w 0xc4039882f10d6 0xeba06ec00310d2 0x37430684610856 0x20e425080250ca2))) (q (q (w 0x286c341804081bb 0x262c34580a50c92 0x12dc244868911d6 0x1d7c3a98757095a) (w 0x31640f38d3518c2 0x1694036824307c6 0x2c4427787b28083 0x15d430980410f2a)) (q (w 0x20bc43586430c7e 0x21bc00188690fb2 0xc0a020c65501ba 0x173a250c25302a6) (w 0x90c1f18b61125e 0x27fc16f84a10f2a 0x21bc3ec85a516c6 0x1954001886901ba)))) (q (q (q (w 0xb3c3cc82c701a6 0x10601888650082 0x9dc167c0d3095d 0xc406e886f0fb2) (w 0x94020847510ca 0xc32a860b0ab6 0x304284404181ba 0x219c0c48bda8183)) (q (w 0x172454683790332 0x1d643248bef0b0e 0x1c8411b895f11d6 0x271463084ad0e36) (w 0x21941d283dd19e6 0x16944178d2f0346 0xc43480dd10de 0x227c13bc4750082))) (q (q (w 0x9a459a437985aa 0x106c26f83050666 0xde424a8e3510ce 0x21a43ec827710a6) (w 0xecc16a80410006 0x15d43cc86428667 0x19243c287590b92 0x34bc13b886507ba)) (q (w 0x21a406e886f0b4a 0xccc30982d50006 0xb445b3826084ef 0xb2c0b782df002a) (w 0x1e0445f82d31276 0x140c13b885311b6 0xccc3098e3510ce 0xc43487d905aa))))) (q (q (q (q (w 0x5602080dd10de 0xa5c0d281c50a3d 0x1f6400a860b04d2 0x3ec13040158082) (w 0x7161e981f70a72 0x32da00ac6550029 0x7c425b893704ca 0x17242718b931992)) (q (w 0x25243ac87271ade 0x21ac34886950d32 0x84400a85a5105e 0xc43487d916de) (w 0x7c606e886f07ba 0x7c408680ed0659 0x34c3ec8b6f0082 0x94432410d802a))) (q (q (w 0xb54679410d821a 0x2ddc14e81f193fe 0x17245cb89c48423 0x1a5434c87590e4e) (w 0x27fc6b5427787ba 0x66417e82d505c6 0xcb42f58211049e 0x7c417e42118b4a)) (q (w 0x1bc3ca82591622 0x9dc10880ed0216 0x1f6471a886701a6 0x43400a85a50082) (w 0xf7400188690caa 0x374437802510ca 0x1060eb8030802b 0xc206ec16d0ad1)))) (q (q (q (w 0x3564018410d8312 0x1e5c1218b4a8313 0x2620ebc87d10ee 0x2a146c440998c2a) (w 0x74c01841f182ea 0x8461518bee83a7 0x30f2127c48b1341 0x21a213bc57d090e)) (q (w 0x154c48a42d38006 0x116c1598538865b 0xc4438b87f3066e 0x10e43f883108667) (w 0x167429c43118666 0x197c29c43118622 0xc46188884c8667 0x976426855704b9))) (q (q (w 0x177c42643378a72 0x1c5c0308311091a 0xc418883130aba 0xcdc3ea80250e4a) (w 0x97401843378e26 0x14e419b8081011e 0x1c9418883130dea 0x1572047c713004a)) (q (w 0x1c5c2ce825d9aa6 0x1da418885390bbe 0x23c1b5837106ee 0x97438b43138e26) (w 0x12343cc84db191e 0xdc418887690626 0x1964047836b06ee 0x16a212ec5390e26))))))) (q (q (q (q (q (q (w 0xddc3b485390752 0x23c1b8836b0e26 0x942189c25d0df2 0xc4c37a4251865a) (w 0xc5c29c876904a2 0xdac38983770622 0x1c92047c08f06e2 0x40c07f425180c2)) (q (w 0xc4e551808081ff 0x11da196c00318e1 0xda40f143379b36 0xdae54a808083c7) (w 0x32821b8cab10101 0x104c239437784d2 0xe963d785ea86f3 0x1d2a13ac00304e9))) (q (q (w 0x15942c243b38ace 0x104e25886d287c7 0x340a10bc2170b0d 0x140c47c82570c52) (w 0x28d40dc803107b2 0x37ac2a5870d0e7e 0x10046628709117e 0xc20dcc31f0102)) (q (w 0x60c01843d98aae 0x6060c080308307 0xc2123c2470061 0x96c018425984b2) (w 0x106e2aa803084b7 0xc2239c5530061 0x153401844778a92 0x7260e48030892b)))) (q (q (q (w 0xc20e3c1c70061 0x1d4018407780ee 0x61e0c3803080eb 0xc20d2c1a50061) (w 0x61401841ab8356 0x62e0c58030830b 0xc20e5c1cb0061 0x73c01841a98352)) (q (w 0x7360e68030839f 0xc20eac1d50061 0x6d40d9403183a2 0x6560da81948367) (w 0x157a0c9c1b50325 0x6d42ad41d1836a 0x1ee0da807a8943 0x97438980e7075d))) (q (q (w 0x5b40fb408f811e 0x14e42a8884c836b 0xcce199860a84bb 0x64a12ec25d109a) (w 0x12c628e8521040e 0x75226dc1ab0a7d 0x154425844df84b6 0xea437a884d09df)) (q (w 0x142618b83110a72 0xc7c12b85890f49 0x147e45f891101b6 0x17c12b87ed06bd) (w 0x5bc38080410e66 0x147c27389df0dbe 0x120c12d865f063e 0x14e41ec80db011e))))) (q (q (q (q (w 0x1c9228fc0030e32 0x97437a851f19aa 0x213429c850907b2 0xc4424685de8a13) (w 0x4fa246c5090df2 0xfe46c4827b0086 0x10e0398175139a 0x91209fc1ab0539)) (q (w 0x70e0e181bf03da 0x21320f6c48d1099 0x96c181424596ba 0x1c5c298808e87f3) (w 0xf6430541ed83da 0x1c9228fc65f0a13 0xcca0f6c24503da 0x1bd2122c53907b2))) (q (q (w 0x213412284ef0752 0xc4429c81ed0df2 0x2c242e941ed862e 0x31cc37a831f0372) (w 0x14e432e81ed04d2 0x14240018719067e 0x183a188c5390cba 0x118429c831787b2)) (q (w 0xcce18884170872 0xccc5cf86110de9 0xc38c853908c2 0x1c9424184170872) (w 0x2af2047c08f0622 0x12cc28843118cba 0x231c3d3819f0d1e 0x1bd4188872504d2)))) (q (q (q (w 0x1cc001871918e6 0x182c1ec808f0df2 0x14e432f853903da 0x914426408f909a) (w 0x1c5c21b8250848b 0x91404781ed0a72 0x1b8c047c84d04ba 0x25c02e42458052)) (q (w 0x44c01e800080bb 0x2d406d85130d22 0x9e42fa891e8003 0x6600d801d0032) (w 0x1a7448e89090f39 0x44c00c80010266 0x606d85130d22 0x176a00cc6591265))) (q (q (w 0x105200dc7870e82 0x167a00ec871067e 0xca4292403d899a 0x102c17740978b1a) (w 0x296402c872a816b 0x17a2128c4db1bf2 0x97612d866308e6 0x22a412588150e85)) (q (w 0x14042fc88710c76 0x1f0416f857084f3 0x22543f983b5098a 0x1e846948aac85df) (w 0x62c0c282ee8667 0xdb41b481b70a4a 0x126419480b510e2 0xe841ca825d114a)))))) (q (q (q (q (q (w 0x2d413c441588be 0x97445284990652 0x9e622f83a1072a 0x1e8469483e111fd) (w 0x136c0ac84d689b7 0x6145b287c101ea 0xda413c85230392 0x225419f87f306da)) (q (w 0x126419480b510e2 0xe841ca825d114a 0x1d2213cc41508be 0xaac047814d081e) (w 0x126405782ad0126 0xbec04583950652 0x7240e5818505be 0x10543f985230972))) (q (q (w 0x1f0427984e90cb6 0x97445283b5098a 0x21c444a83a1072a 0x9e424c8329016a) (w 0xf843d041c988be 0x2744043823906ba 0x1cec3a082ef078e 0x14042ff824b005a)) (q (w 0x130c25e86ed0392 0x196c4548615076a 0x212c44e837d04f2 0x2d44388895067e) (w 0x97445284990652 0x72622f83a1072a 0x3d43e082e31ab5 0x1e8469483e115be)))) (q (q (q (w 0xb406380870842 0x148c2ff802d05de 0x97445281c902de 0x225419f83a1072a) (w 0x126419480b510e2 0x347c0a641c988be 0xbea0e5c7f305be 0x72c04f8389045e)) (q (w 0x103c21a80bb0172 0x16542cc808f114a 0xe8c03b80750b1a 0x9641f780b1015a) (w 0x2d4438836902b2 0x27e22f84990652 0xf443de821700d5 0x165445486151932))) (q (q (w 0x212c44e837d0aea 0x14bc0768c8480d7 0x225419f85a51c86 0x8be61687c105be) (w 0x257c1f088950fe6 0x148c280824a84f3 0x257c13c8599030a 0x225419f83330dba)) (q (w 0x9720c2cd290f42 0x2ba12ec3ed0b1a 0x22c047809500ea 0x10b438a80e1048e) (w 0x18041b2836f00b6 0xe8c0e4810d0a46 0x117c3f983290932 0x2541f48184812b))))) (q (q (q (q (w 0xca405a887106da 0x117c12e88a50932 0x1b744af822e812b 0x1e84694833307c2) (w 0x2be44a833f0fe6 0x23c20780e10869 0x27c058807700ea 0x1664057815904b2)) (q (w 0x2541c985950dd6 0x2d4438825d114a 0x117c44a84990652 0x158c04981b2812b) (w 0x1f0470b822b029e 0x10b427483b5098a 0x22543f9826906ae 0x2a204fc15908be))) (q (q (w 0x1ec05d80b90396 0x17fc1398159011e 0x1ee05a88710962 0xa601480270b35) (w 0xb042e588f10c5d 0x2c411b85a50c2a 0x56404f807b0052 0x1fcc6fc80251152)) (q (w 0x117c05a8871112a 0x66403583768053 0x23244af88eb1532 0x1b7c36e86b7119a) (w 0x1e8419982430dce 0x166445281d10052 0x15d42c683930dd6 0x1cc19f87f306d2)))) (q (q (q (w 0x21c444a8095004a 0x117c24c8329016a 0x1adc0b78c7e8053 0xccc0e886e70a4a) (w 0x22a035c7a10b86 0xbc29185ff005a 0x12ac4878528805b 0x148c16685a30a02)) (q (w 0x95410282090bca 0xfb433183a3005a 0xcfc3d0806b114a 0x2d44388895012a) (w 0xa422f84990652 0xa7c1c481b2805b 0x1064210830104e6 0x18042ff866304be))) (q (q (w 0x117c292852303a2 0x2292017c159004a 0xbc0c98419013e 0x2141d180871bf2) (w 0xa4016815907de 0x2d443887f3012a 0xa622f84990652 0xb605880490159)) (q (w 0x2a5a017c0350051 0x31c0cc84e91b72 0xac46a88cf9029a 0x12617180cd0c4a) (w 0xa843b080d3152d 0x16640c7406b913a 0x5c333806b03d2 0x6640d881af011e))))))))) (q (q (q (q (q (q (q (q (w 0x229442587f30652 0x141c4ee836d03c6 0x31c3fa811280d7 0xa7c1318603086a) (w 0x1f04171804900d6 0x3d407b80f111f6 0x22a403984d901da 0x2d4438802f1796)) (q (w 0xdb401484990652 0x10ec2db404988be 0x1cc048840d00ae 0x1bb436b88c91292) (w 0x85410c8c3e80d7 0x1ac13286bf1c12 0x28d4537877f0d72 0x1a5446688c911d6))) (q (q (w 0x12408886910d1e 0x105c1be861507a2 0x149c425889d0a16 0x1cc1b681e3114a) (w 0x2d44388bcb1152 0x117c01484990652 0x1664128402f805e 0xda40178477036e)) (q (w 0x126419480b50fe6 0xa4283836d08be 0xb54300895a805f 0x24fc076829d0536) (w 0x12647588c90356 0xa72035c1830399 0x194a03dc1a9020a 0x2162058c77077e)))) (q (q (q (w 0x17bc09d813d0c95 0x21d2043c27d0266 0x31da045c41b04ae 0x62c532409598b6) (w 0x108204fc4770a0e 0x128452a40a9995e 0x23a057c0030566 0x252058ce3d1946)) (q (w 0x8a40d940958816 0x9c407e86e30532 0x2ee08682d08173 0x3360d5849503a9) (w 0x73a07ec2b91249 0xa0a088c2970446 0x22b46ca413d92ce 0xe9a0c2c0f7068e))) (q (q (w 0x1924172891b1b0e 0x63e30a85030b62 0x25cc2c1817b0a1d 0x1520d7c2bf0b06) (w 0x2ae422b4055876e 0xdda0dbc05507d6 0x7261538715034a 0x32aa0e5c3b908ad)) (q (w 0x1e6431e41d181da 0x81626687fc83c7 0x64a10cc055089d 0x5dc02b4193806e) (w 0x5de179886280af 0x4c0078009011d 0x22007c4ff0013 0x55c1c8849b1606))))) (q (q (q (q (w 0x6b4007401388b2 0x37e2007c4591606 0x72417e82cd0302 0x81c02041ad84b6) (w 0x60416640418402 0x6a403a81cc8403 0x6a4082842e845f 0x80616582008487)) (q (w 0x1fa20fcc1ef03f1 0x120c48888cd0cea 0x95e2d3858e84ab 0x2eda132cbab0d79) (w 0x1dc29c42798572 0x34047428380ea 0xd6a003c011000e 0x24f40f6400d8472))) (q (q (w 0xb8c03d40118ff2 0x7b60d28b6e80f7 0x190214fc21f03b1 0xe3c00442a18bfa) (w 0x17a42f185f90b72 0x10841398094854f 0x102c22d8c3b195e 0xab62e085e68557)) (q (w 0xa62158c41b0c15 0x1c16f81e904de 0xaae00182aa8533 0x64c28e42b988ea) (w 0x162c62485f919ae 0x14c0c9c6510aa2 0xc00580b88597 0x15442fc82028017)))) (q (q (q (w 0xea42c988750c76 0x5a205cc6510596 0x2cac0184203891e 0x2d3c04782270316) (w 0x6ac23b8507055e 0x2a605484308063 0x11d4155849d10a9 0x120c029418b98ae)) (q (w 0x105c308831702ee 0x215a029cc570316 0x116c0c98485196a 0x5de23a823d0cb2) (w 0x16a40bb80b910a9 0x2e6029845b08ea 0x19f445f88cd0085 0x1c7406b80cb0d6e))) (q (q (w 0x30145e386c90e4e 0x80c42a404387be 0x116c05c80cb893a 0x162c153405380a6) (w 0xb640cd40b99892 0x33cc5e28e1b0c3a 0x5de25d85a503ce 0x44c25b83fd0d29)) (q (w 0x34c244847b16c6 0x2c8403983dd1056 0x142c313800310be 0x50e17081428317) (w 0x14c15c84850315 0x182a0c5c6550562 0x195400181938942 0xa740f6863e8337)))))) (q (q (q (q (q (w 0x2e3417181030bfa 0x2f12101c0070caa 0x89e25d81e717b2 0xf7411382030f61) (w 0x11d40ae885f1642 0x66c24286550006 0x62e02982b90316 0x18842cb814303d1)) (q (w 0x195431f86430bfa 0x257c2954227800e 0x5c4348868f1292 0x89c15a87e10226) (w 0x21dc419887900e6 0x215443e83f70006 0xe424642278336 0x81c1418331045e))) (q (q (w 0x94c0f480c5058a 0x8340ad81430252 0x190c32785fd0c42 0x182c20d80e50c7e) (w 0x1c07482030caa 0x22c0b78cc08073 0x35ec1418575039a 0xc0c14b815b04c6)) (q (w 0x91c0d282e1018a 0xad41638b6f0252 0x21dc10180e90072 0x39442a83f70006) (w 0x1c32a860b0836 0xae40c582270073 0x217a029c05308ea 0x6a045c8a70906)))) (q (q (q (w 0x3a657580c5808e 0x32a094c2bf093d 0x2bf2029c0530572 0xd2a065c7e300e6) (w 0x2c1406180550396 0x312410e861f065e 0x11d400c858b03c2 0x1f0202ac0070816)) (q (w 0x9ac19c84a909d6 0x1544528a1b16c6 0x1a4434a8949146a 0x15620580730226) (w 0x34c02a8e1d1115 0x156029887f08ea 0x1b5c51a83391321 0x12a461c869509d6))) (q (q (w 0x9ac5b181130f82 0x2274285807307ba 0x30e20584171096 0x2fac3f08c370a9d) (w 0x5d4069807316c6 0x212c44e80c31116 0x1964452848901a6 0x156029887f00aa)) (q (w 0x1b8a061c24717f1 0x2e2018c0310356 0x96c62484730c3e 0x2e6003865902c6) (w 0x31a20a1c021064d 0x9bc0d281e916de 0x40c5c6829d0bfa 0x11d40c5c00705c6))))) (q (q (q (q (w 0x13f409886bc8397 0x6f416c82d70276 0x18c07787cb0fce 0x34c5e38cb300d2) (w 0x1a8433e86990976 0x4c61ee8bb50e4e 0x1f0401881771129 0x2e445283dd0396)) (q (w 0x122431384750a16 0xac5eb413b90fe 0xa641508041004e 0x6ac0d2855916de) (w 0x2e3403d829d0022 0x4600382e30206 0x11d400881310f81 0x11ec244884b113a))) (q (q (w 0x21fc45280550276 0x6ac603402780a6 0xb1444a85a30ed2 0x15d40f481e70b92) (w 0x369406186130c42 0x2294072863f0c86 0x1c5da87210eb2 0x6ac57588948057)) (q (w 0x15d416e40418332 0xa7430082a1089a 0x98c0e840e5852e 0x69415a8297053a) (w 0x1540698df90186 0x9c0b1823d0cb2 0x3a2013c00708ea 0x1c8c30e857b042a)))) (q (q (q (w 0x2f1470d8cf30e36 0x1562d284e31a6a 0x14c43f802717fd 0x9e029887f1822) (w 0x14e1e789030b5d 0x140c5d481af031d 0x30e475895f0c2a 0x70a021c06d0085)) (q (w 0x22fc46686b304f6 0x3a634886951292 0x11d4098ccaf17f9 0x123c43084590816) (w 0x4ee01380251152 0x33e26484cd019d 0x23ac02087070901 0x1ce43bd876f0cfa))) (q (q (w 0x11d425480cf1116 0x123c43082c10c2a 0x9c09d80251152 0x33c09d4041914a) (w 0x22a4247886108ea 0x1d1a0b1c027004a 0x1dac44541778642 0x1040b181af8582)) (q (w 0x9c01288a9114a 0x2a4139872e8083 0x1c2058caf0862 0x17945a185c082c7) (w 0x18bc240857504c6 0x1854061876f0d8a 0x198c425889d0582 0xdf426684a904b6))))))) (q (q (q (q (q (q (w 0x133c3e0847f07da 0x222c44a80251152 0x9c09d803d04ba 0xe6405a40c38082) (w 0x218406184950bd2 0x944548475091e 0xf41f6825b0cc6 0xf601380410276)) (q (w 0x33dc0ba846b0bc1 0x58c06784ed1116 0x3c01288a9112a 0x3e3318459040a) (w 0x8a05ac45902c5 0x3cc3a6807d0646 0x1abc365810901de 0x5d40f286170d22))) (q (q (w 0x149c05a80cf1116 0x8143e087a1001e 0x218422c801302ca 0x11d424780d30582) (w 0x198c01288a91096 0x9c020803d00e6 0x152007c0271592 0x39405440138976)) (q (w 0xad401582f5053a 0xa0c0e6816f0502 0x1b8c069815b04b2 0x1d64393867d07ba) (w 0x12ec383840b0e42 0x278c43080110f82 0x6ac445871d1222 0xc44e2871b11d6)))) (q (q (q (w 0x8e43f88a5001e 0xa74300808904e9 0xce407684570536 0x229469483330216) (w 0x2b3c150829a804f 0xad427c8183040e 0xa0c0e6816f0502 0x1c1c011802704b2)) (q (w 0x102c00887c10976 0x23ac4c589e310c2 0x1c7c34c867d1222 0x2714393871d0e36) (w 0x229400780311116 0x6ac37180d310fe 0x271c4ba4023800e 0xae45488a5001e))) (q (q (w 0x42011c87f0046 0x11c2ed40118316 0x79c25d857f151a 0x85c47980110f82) (w 0x1c844af88eb0eb2 0x27142d28c610e36 0x229444e800f07ba 0x180c2334011912a)) (q (w 0x12ec3e08103171a 0x3c2d280c10952 0x218443f80d3114a 0x225443f8011007b) (w 0x4643f802b0046 0x12ec2bf80c51519 0x542011c5a503ce 0x134c22b812b084e))))) (q (q (q (q (w 0x1f0408182e3171a 0x1d6410b88f30046 0x1c84391895f11d6 0xf744e28c610e36) (w 0x68c44a85a5113a 0x2294007840b092e 0x4443f8895007a 0x9bc21f85428047)) (q (w 0x1c6fc82970c02 0x2b3c02e808e807b 0xa0c0e6803d0306 0x1a644c5802704b2) (w 0x1b8c4e287270e3e 0x68c1a481ab0062 0x34c452800f0816 0xf61ee8c62804f))) (q (q (w 0x9c43080311116 0x21fc452800f0046 0x21fc015801101a6 0x185425d89788023) (w 0x1014201830e8047 0x162c67a8e18804f 0x196412d80b908e6 0xa740f682fc8057)) (q (w 0x1c08182e30063 0xc600380308083 0x8f42c981b71c31 0x196412d80311bf2) (w 0x362023c0070816 0xdc5eb8e190c72 0x2dbc0d281cd0066 0x11c567807704b6)))) (q (q (q (w 0xa540354033800e 0x1dc01982fd1bf2 0x196412d8047159e 0xfc45154033800e) (w 0x164c1b985c10bca 0x37e417082ed047a 0x139c4454037800e 0x7540e6847302de)) (q (w 0x2dbc56781a500ee 0x225401b82fd0062 0x1040ad803310c2 0x1c58a825b0cb2) (w 0x19dc04181348067 0x12dc35083d507be 0x29a43bd89a1095a 0xde16089750c2a))) (q (q (w 0x7ac425889d001e 0x69404781e9002e 0x2e3414e827104de 0x1c081807b05c6) (w 0x21fc01988a91286 0xce007801101a6 0x4412d86590081 0x56c03a8244808f)) (q (w 0x6ac0668b15039e 0x11c003849504b6 0x1fa023c0110066 0x5bc122828104c6) (w 0x19f40d580cd039e 0x22a416089750ef6 0x34c0198495008e 0x46008825b10fe)))))) (q (q (q (q (q (w 0x1e8469483df1481 0x21fc00782ce8067 0xd8a023c8a50022 0x36c28980010d22) (w 0x15606d84ae8003 0x1f040a981030f21 0x1c9c4548be10cb2 0x12a434886990a6a)) (q (w 0xcc03986470226 0x21fc0238011001e 0x128a008c00701a6 0x4a407e862d0ac2) (w 0x252446686b30e4e 0x12dc34886950d32 0x1cc3238113095a 0x5d407440338c2a))) (q (q (w 0x1a6415e8264808f 0x1c9c06f82d705b2 0x17625d8be11732 0x2e541bf84b707c5) (w 0x10943168c4b09ca 0x1a6448888cd0e4e 0x292035c6150d22 0x4243e58139047e)) (q (w 0x1d608c806d00fa 0x177203bc0871965 0x24742948c5f0686 0x20740bb407d92be) (w 0x133c37e40838642 0x22600381e8810f 0x205a052c0070e29 0x1c5b240a9800e)))) (q (q (q (w 0x2e60038b6e816b 0x20c2061c0070609 0x1c4a040c5800e 0x3660038b14819f) (w 0x106206fc0071bf1 0x1c55540e5800e 0x3be003834a81d3 0x5b2079c0070845)) (q (w 0x1c0f040fd800e 0x4a600382228233 0xdda095c0070679 0x1c1e44139800e) (w 0x546003837a8277 0x6820b1c0070ac5 0x1c0da416d800e 0x62e00382508307))) (q (q (w 0x2c206ec00701b9 0x1c0d640b1800e 0x6b600381c88343 0x1f02003c0070221) (w 0x9f41318b8d00ee 0x1a8433e869901a6 0x18c43b788eb0ef6 0x22a4160800f0c2a)) (q (w 0x1bca008c011004a 0x82c01680ad0466 0xc0c17180df0412 0x198c1f98159018a) (w 0x4d40518074805b 0x1a1c34b869f0266 0x7c430b86cb0d9a 0xb04069807302ea))))) (q (q (q (q (w 0x218428989f680eb 0x7d400f803680ef 0x174200fc26d094a 0x24da01bc5af1202) (w 0x2444466827908aa 0x2b60e3829c8147 0x182c08182e30082 0xf7400940418caa)) (q (w 0x216442f88570f62 0x169425d80c08027 0x31644187b71112 0x186c201811b08dd) (w 0x143426e83d51776 0x28d4399871d06b2 0x244448e817b12be 0xc7c25d86fb0e02))) (q (q (w 0x1efc4f1850309ce 0x31401e8893108e 0x732009c0d30026 0x1e5c0b782590506) (w 0x2d3464d893b0332 0x257c51a873306f2 0x1bec38083731a0e 0xc7c2d285030072)) (q (w 0x21dc43e887513c6 0x116c001801310aa 0x1954158862708ba 0x3c020843902c2) (w 0xb0412740138022 0xf7401ec6150073 0x225a020c85f10c6 0x28c69040c58c6a)))) (q (q (q (w 0x1d6410b854111e6 0xc7c18d895f11d6 0x1c6c39084b7095a 0x3044ab8c610e3a) (w 0x28e2d283dd138a 0xeac00183dd018a 0x44001800f07ba 0x229c160801e818b)) (q (w 0x34c06288471132 0x3c008845b0082 0x17c403e401f8026 0x26456b876f0eea) (w 0x1f62d280db0582 0x215443b887d1102 0xc007801f10f2 0x4c008845d08b6))) (q (q (w 0x8ec0ce8a868027 0xb3c42f401f8a66 0x116c02ac0550133 0x67410b81c08223) (w 0x24dc4af88eb0d66 0x12dc256868f0d2a 0x44c18d82b7057a 0x17465680010c8e)) (q (w 0x224c423889900e6 0x3632000c4390006 0x275426e84050686 0x244451a8727083e) (w 0xc6c34886950d32 0x20c0398a470226 0x17742f88c0080bb 0xf3c488895f083e)))))))) (q (q (q (q (q (q (w 0x1741a986910d1e 0x1760398a470226 0x26408883ff0001 0x100c12b400188b6) (w 0x1d6420f821103f2 0x1a54488851311d6 0x44c18d86910d1e 0x20e2d280db148e)) (q (w 0x20a04ccac70849 0x189c03983a9003e 0x116c42a800310ee 0x107a00fc45d1066) (w 0x1a3c488895f153a 0x291c08983530d22 0x1cc06d801f0107 0x21f42d2845b10aa))) (q (q (w 0xc22e800110ee 0x107c01389d4803f 0x1a4434a8911146a 0x21da013c0730132) (w 0x2204088c87900fa 0x442a887d003e 0x4c001845d08b6 0x212000c011001e)) (q (w 0xcb2009c2e30206 0x7e15587db1a0e 0x7c03d81030129 0x10462a84d90006) (w 0x314449404198aa 0x10406d8c550006 0x28a03dc0110002 0x2161ee8a2701b6)))) (q (q (q (w 0x229c4448e4913bd 0x10406d807b010a 0x40c48c55001e 0xd5402a40418022) (w 0x2264423803280ab 0x172019c8a701a6 0x154019405d81b6 0x44007804118aa)) (q (w 0x4c00f40338002 0x26e42788c3c8027 0x216200fc5a50aee 0x4a020c883017a) (w 0x14aa009cc550006 0x1dec0b88af70cfa 0x14dc318896f0e76 0x2b2400940558c2a))) (q (q (w 0x5a2009c0110002 0x21f442a8c550222 0x9c089407b8006 0x2b2403d40838106) (w 0x3c00080330026 0x1cc04140018022 0xce62a888c8027 0xce42548ccd1145)) (q (w 0x1ee2d2845308a2 0x20e008851f0001 0x21644183a910b1 0x116c05740958006) (w 0x442a880830147 0x17442b40af8002 0x1acc4e6405d906e 0xc8c0f786951b16))))) (q (q (q (q (w 0x1f845f581131b76 0x2f603981750196 0xea441580c581a6 0x17604a816100ba) (w 0x3c21c8551015e 0x25600880010106 0x2544e4859d00b9 0x197c041800f0872)) (q (w 0x21d202ec0110002 0x8dc0164005800a 0xb0403a81f10f26 0x215c04387b101a6) (w 0x10e40b080731056 0xb042d0407588ba 0x94124807501b6 0x15440518073000a))) (q (q (w 0x167466a800480eb 0x17403a865f1392 0x20c0008011001e 0x22545e58c108003) (w 0x443888a51b02 0xccc51b84aa800b 0x21c444a833f0f42 0x257c1de400f8002)) (q (w 0x17619f85a50023 0x185c13381430019 0x124437686d70902 0x17436286dd001b) (w 0xcfc1da84690986 0x21c444e884b112a 0x385c14e40758002 0x392a041c09f0356)))) (q (q (q (w 0x1d2043c17f0286 0x22a43e082e30106 0x105c285887f004a 0x76c2dd818a80eb) (w 0x11dc0d58b4f0a7a 0xc4c43040838a0e 0x17426286fb00ea 0x21c40418895076a)) (q (w 0x21fc01288a90002 0x29a03ac8a5000a 0x1e1439c88871c1a 0x1cfc3b7872d0ea6) (w 0x140c02e84690986 0x15dc30a83b506ea 0xb0403c8480812b 0x2294171829704c6))) (q (q (w 0x9d203cc0251152 0x1804138810700b2 0xb542d18297053a 0x1c3c3c388b51236) (w 0x1a3c396815f02fa 0x1f0407a84c50092 0x4438889d00f2 0x222c45280251152)) (q (w 0x34a408440498356 0x254024889480b3 0x9445480751116 0x2274425800510fe) (w 0x160008871114a 0x9444a8d8110fd 0x1d600088711796 0x24c3b4811f1099)))))) (q (q (q (q (w 0x53c04d814d002e 0x5e42580ed10da 0xd9c00b856d021d 0x212c0698491001e) (w 0x21c444a833f113a 0x1b841a740178002 0xe8a03cc38b0702 0xca41f7839f073a)) (q (w 0x11d400780170052 0x28a40bb400f90fe 0x21b41e685cd02e6 0x182427b80f701e2) (w 0x3c430846301b6 0x23ec171807906ce 0x12a423484c50f82 0x169419f83b510fe))) (q (q (w 0x227442588951b02 0x1d445483d108ea 0x3e039800110e2 0x50c3338a3500c9) (w 0x4f4133869502e6 0x34c03987ef021e 0x36b200bc6d70582 0x21b40b9861712fa)) (q (w 0xd9c354801701ee 0x1cc23f84910dda 0x149c03983d1082e 0x227400088710a16) (w 0x2182014c8a51096 0x1854007802906d6 0x229443880751152 0x1df2007c0050002)))) (w 0x6ba014c37512c2 0x1403a88a9001e 0x5914a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,2040039),(2,136355548733493),(3,8560140528398481260584),(4,14631420108),(5,136903627268137),(6,3657741461206406408572260968591984581140824117),(8,124826203070196127621636166),(9,33249371213067273587990548),(10,139104932773974),(11,65965474839641211744702406179523207190),(12,1139543212245614780),(13,1927602769834524742),(14,12618689956779578343455),(15,563012082741321820),(17,4612194981816639914015),(18,2072801),(19,695754342413047159250936471572),(20,37783101291044112863502377),(21,9335169526511141822504),(22,132506252083345),(23,1031448024290336973),(24,9445872480910432190504),(25,1121521666037350500),(26,15504023604),(27,549495785898344527),(28,563017030140821557),(30,68725986951221),(31,1135037413527748797),(32,69521647297970637164560476),(33,2535563674273743340606023753080849),(34,15385147569556372815908),(35,5699666617489774848043847883292680),(36,74962256293719262764638248),(38,12751806599),(39,1121517267924459716),(41,549495785898360911),(42,2535581006945671962366545534197780),(43,3969998169230718473196140661183904215261003817),(44,1261144244769439764),(45,125906028175412),(46,1860055373164896343),(48,1026874047126208553),(51,15090697708023262388265),(53,46691668930474422019047491904574160916),(58,139104864837685),(59,74961222649958416305692692),(61,534855084482396684703740256354),(62,37783101304556011593048117),(63,127008022872199),(64,8322211925),(65,1080990919531610152),(66,8486529211176512299049),(67,54504920050880343117821211092111917093),(68,12483674284),(69,9298239993615932465245),(70,15385147569556373020724),(71,9798992004),(72,1387137825644027909),(75,8892375604549931081892),(76,3394583759515912667144),(77,8301967182756440096913),(82,12685000756),(84,140753662902324),(85,3579091739247999762454),(86,1049443178661462056),(88,7969961830872345886852),(89,1585329197751697495),(90,1153045211477541023),(91,436896997979791391),(92,16980091054),(93,125904013918248),(94,32040334703966707102588948),(95,126458401448087),(96,4058720597063177510932),(97,139100905914420),(98,3911173669917810925609),(100,6308945939),(102,1085494515601571880),(103,9445872497403912134830),(104,1842008532887683078),(108,16980517024),(110,1080989819079786548),(111,1564844),(112,117107988783156),(113,117107988668468),(114,132506251952180),(116,140754468200593),(117,1026939476591665204),(119,9335137998563561824445),(121,11678154804),(124,68727060865109),(126,15369494580),(127,87421308928086),(134,125905154768936),(140,139104396026033),(142,62129319895071),(144,4612194981816908365865),(145,103366039478324),(146,454910295165706260),(147,1044961021926613044),(148,12819341489),(149,1121518367771648213),(150,86441664509200697687007254),(151,126035128835760413234200628),(152,74961592161386415580160210),(156,11544084532),(157,140748159852596),(159,127006344921128),(160,37783101291041914310328400),(165,7637807818416556556438),(168,132506251943988),(170,139104395952180),(174,14227914836),(176,876630),(177,125905222680628),(178,1085491220020134033),(179,9445872497402972512308),(180,138555176222816),(181,1085494519158923462),(182,1139536612289593396),(192,95118829191208),(193,15369158708),(194,3800421137434477232135),(195,90718635196456),(198,125905692565556),(199,520010942143569022035702651878717310582828),(200,125905155432500),(201,9445854494003337920553),(202,1026915284114505769),(203,990910679572586548),(205,1139547611030388777),(207,153942298624008),(208,140753662017576),(209,1139542661952872654),(210,11745419304),(211,1026938377012428841),(212,11208286248),(213,15503515688),(214,12684001320),(217,1035923583015108649),(220,463926292795531286),(221,10921215642202641129513),(226,8855401030164447002676),(230,792724804889280552),(231,1044931881714614312),(233,1044926384022028328),(235,594280740356400289279742648328),(236,3910993502291873857566),(238,16711950460),(239,563010433473847383),(241,1153060609606910004),(249,8265096176869942534240),(251,12751913012),(253,12013690932),(256,139099831173160),(263,12617556020),(267,1720571877149515823),(268,5192893616968577866350577162248368),(269,15238055567002373464151),(270,6247616059698279057990599152410644),(274,68725181546504),(277,999895335282401430),(278,15503605935),(280,53332421566486),(284,218257487446025),(288,13577366650331427348521),(289,118206560108584),(290,968365190423847046),(291,11879702568),(293,1612350795918622807),(295,563017030140821564),(298,15385147560759206051860),(301,16174686248),(304,963857191810539654),(308,1466420),(315,4612194981816639815757),(319,55528894382121),(322,103366039732276),(323,103366039601204),(324,97867541938228),(325,139104865665236),(326,103365100077108),(327,896278454764027972),(328,2150183033198864486649485104529412),(329,4612194981816908365884),(335,4095654600562530680862),(340,4612194981816639873109),(342,633898146455071673535111233710),(343,1044962122311327879),(344,140754200338472),(345,16712081624),(356,210015110283311),(358,12617809972),(360,11007066164),(361,136903559790678),(372,1040429382202810518),(373,12819243060),(376,1117016417478811854),(387,1116996071815430196),(389,7748189982017836973216184903639070),(390,1022572326136232493918474911748),(392,136905372737749),(393,22817726549),(394,8296451425309334873990044362555453),(402,13134536697925339521029),(405,8302007727800557142149),(406,1121518367436087502),(410,125358017388676),(411,139104395599924),(422,226507784724567),(424,1031422181135917108),(428,13209345994085242626116),(432,3948067158065498464297),(435,15053020595190753755202),(440,5839167548),(442,1612350795918647383),(449,114860939934234693262360653),(452,138551150108725),(454,1878069770868858897),(459,53332153065494),(461,136353870675998),(466,11678351510),(469,126451421151299),(470,4501514517374651056198),(471,16979755060),(472,227056735150159),(473,277332120254960645426268094510),(474,62129319952471),(477,16979886132),(480,14648255077280829849604),(481,12617678900),(482,14429708340),(488,62128246087688),(489,12751790132),(492,136905372803112),(493,10067542068),(506,1008887688713732148),(508,1153054008509988904),(509,131956429430928),(516,188022797295635),(520,125906698272808),(521,53332153065480),(525,136904835899432),(526,4787215711312250152694669764755508),(532,117110606028852),(534,1031441424602669108),(537,8597155632980245651604),(539,136905372737751),(542,1121521665903853652),(544,6308945927),(547,9298118361792853803060),(548,436896998315573301),(549,53332153114644),(566,3800421139085556785172),(572,563003285842878486),(576,169333179719730),(586,132506789404712),(590,138552692973661),(592,1080992019110461481),(595,563017030879158366),(597,18790916113),(611,693278462039296963375651954719),(613,886467830881747137868582928404),(623,1085495064686297128),(624,123160269267102),(634,614071458125209349542170599505),(642,487301963791058876397327453678848872620036),(644,140754200436776),(649,15384998935372755279892),(650,562996688168853554),(651,122114716113760614338592774),(652,216195324518252552),(653,3394583760612337287176),(655,16712081448),(666,1878069770600226836),(675,1135043452049481781),(693,51177428028172845766521490408034435078),(695,37782732347147742702239785),(697,15237519568273341603862),(700,1860047125753815062),(704,77380144799411771899371665),(712,1261054628465025046),(718,16712081637),(729,115465919339359775612452942),(734,131957436235982),(738,3579082729299831341076),(739,115459352469611819148615729),(746,9298194909241214246999),(747,633898146713357626210938224800),(763,115154353777909426801123369),(771,454892702174330902),(779,169333179719716),(803,436900847075794964),(818,1769950938648330244),(820,1711436586065559605),(823,1842008532686258180),(827,14352044320389790793794),(829,28790399017),(830,3547445),(832,1085497268072390820),(838,954860989081362564),(841,563003285909987388),(844,3547417),(848,3547421),(849,3547423),(850,3350821),(857,3481897),(859,3547433),(860,14942340130748496445506),(861,124826092304153396034289690),(864,1842030525603495980),(865,23689764886),(867,31133566489221897969254408),(868,436900846270488598),(877,122407871739043814562168848),(884,126035018123768025208995866),(886,14610298737421724516418),(903,3514711),(913,3514721),(920,3449189),(921,3481957),(926,127006345150599),(927,3481959),(934,6003845802397697481859374094794756),(935,9445872508950864920789),(938,11363649245956354228265),(940,3481969),(947,51177427936563469212387987541813526534),(949,4612194980714644938793),(952,1265562076852731924),(953,77380587633869427754893516),(959,188022595969046),(965,463922444504473607),(972,16980090932),(996,9445872495206566863053),(997,1787965338030366724),(999,1860048775423967319),(1000,76171514145662836664967255),(1001,15053034108739421585474),(1005,138553499295951),(1008,270245117116448776),(1010,138552828133500),(1013,68723033915400),(1015,562979093835071496),(1019,436899747228794902),(1036,68725315641375),(1062,136349240836228),(1064,15385147566807594008612),(1070,1585329197751713884),(1078,1842020080779714564),(1101,2251609936497299083896645445173292),(1103,1139547609956532436),(1105,1720443784716410974),(1109,1540287703718486098),(1111,2892057),(1114,210015110283326),(1115,1540282755446382614),(1119,3416421),(1120,34156213174253781957345348),(1121,423386198426435604),(1122,423386198426435592),(1123,463924093771915295),(1124,3383639),(1126,3416445),(1127,563012082741321825),(1130,4612235513113774637133),(1138,1540282755446104086),(1139,47833453682696),(1140,1531274456680013844),(1141,3383679),(1147,141303955292256),(1149,136350247157790),(1150,3137879),(1160,3416405),(1161,549499634189058140),(1166,3449173),(1178,1153060608666992819),(1183,15238051027663786270742),(1187,188022595969055),(1188,3416373),(1199,3383655),(1219,193522436022369),(1220,235853633691745),(1221,3449161),(1228,53332018856004),(1230,18790817812),(1231,4612235510914550038588),(1244,1711436585461653596),(1246,13134568224770857803817),(1247,4612194981816639930455),(1248,1603350193599430733),(1255,193522435891294),(1256,3514697),(1258,180325276237865),(1259,4169401061502011736081),(1261,1612380483202375750),(1265,186923755470933),(1269,27917451272),(1273,1333157301674344456),(1278,153934379532305),(1279,117658348167263),(1281,1477237308465381417),(1289,436899746759098376),(1292,563003285842878534),(1295,140754200223957),(1306,3481929),(1308,414377899525849108),(1311,16980582632),(1317,103365905481887),(1321,188023401275411),(1328,1040435979473903751),(1331,18790817814),(1332,68725987065909),(1335,14020088513050473570349),(1342,563012082607071326),(1357,188023401275423),(1367,226509394722824),(1369,1720442135448969310),(1370,563017030879060050),(1374,140754200305877),(1380,16711950551),(1383,136353871487108),(1384,153941761490952),(1387,68725181661244),(1402,3800443658184345960468),(1423,9445872513900143747260),(1425,1035945576267300947),(1426,1117016417612955807),(1436,127005539614855),(1441,16040476847),(1443,1603411766250586148),(1446,1612349146651205670),(1450,11946737727),(1452,1612345298226176038),(1454,16711950549),(1470,1135032458745126981),(1471,1720443782971244575),(1475,1026909232437641232),(1476,563003286044246078),(1477,11946680470),(1478,14429864095),(1489,633900261816929527805709639773),(1494,5839167519),(1496,1711436585461653564),(1498,193520556703775),(1504,1135025313731870844),(1509,139103723774005),(1520,193520556802079),(1521,123314344747334449559617602),(1528,76170591758970140204089492),(1532,140750106263727),(1533,140750106263711),(1540,180326685523973),(1541,9445818437715709124753),(1550,9445872508951535780027),(1551,1134993975838253151),(1554,22542538801174),(1557,9445872513900143411373),(1560,563003285909766175),(1565,1121517267924459668),(1566,4612194984565821636688),(1569,29058572296),(1573,1585335794821480533),(1575,3800466180030908203016),(1578,16980582616),(1584,4169459609949858037808),(1586,37782510954696409709248534),(1595,972895731307823254),(1597,139104932995301),(1601,1477237308465479748),(1607,139104932782293),(1614,226504764604424),(1618,1603340847884836900),(1623,990910679573217413),(1636,23623114829),(1641,43985162895368),(1652,7010564445374929158231),(1654,131951059804241),(1656,8389304373),(1659,1117020816129425449),(1673,32040297616812779986280454),(1677,563009333559541845),(1678,1860043277261791294),(1683,563010433071169621),(1684,16644177929),(1687,139104932864213),(1689,10367633169961428942868),(1695,68725181661206),(1701,262472003526792244406432153644),(1715,13208332681419164262438),(1718,139104932864215),(1721,262470492037476332790507159556),(1728,62129319977047),(1730,188022327492639),(1736,1720443784716410942),(1745,1860043276791988246),(1750,89471357796387604540751878),(1758,1531277205459083317),(1761,11946786966),(1766,210013029638203),(1775,1153045212417196191),(1776,126035128804232467466305562),(1777,13577312605486631723077),(1787,4612122915425703084052),(1795,1008893737839919200),(1798,14094969864054763257903),(1800,508960090045538324),(1803,136350113390724),(1804,1139547059999383758),(1808,1878091761571389541),(1825,4169428079254102523912),(1833,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696131 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3e1c383811181 0x18541a284c30759 0x361447e88a280cb 0x3a03cc401098a) (w 0x1d4454400f8716 0x378c6414075914a 0x1d044af89d10ea6 0x5cc436409387ae)) (q (w 0x212c0418617002e 0x19f4000889510e2 0x1bb41b3888b0ef6 0x1dbc1d8889d1096) (w 0x105c0008871114a 0x21fc3b58048802f 0x18c43bc87230166 0x44388615000a))) (q (q (w 0x5c03a88a50a16 0x1d430a8631112a 0x34c3b34017800a 0x20c4ea82410682) (w 0x19f444e884b1c1a 0x262c3b788eb0ef6 0x18c43bb87590eea 0x15f400088710c2a)) (q (w 0x20e44588a507ae 0x142c18e89bd0091 0x225400b857d0106 0x2cc43f87750e62) (w 0x185431887790e46 0x21c4452800500ea 0x36c47440178002 0x1dd448e801710c2)))) (q (q (q (w 0x1400088710c62 0x1d200bc0750c2a 0x185a00bc0170582 0x764368866502f2) (w 0xb2415280f705b6 0x1dfc4a38409116a 0x19f446488eb0d76 0x2274425877b0ede)) (q (w 0x21c420384bd0c2a 0xb240ec40498002 0x23244758947116a 0x1243344083897a) (w 0x5c03a8615000a 0x18c4008876e802f 0x21c419f85a50c2a 0x1400b82c10002))) (q (q (w 0x368a002c8a500ea 0x21c2008c68f0bea 0x34c25980011186 0x21c4012887f002f) (w 0xcfc00b40498002 0x5e0008871112a 0x34a402c80110fdd 0x46069800110e2)) (q (w 0x14008825f0059 0x124454801710fe 0x44388895067e 0x21c45e585468023) (w 0xb600880178002 0x1a0429d82f10bad 0xce42a2850702d6 0x5d422284a91116))))) (q (q (q (q (w 0x185c2fa88e502de 0x2f2c45480050902 0x1a444a4800110e2 0x34c087868f1192) (w 0x198c17183f900e6 0x44016887f11f6 0x37da008c137000a 0x4438808101b6)) (q (w 0x107c5d188b6805b 0x1a4434789111192 0x23ec33183f90b22 0x1004171802d10fe) (w 0x21c4008886101b6 0x460008137000a 0x151c12d86590061 0x4417180ed000a))) (q (q (w 0x872016c00110e2 0x302c18c80ef1c32 0x28d42c587a11406 0x222c1e683df1292) (w 0x2f466986910d2a 0x212c32c80d30226 0xcfc1718005113a 0xb4039800110e2)) (q (w 0x44388547112a 0x257c2824017802e 0x1a3c2f9817302e2 0x1cc25587eb0fc2) (w 0xab2016c2c101a6 0x97c6058cf70712 0x16040b28b25005e 0xb43d0809b05e2)))) (q (q (q (w 0x14331889d1096 0x225419f80251152 0x12aa016c00110e2 0x1e8408a84750ee2) (w 0x134404d814b09f6 0x126069800507ce 0x15140a780971649 0x2984174888b013a)) (q (w 0x1f84131816f02ea 0xb0406980050fd6 0xd7c19d86da80b3 0x36b41918c090d56) (w 0x1b2c3598a350e9a 0xbc44581750c2e 0x16040b28b2506fa 0x12417880590142))) (q (q (w 0x1cc01685270582 0x9433188a907f2 0x212c00b887f11f6 0x3b409b80050b86) (w 0x4417180f101ee 0x112200bc00110e2 0xb60008871067e 0x1cec33e856b0a59)) (q (w 0x145428987050be6 0x36c160848f0626 0xfe4017c0810802 0xb443f88fb0cc6) (w 0x22744258895067e 0xb8c07b8137000a 0x5c43088710022 0x123c03b402d8002)))))) (q (q (q (q (q (w 0x218404080db0582 0xb409f800110e2 0x4407682e3002e 0x222c35c85168023) (w 0xac66483970462 0x5e19f889d1096 0x45c1c283cf1ae5 0x4cc09a84dd0236)) (q (w 0x5c45482c10916 0x34c085806300d2 0x3d4002889d1096 0x21c400887c1096a) (w 0x36f446388610002 0x1a84488873f0e36 0x1c2438688c90d32 0x12d444a801d0e22))) (q (q (w 0x443880110f82 0xf0447e85b2802f 0x1ae437680d70ea2 0x1a3c38d83830216) (w 0x86c1cb84790ede 0x6ac066805f0c2a 0x2274425825b092a 0x12d407a80050b86)) (q (w 0x22a429380110f82 0x443880171796 0x2394048830c803b 0x1a4434789491192) (w 0x5c293801d14ce 0x3d400285c31096 0x21c400887c1096a 0x20643e040058002)))) (q (q (q (w 0x22a400088710022 0x16002887f004a 0x178c2f487c91ca5 0x23943aa40118e9e) (w 0x1a4434789491192 0x91c17b80ce802f 0x91c05c401d85f2 0x313a015c2ff0606)) (q (w 0x3782016c07107be 0x22a2024c4bf0236 0x17544534059804a 0xf402fc00310e6) (w 0xf6002800119da 0x1e7c3cd8d810f2d 0xda43b940638f2a 0x8d414b85bd0bfa))) (q (q (w 0xc405c8145034a 0x76171801d05fa 0x15e2018c0ad0061 0x2fc0a283cb0b46) (w 0x139438d803101da 0xac400e84750346 0x195430582e30006 0x138c6218726803b)) (q (w 0x7403984b300d3 0x33b40028001002a 0x257c4ed401d807a 0xd7407686dd053a) (w 0xf842d2833f1c86 0x21f443b886500de 0x56c23082e3003a 0x14001806307f6))))) (q (q (q (q (w 0x33b4034401d8002 0x182c018807303ae 0x400180150caa 0xed44324031800a) (w 0xc401e887d10ee 0x7425481470292 0x14001800102b6 0x224c70887b8803b)) (q (w 0x230a018c0d30006 0x360419f87bf01ea 0x27fc01ec0d30062 0x14000801502a6) (w 0x54c3da4069803a 0x21dc038c3b5098a 0x400a806910fa 0x1a600e80050006))) (q (q (w 0x185443783dd0071 0x402f8a690966 0x1a60348039800a 0x21f443b807110c9) (w 0xc000801d00d2 0x3154002401d800a 0x1bc64e401d803a 0x54c031805d07c2)) (q (w 0x13143da833f0006 0x21dc4328169076a 0x400e803910fa 0x18a00ec0050006) (w 0xb8c074802b13ae 0x360406986550062 0x400a84b30006 0xb40314031800a)))) (q (q (q (w 0xf417180e90056 0xc01888930caa 0x1400080150966 0x1cc6694031803a) (w 0xae32a82e30056 0xac07483e100c5 0x1400180010caa 0x13143da833f01a6)) (q (w 0xc43b887d076a 0xc40028001002a 0xae01c801d803a 0x99c5c5823915a1) (w 0x1b64043828104c6 0x19dc37686a500ce 0x29bc5d884910fa6 0x1b1436e86310c5e))) (q (q (w 0x34c02e876f0d1e 0x130c25e8615067e 0x20cc1608371076a 0xed426287b510f2) (w 0x21940b4800310ee 0x400e802b10fa 0x14d44f5401d800a 0x1f2015c0d300e6)) (q (w 0x21cc5ae8853091e 0x21bc435801510d2 0xc600280030002 0x2d7415883710879) (w 0x1416080010cc2 0xe6002803103ba 0xf6160837110b1 0x1b1436e800d00a9))))))) (q (q (q (q (q (q (w 0xf4442d882b097a 0xdc41da802900ba 0xcfc03982c101a6 0x7745ae8003007a) (w 0x3600280310072 0xbfc18181ff0749 0x12a40ab82e30456 0x3b407a88ab0f7e)) (q (w 0x123c37d8af51192 0x2d7442f84010626 0x77400688930cc2 0x1400180d30062) (w 0x54439400d803a 0x20444f8862802b 0xf54509401d802a 0x19c5f14029890e))) (q (q (w 0xc60398c4f1432 0xe6002851f0019 0x5201ec4b700a5 0xae00280010056) (w 0xac029cb5d10c9 0xe4002800110a6 0x467880148057 0x10f2015c02b000a)) (q (w 0x373468940558b3a 0x1a3c00b81ef11d6 0x181c53385190426 0x12cc220817500e6) (w 0x2e2c131827e802f 0xac07680f50f72 0x342ce88830072 0xaa031c0050006)))) (q (q (q (w 0x220c4478039002e 0x14001800d0b3a 0xc5ae887700c6 0xbb46154017800a) (w 0xa6c14e85fd01be 0x3b45c386c70332 0x167406c88c5005a 0xe4463833f00e6)) (q (w 0x3400286510056 0x18e00b802b0966 0xc2033ca691119 0x18540218047007a) (w 0xa7417187c30f5a 0x231c25988c501da 0x1b1c0cc833f06c2 0x142ce806700e6))) (q (q (w 0xe4259800d0b86 0xc600b80630056 0x20cc43c80c50071 0x34002859d10ea) (w 0x14018801716ba 0xc2ce8084802f 0xc601c800d000a 0x10040c2833f005d)) (q (w 0x1674442402f81b6 0x10c184802e8087 0x15406d812508da 0xe400680050062) (w 0x600b80010056 0x160018b5d10ed 0x31da006c02510e5 0x180403f40178672))))) (q (q (q (q (w 0x137c0e78245055e 0xae0d5849504b6 0x2401f84cd0431 0x60c2168bc08013) (w 0x4341dd402f84d2 0x6345fc80888063 0x24d432185f9083a 0x4643cc8c1d163e)) (q (w 0xe6000858b0cb2 0xba01fc00b0161 0xd444a402f8002 0xeec0c880dc8087) (w 0xbc01c80478002 0xc60008030805f 0x107432380c70865 0x11d42fc85fb0966))) (q (q (w 0x640f189350022 0x1e642c586590232 0x46000802510fe 0x22940008d810085) (w 0x21fc23280310022 0xbc4548871004a 0x5a43e888968023 0xbc00880150006)) (q (w 0x30c11480068033 0x9a420880bb038a 0x49c000841b021a 0x44017841b18f6) (w 0x2e2a003c0010032 0x1efc13488c501da 0x1cc1da833f118e 0x67a018c0010966)))) (q (q (q (w 0x2dc3dc84e3115e 0x12cc018889307ba 0xc600080730006 0x381c0fb82e702d9) (w 0x13143da8269085a 0xc443e8877076a 0x54001800718f6 0x640088d2f005e)) (q (w 0x83c0e240078002 0x1e642ce83af01fa 0x11fc02440118002 0x3441b34019880e) (w 0x7ec0708288805f 0x4a402640318002 0xe60d481cf03a6 0x29402682470399))) (q (q (w 0x6a4208810d01fa 0xc4216884d0002 0x10e0008269021a 0x16c6e1842d159d) (w 0x126000826910e2 0x1e2c064802f0c8d 0x12cc01e8a190052 0x185419f80730916)) (q (w 0x54447387c0805f 0x27cc0b1404d8002 0x385c1bf82910042 0x1b743e08a0313aa) (w 0x17425e84c50d5a 0x13445283b507a2 0x105c285802f10fe 0x1cc425889d000e)))))) (q (q (q (q (q (w 0x2254024833f0086 0x4134842d006a 0x267c475830a8043 0x273c055871b01ea) (w 0x12cc01e8a190052 0xa6245833f0c2a 0x23a017c6c3130d 0x43420880310072)) (q (w 0xc60008269085a 0xc201cc59d0041 0xfa018c0210836 0x1b2201ec00104d2) (w 0x60c07680ff13fe 0xe401e886f07ba 0x84134842d0062 0x3b4017403d8002))) (q (q (w 0xf422d886f0306 0x8401c8031000e 0x231c3df402f8002 0x262435a403d9126) (w 0x3ec0b781bf007a 0xa5c04782d10332 0x3f40c183d3038a 0xe4017843900e6)) (q (w 0x9a42168003000e 0x1e00080310042 0x4134845b007d 0xbc0038052805f) (w 0x84134842d0062 0x6645aa402f8002 0xf65ae887c8063 0x381c1da84c50f69)))) (q (q (q (w 0x140178b5d0306 0x9a42168039007a 0x160008021000e 0x1a4403582c304a9) (w 0x16940604007890a 0xbe04080148043 0x43d1813b0f85 0xf600082848073)) (q (w 0xa1a01fc0010511 0x414640438002 0x14e00080e08093 0x9a202ac00101c5) (w 0x43cc405d8002 0x19e00082cc80c7 0xb42034c00103ed 0x4107406b8002))) (q (q (w 0x1c600080a480df 0xc1a03ac0010151 0x41a840778002 0x216000839a80fb) (w 0xeea043c001075d 0x41e140898002 0x25600080ea8123 0xf4a030c00100c1)) (q (w 0x409140978002 0x27600082ea8137 0xfd204fc00107b5 0x407240a38002) (w 0x29e0008166814b 0x10a2054c00101e5 0x407e40ad8002 0xd60008034815f))))) (q (q (q (q (w 0x111a059c0010271 0x419b40b78002 0x2f600081548177 0x16a05fc001025d) (w 0x41e2405b8002 0x30e00081968183 0x542046c0010119 0x40c140c58002)) (q (w 0x32e00081868193 0x1042066c0010301 0x406e40cf8002 0x34e000820081a3) (w 0x90a06bc0010341 0x40d640d98002 0x35424780128003 0x5a445440138b4a))) (q (q (w 0x100c08d86e881b7 0x37630d84c108fa 0x2252070cac910c1 0xbc14540e39592) (w 0xb4c438402f8fca 0x100469f802e81cb 0x406740e990e2 0x3ae154887e819f)) (q (w 0x3be15a816f00cd 0x267c06382b50085 0x174259844b0906 0x2182021c0810c2a) (w 0x127461840f1800a 0x1dc15a80631152 0x21fc0578069020a 0x1de00288710f82)))) (q (q (q (w 0x9c2f887411acd 0x267428d867b1472 0xd444a80cf00e6 0x35401288a9091e) (w 0x1a414b80ed0332 0x5840788077015e 0x3d4074402780ba 0x9c21c88610f82)) (q (w 0x3044294027800a 0x2144384077800a 0x21fa074c027026e 0x3a401380c50086) (w 0x6ea021c00510c2 0x1f3c0338d4b0b8e 0xb0c2be86b711d6 0x1c1437d82b50576))) (q (q (w 0x55c1898ad7156a 0x185402188a501d6 0x22544258027019e 0x10e4017889d006a) (w 0x3a400288610802 0x229c003810a804f 0x21f406a804700e6 0x142c42f886f108e)) (q (w 0x3b42ce80cf000a 0x218a003c0270192 0x2154023849d0046 0x1442c88530f62) (w 0x9c2ce8007006a 0x31c24e80208047 0x1f40b48c1f112e 0x1400a80d1008e)))))))) (q (q (q (q (q (q (q (w 0x1674003803500ba 0x42a010c023004e 0x31c24780731a66 0x344037807d056a) (w 0x3b42ce80cf00ba 0x349a021c0270192 0x21a443285a513fe 0x8401180350086)) (q (w 0x4c4374007800e 0x2b24006885310d2 0x33c01a8005000e 0x1e0b080270b3a) (w 0x1dd44af891d0995 0x31c24786310ede 0x1f42d28615056a 0x21a4017886f00de))) (q (q (w 0x1c5c6807701fe 0x3242ce8035000a 0x9c05782970332 0x5bc612400780ba) (w 0x324076826100d6 0x33c02e82970332 0x1c21c80af012e 0x21f404585c48027)) (q (w 0x3b42ce800510be 0x31c00384390022 0x4c07d808f00fa 0x17405780970192) (w 0x15cc1a64021804e 0x3b401a885910aa 0x443f280210192 0x1c0028439004e)))) (q (q (q (w 0x1bc15a800706e2 0x32400980fb011e 0x2d2002c0af012e 0x16c00980050cc2) (w 0x17414b81b30442 0x2bc04b80cf006a 0x26c0474005804e 0x1540474007815a)) (q (w 0x32c01f401180a6 0x32c024401380aa 0x36400080068043 0x154010402380ba) (w 0x26c3464021811e 0x18c02e808701a6 0x860568020804f 0xbe16182bb0d81))) (q (q (w 0x22940c7802b1129 0x3744af88eb0576 0x1c6c61885830aee 0x312c2418d1b0e3a) (w 0x8c25d886111aa 0x185444e884b010a 0x1443f88a91116 0x14438887f00c2)) (q (w 0x21c401180268057 0x1443f80610056 0xa6c0d480108057 0xcd408084e0806b) (w 0x4ac3ed832c807f 0x2f8406087be8087 0x22c18f80bf0e3a 0x21f4444802310be))))) (q (q (q (q (w 0x11e002851f114e 0x1384080828f18ed 0x13c0088319066a 0x116c2058c3b195e) (w 0x12600280430952 0x1c8c08080170035 0x217426a8bf1016e 0x11d43ed84710282)) (q (w 0x12a422d840b0092 0x129a00bc3dd0086 0x29f444b401b8aee 0x10c25480171106) (w 0x1401580470006 0x218c5be8998802f 0x23ac10b4043800a 0x1c6c630802f12be))) (q (q (w 0x15941b38987049e 0x30f401b8277095a 0x18541ee85a50282 0xf741d580430082) (w 0x11c0018017093a 0x4200bc0050056 0x13c095807b007e 0x102c22d8c3b195e)) (q (w 0x7c23a81f3000a 0x21d443b81690a06 0xac0018047002e 0x323c0134011800a) (w 0x21ba008c02b0022 0x233c008802b0a3e 0x54072886710ca 0x46002802b0022)))) (q (q (q (w 0x39a00ac1fd0329 0x4200bc08700de 0xbe002802780c2 0x2e031800b002d) (w 0x27043e586f707c9 0x1ccc0858359064a 0x1c0434c895f146a 0x278c04c87050df6)) (q (w 0x5a40ad848f0142 0x30400580750f6a 0x1cc42a831f01aa 0x21f4281865f143e) (w 0xbc43a883310ee 0x14008802b0006 0x5e2508a3e8017 0x215201bc0050335))) (q (q (w 0x26e423a812b091e 0x4842bb84a90bee 0x21dc2d2803702d2 0x2c2e1802f10ea) (w 0x14008802b0006 0x2c01388648017 0x2e4010400b800a 0x1fda008c1a50352)) (q (w 0xbf43e082d501ea 0x2f405d8bfb08ea 0x229445480630cb2 0xb0c44d40278016) (w 0x2e2448980ab0546 0x122c1188c6511aa 0xa7a015c6150966 0x2e2407a82a30586)))))) (q (q (q (q (q (w 0x122c01586931226 0x1854425889d1116 0x1400584b3004e 0x4406980b2804f) (w 0xae28f88a70023 0xbe05e842b010d 0xce002888d0066 0x347404880f5155d)) (q (w 0xb416a82ed0072 0x1cc259889719d2 0xacc03a802f00ba 0xb6019865f0006) (w 0xac0168017114d 0x10e400e80050006 0x37a00ec00b004e 0x46748067019a))) (q (q (w 0x147c444889300ba 0xae00280030966 0x1cc41b80291105 0x81c2f2402d800a) (w 0xbb406f83cd00ce 0x33a462785a3013a 0x1d402e84b303be 0xaec041402f8cbe)) (q (w 0x1c6c10f83b30586 0x273c5c489130d26 0xbc41d888f0916 0x185425988d50826) (w 0xc015802d00e6 0x211c0148892805b 0xc0158073005a 0x760058027003a)))) (q (q (q (w 0x572013c0051115 0x4445440299b02 0x360400888968057 0x74005802b0006) (w 0x29c17a84f48023 0x1f0438d8475176a 0x12c028893f0fee 0x6c416a82e301da)) (q (w 0x174259873d1672 0x360444a402b8112 0x6540ed81fd0056 0x18c044809b000e) (w 0x74005805d1152 0x17a015c0050022 0xc00b85c30872 0x170c00580110056))) (q (q (w 0x9a008c005003a 0x2c00bc4b30036 0x9e0088615003a 0x1425989bf1105) (w 0x185401380030036 0x7400584b30022 0x2c04080288023 0x5a013c011003a)) (q (w 0x2c00e80270c2a 0x215c1548882802f 0x5c001801b000a 0x7400880270c2a) (w 0x2f2008c00b0966 0x21f405182b30856 0x5e008887f1102 0xd9c6048a530cdd))))) (q (q (q (q (w 0x24c01d89d10e1e 0x8426184bd0e82 0x12841da824b067e 0x169447b80630c16) (w 0x21dc28180170b86 0x21d4440887f0006 0x4443c88330016 0xd404f4017800a)) (q (w 0x4443f401b80ba 0x6641718296803b 0x257c54d8b590f6a 0x2c00888751192) (w 0x1ed2010c00500ba 0x17407680f51716 0x5bc5a385e4804f 0x2a4035824d1686))) (q (q (w 0xf34013810b018e 0x1a3c36e872d13aa 0x17428f80730042 0x197c43b8503067e) (w 0x2c43e801d0006 0x76002801110ea 0x23ac5a680311b21 0x21dc2d2801712be)) (q (w 0x17400e88750006 0x86002801110fe 0x1cb45d880ef1949 0xc43b80210ede) (w 0x5c00e857710fe 0x5e002801110ea 0xc43b80270371 0x215443a800b10fe)))) (q (q (q (w 0x2e0028011002e 0x2c43384371115 0x215a008c0051112 0x3143db8b5d175a) (w 0x222c00588890022 0x9406d4011800a 0x89200bc00b09b2 0x2200ec861063e)) (q (w 0x30c19582f70926 0x254058809b00aa 0x34a400e840b08b2 0x17433180a502b2) (w 0x5c31380110016 0x260058437000a 0x182c55e81a707b1 0x2c43880050cba))) (q (q (w 0x2b2400540098012 0x2600488a510de 0x76005866301ad 0x17c419d838d00ad) (w 0x22fc00c88c90886 0x27f402686910d1e 0x22a40ac87a100da 0x3d4012866300ea)) (q (w 0x4400587c1098a 0x212c44e801d0012 0x142200cc00b018a 0x7600580190cba) (w 0xc7c004856f0101 0x2eb43dc40218022 0xc4421e8021018a 0x2c00c8003003a))))))) (q (q (q (q (q (w 0x6600280090872 0x2d74005401d914a 0x1a2012c01d0043 0x3b407a87bf05c6) (w 0x224c012885f0372 0x2400c801d0006 0x3e43d840098022 0x36c6b680588023)) (q (w 0x3600584d9001a 0x660028ac91115 0x8c00ec0f901c1 0x8e004800b0032) (w 0x9620584590261 0x3840468691098d 0x26e423a800f004a 0x140c09085f70952))) (q (q (w 0x8c2bb81610b4a 0x212c04280190012 0x8e005800d1592 0x1fc03880070039) (w 0x6401180e3045a 0x24006800b00ba 0x3e45ae88528033 0x21c40048867001a)) (q (w 0x3600280190016 0x26c01e80151495 0x2ad200ac00500ba 0x2ad200cc8610802) (w 0x2a00ec8591646 0x3884033402380b2 0xa4c55982b50f02 0x2401185770c2a)))) (q (q (q (w 0x2ec2012c0051116 0x1d4c3c28367062a 0x1cfc00784bd119a 0x7c012873b12be) (w 0x1694032850306ea 0x1854425889d001a 0x2444580230aee 0x4b44dc400f800a)) (q (w 0x1e0435188cd1762 0x1f045bf84c50f12 0xa5c0768e1705aa 0x3c44a81ab0036) (w 0x222c02e800d0026 0x4e00280090046 0x8c2bb86151569 0x2184200888b0012))) (q (q (w 0x4e002800d0026 0x1a8c428812d0089 0xb545bf87890f02 0x19c003816f0e7a) (w 0x131407a822d00e2 0x24445857700ba 0x3c44a800d0046 0x1c400a4007800a)) (q (w 0x2c26c88fb045a 0x3c44a801300ba 0x15dc00c80070f82 0x2444580230c2a) (w 0x1eda003c005001a 0x2442b888300f2 0x5c0038003001a 0x84003400f800a))))) (q (q (w 0x3408e80088027 0x4c008800e802b 0x72008c0170012 0x3c2bb8011002a) (w 0xc00684390026 0x2400b8615000e 0x41718dde801b 0x34003800b0cc2)) (q (w 0x2c33081928003 0x1c00180090b86 0x50002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h92 h96 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696131 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨(R u14 Z262 14),Z4139,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1313 u58 58),Z2340,Z3372⟩,⟨Z556,(R u96 Z1656 96),Z2488,Z3712⟩,⟨Z920,(R u37 Z1907 37),Z2770,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1447,(R Z2377 u78 78),Z3458⟩,⟨Z660,(R u36 Z1727 36),(R Z2591 u122 122),Z3761⟩,⟨(R Z957 u27 27),(R u101 Z1941 101),Z2804,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1195,(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨(R u65 Z447 65),(R u14 Z1519 14),(R u63 Z2398 63),Z3525⟩,⟨(R Z748 u16 16),(R u36 Z1774 36),(R Z2645 u123 123),Z3791⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1996 101),(R Z2858 u127 127),(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4121 u60 60),(R u12 Z149 12),(R u12 Z149 12)⟩,Z1231,(R (R Z2271 u76 76) u100 100),(R u96 Z3309 96)⟩,⟨Z495,(R u96 (R u91 Z1584 91) 96),(R (R Z2459 u16 16) u64 64),Z3654⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1876 37),(R Z2699 u100 100),Z3833⟩,⟨(R u85 Z1066 85),(R u36 Z2030 36),Z2906,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u57 Z2080 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z292,Z4144,Z292,Z292⟩,(R (R Z1338 u92 92) u122 122),(R u14 Z2344 14),Z3399⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u37 (R u1 Z1666 1) 37),Z2537,Z3718⟩,⟨Z924,(R u37 Z1911 37),Z2778,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2154,Z3166⟩,⟨⟨Z401,(R Z4165 u60 60),Z401,Z401⟩,(R u85 Z1475 85),Z2382,Z3501⟩,⟨(R (R Z668 u69 69) u78 78),Z1755,(R (R Z2615 u52 52) u59 59),Z3773⟩,⟨(R u91 Z970 91),(R u37 Z1960 37),Z2813,Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,Z2198,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,Z2409,Z3566⟩,⟨Z760,Z1808,Z2677,Z3817⟩,⟨Z1028,(R u101 Z2000 101),(R (R Z2880 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4126,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),Z3322⟩,⟨(R (R Z508 u76 76) u78 78),(R u91 Z1596 91),Z2467,Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,Z2911,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u121 Z2102 121),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z326 u5 5),Z4149,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1379 91),(R u14 Z2349 14),Z3433⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨Z929,(R u101 Z1933 101),Z2793,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R Z2166 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨Z405,(R u85 Z1493 85),Z2387,Z3510⟩,⟨(R (R u14 Z692 14) u16 16),(R Z1759 u100 100),(R Z2620 u59 59),Z3778⟩,⟨(R u91 Z982 91),(R u37 Z1971 37),(R u63 Z2824 63),Z3970⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1221,(R Z2219 u123 123),Z3301⟩,⟨(R u14 (R u12 Z470 12) 14),Z1544,Z2417,Z3608⟩,⟨Z776,(R Z1815 u100 100),Z2684,Z3824⟩,⟨Z1038,(R u36 Z2017 36),(R (R Z2885 u52 52) u64 64),Z3992⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4130 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2304 101),Z3328⟩,⟨(R u12 Z516 12),(R u96 Z1640 96),Z2474,Z3670⟩,⟨Z894,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R u21 Z1080 21),Z2053,(R u57 Z2926 57),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4040,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1140 21),Z2122,(R u57 Z3112 57)⟩,⟨⟨Z334,Z4154,Z334,Z334⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2366,Z3439⟩,⟨(R u14 Z621 14),Z1712,Z2583,Z3756⟩,⟨Z936,(R u101 Z1937 101),Z2798,Z3910⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,Z1188,Z2170,Z3204⟩,⟨(R u65 Z434 65),Z1507,Z2391,Z3517⟩,⟨Z735,Z1765,Z2639,Z3784⟩,⟨Z992,(R u101 Z1986 101),Z2842,Z3974⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1225 96),Z2250,(R u96 Z3305 96)⟩,⟨(R u12 Z474 12),(R u63 Z1573 63),Z2435,Z3632⟩,⟨(R u96 Z823 96),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2694 u100 100),Z3829⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2024 36),Z2894,Z3998⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4135,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1309 u28 28),Z2332,Z3335⟩,⟨(R Z538 u27 27),(R u96 Z1652 96),Z2484,Z3694⟩,⟨Z900,(R u101 Z1901 101),Z2765,Z3878⟩,⟨(R u21 Z1085 21),(R Z2060 u100 100),(R u121 Z2939 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨(R Z270 u5 5),Z4141,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1314 u28 28) u58 58),Z2341,Z3384⟩,⟨(R u91 Z557 91),(R u96 (R Z1657 u92 92) 96),(R u57 Z2490 57),Z3713⟩,⟨Z921,(R u37 Z1908 37),Z2771,Z3883⟩⟩,⟨⟨⟨Z61,Z4045,Z61,Z61⟩,(R u85 Z1157 85),(R Z2142 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z369,Z4159,Z369,Z369⟩,(R u21 Z1449 21),(R Z2378 u78 78),Z3467⟩,⟨Z663,(R u36 Z1728 36),(R Z2592 u122 122),Z3762⟩,⟨(R Z962 u27 27),Z1957,Z2806,Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨(R u65 Z449 65),(R u14 Z1520 14),(R u63 Z2399 63),Z3545⟩,⟨Z751,(R u36 Z1775 36),(R Z2646 u123 123),Z3792⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1997 101),Z2859,Z3979⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4122,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1235,(R (R Z2273 u76 76) u100 100),(R u96 Z3310 96)⟩,⟨Z505,(R u96 (R u91 Z1585 91) 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3656⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1880 37),Z2700,Z3835⟩,⟨(R u85 Z1068 85),Z2031,Z2907,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u121 Z2093 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4145 u60 60),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R Z1339 u122 122),(R u14 Z2345 14),Z3401⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u37 (R u1 Z1672 1) 37),Z2541,Z3719⟩,⟨Z925,(R u37 Z1913 37),Z2790,Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4081,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2156,Z3178⟩,⟨Z402,(R u85 Z1481 85),Z2383,Z3505⟩,⟨(R (R Z669 u69 69) u78 78),Z1756,(R (R Z2616 u52 52) u59 59),Z3774⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),(R u63 Z2814 63),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4097 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1216 96),Z2200,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u12 Z462 12),(R u96 Z1537 96),Z2412,Z3568⟩,⟨Z771,Z1811,Z2678,Z3820⟩,⟨Z1031,Z2009,(R (R Z2881 u52 52) u64 64),Z3984⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4127,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u121 Z1268 121),(R u37 Z2284 37),Z3323⟩,⟨(R (R Z511 u76 76) u78 78),(R u96 Z1634 96),Z2468,Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z1076,Z2047,(R u57 Z2923 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u121 Z2106 121),Z3105⟩,⟨⟨Z331,Z4150,Z331,Z331⟩,(R u91 Z1381 91),Z2356,Z3434⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u52 52) u58 58),Z3733⟩,⟨Z930,(R u101 Z1934 101),Z2794,Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R Z2167 u122 122),(R Z3183 u58 58)⟩,⟨(R u1 Z408 1),Z1496,(R u63 Z2388 63),Z3512⟩,⟨(R (R u14 Z694 14) u16 16),(R Z1760 u100 100),Z2623,Z3780⟩,⟨Z985,(R u37 Z1974 37),Z2829,Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1222 96),(R Z2220 u123 123),Z3302⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1551 u78 78),Z2426,Z3611⟩,⟨(R u96 Z811 96),(R u36 Z1819 36),Z2686,Z3826⟩,⟨(R Z1039 u92 92),Z2019,Z2886,Z3995⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4131,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1288,Z2325,Z3331⟩,⟨(R u12 Z517 12),(R u96 Z1641 96),Z2480,Z3672⟩,⟨Z897,(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R u21 Z1081 21),Z2057,(R u57 Z2927 57),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),Z2126,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z335,Z4155,Z335,Z335⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2367,Z3452⟩,⟨(R u14 Z622 14),(R u36 Z1723 36),Z2586,Z3758⟩,⟨Z942,(R u101 Z1938 101),Z2799,Z3911⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,Z1189,Z2181,(R Z3205 u122 122)⟩,⟨(R u65 Z437 65),(R u14 Z1510 14),(R u63 Z2392 63),Z3519⟩,⟨Z736,(R u36 Z1770 36),(R Z2641 u123 123),Z3786⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1987 101),Z2851,Z3975⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1226 96),Z2252,(R u96 Z3306 96)⟩,⟨(R u12 Z475 12),(R (R Z1574 u27 27) u32 32),(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨(R (R Z825 u76 76) u78 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2696 u100 100),Z3830⟩,⟨(R u85 Z1060 85),Z2025,Z2897,Z3999⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4136,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1310 u28 28) u58 58),(R u14 Z2333 14),Z3337⟩,⟨(R u91 Z550 91),(R u96 (R Z1653 u92 92) 96),Z2485,Z3707⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),Z2766,Z3879⟩,⟨(R u21 Z1086 21),(R Z2062 u100 100),(R u121 Z2940 121),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z286,Z4142,Z286,Z286⟩,(R (R Z1336 u92 92) u122 122),(R u14 Z2342 14),Z3385⟩,⟨(R u91 Z558 91),(R u96 (R Z1658 u92 92) 96),Z2511,Z3715⟩,⟨Z922,(R u37 Z1909 37),Z2776,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨(R Z378 u16 16),(R Z4162 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1461 21),(R Z2379 u78 78),Z3496⟩,⟨(R (R Z665 u69 69) u78 78),Z1732,(R Z2593 u122 122),Z3763⟩,⟨(R u91 Z967 91),Z1958,(R u63 Z2811 63),Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1206 u32 32),(R (R Z2194 u44 44) u59 59),(R u63 Z3225 63)⟩,⟨Z455,(R u96 Z1527 96),(R u63 Z2401 63),Z3563⟩,⟨Z755,Z1782,Z2674,Z3810⟩,⟨Z1019,(R u101 Z1998 101),Z2862,Z3981⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4124,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u57 Z1242 57),(R (R Z2274 u76 76) u100 100),Z3319⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1587 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3658⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1885 37),(R u37 (R u21 Z2710 21) 37),Z3837⟩,⟨(R u85 Z1069 85),Z2035,Z2909,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z305,Z4146,Z305,Z305⟩,(R (R Z1340 u92 92) u122 122),Z2346,Z3427⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u52 52) u58 58),Z3721⟩,⟨Z927,Z1931,Z2791,Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4082,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2161,(R (R Z3179 u58 58) u64 64)⟩,⟨Z403,(R u85 Z1482 85),(R u63 Z2385 63),Z3508⟩,⟨(R u14 Z681 14),Z1757,(R (R Z2618 u52 52) u59 59),Z3775⟩,⟨(R u91 Z979 91),(R u37 Z1969 37),(R u63 Z2815 63),Z3967⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4098 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1217 96),Z2205,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u12 Z463 12),(R u96 Z1539 96),Z2413,Z3569⟩,⟨Z773,(R Z1813 u100 100),Z2680,Z3821⟩,⟨(R Z1036 u92 92),Z2011,(R Z2882 u52 52),Z3990⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4128,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3325⟩,⟨Z512,(R u96 Z1635 96),Z2470,Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨(R u21 Z1077 21),Z2051,(R u57 Z2924 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2112,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z332,(R Z4151 u60 60),Z332,Z332⟩,(R u91 Z1384 91),Z2358,Z3436⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),Z2579,Z3735⟩,⟨Z932,(R u101 Z1935 101),Z2796,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R Z2168 u122 122),Z3192⟩,⟨(R u1 Z417 1),Z1500,Z2389,Z3514⟩,⟨(R (R u14 Z697 14) u16 16),(R Z1761 u100 100),Z2630,Z3782⟩,⟨Z989,Z1983,Z2838,Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1223 96),(R Z2221 u123 123),(R u96 Z3303 96)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1553,(R Z2432 u127 127),Z3613⟩,⟨Z812,(R u36 Z1822 36),Z2688,Z3827⟩,⟨(R Z1040 u92 92),(R u36 Z2022 36),Z2887,Z3996⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,Z1293,Z2329,Z3333⟩,⟨(R u12 Z519 12),(R u96 Z1642 96),Z2482,Z3680⟩,⟨Z898,(R u101 Z1896 101),Z2753,Z3876⟩,⟨(R u21 Z1082 21),(R Z2058 u100 100),(R u57 Z2928 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R (R Z2138 u44 44) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z349 u69 69),(R Z4156 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2369,Z3454⟩,⟨(R u14 Z628 14),(R u36 Z1724 36),(R Z2588 u122 122),Z3759⟩,⟨Z943,(R u101 Z1939 101),Z2802,Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1192,Z2183,(R Z3206 u122 122)⟩,⟨(R u65 Z441 65),(R u14 Z1517 14),(R u63 Z2394 63),Z3521⟩,⟨Z737,(R u36 Z1771 36),(R Z2642 u123 123),Z3787⟩,⟨(R Z1012 u52 52),(R u101 Z1988 101),(R Z2853 u127 127),Z3976⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1227,Z2255,Z3307⟩,⟨(R u14 Z476 14),(R u96 (R u91 Z1580 91) 96),(R (R Z2457 u16 16) u44 44),Z3652⟩,⟨Z830,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2697 u100 100),Z3831⟩,⟨(R u85 Z1062 85),(R u36 Z2028 36),Z2900,Z4000⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4137,(R u14 Z258 14),(R u14 Z258 14)⟩,(R (R Z1311 u28 28) u58 58),(R u14 Z2336 14),Z3339⟩,⟨(R u91 Z554 91),(R u96 (R Z1654 u92 92) 96),Z2486,Z3708⟩,⟨Z903,Z1905,Z2767,Z3880⟩,⟨(R u85 Z1103 85),(R Z2063 u100 100),(R u121 Z2941 121),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u57 Z2076 57),Z3095⟩,⟨⟨Z289,Z4143,Z289,Z289⟩,(R (R Z1337 u92 92) u122 122),Z2343,Z3395⟩,⟨(R Z560 u76 76),Z1659,(R u121 Z2516 121),Z3716⟩,⟨Z923,(R u37 Z1910 37),Z2777,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2144,Z3158⟩,⟨⟨Z400,Z4163,Z400,Z400⟩,(R u21 Z1464 21),(R Z2381 u78 78),Z3500⟩,⟨(R (R Z666 u69 69) u78 78),Z1737,Z2594,Z3764⟩,⟨Z969,(R u37 Z1959 37),Z2812,Z3962⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1213 96),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z459,(R u96 Z1530 96),(R u63 Z2402 63),Z3564⟩,⟨Z757,Z1785,Z2675,Z3816⟩,⟨Z1022,(R u101 Z1999 101),Z2863,Z3982⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4125,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1245 57),(R (R Z2275 u76 76) u100 100),Z3321⟩,⟨(R (R Z507 u76 76) u78 78),(R u91 Z1591 91),Z2465,Z3660⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨(R u85 Z1073 85),Z2045,Z2910,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u121 Z2100 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z323 u5 5),Z4148,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u91 Z1378 91),(R u14 Z2348 14),Z3432⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨Z928,(R u101 Z1932 101),Z2792,Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),(R Z2164 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨Z404,(R u85 Z1488 85),Z2386,Z3509⟩,⟨(R u14 Z690 14),Z1758,(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨(R u91 Z980 91),(R u37 Z1970 37),(R u63 Z2823 63),Z3968⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1219 96),(R Z2217 u123 123),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u14 Z465 14),(R u96 Z1541 96),Z2415,Z3570⟩,⟨Z775,(R Z1814 u100 100),Z2682,Z3823⟩,⟨(R Z1037 u92 92),(R u36 Z2016 36),(R (R Z2884 u52 52) u64 64),Z3991⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4129,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u121 (R u91 Z1274 91) 121),Z2299,Z3327⟩,⟨(R u12 Z513 12),(R u96 Z1636 96),Z2471,Z3668⟩,⟨Z883,(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨(R u21 Z1078 21),Z2052,(R u57 Z2925 57),Z4010⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u21 Z1133 21),Z2117,(R u57 Z3111 57)⟩,⟨⟨Z333,Z4152,Z333,Z333⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2361,Z3437⟩,⟨(R u14 Z619 14),(R u101 (R u65 Z1704 65) 101),Z2580,Z3737⟩,⟨Z934,(R u101 Z1936 101),Z2797,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R Z2169 u122 122),Z3193⟩,⟨Z429,(R u14 Z1506 14),(R u63 Z2390 63),Z3515⟩,⟨Z724,(R Z1762 u100 100),Z2636,Z3783⟩,⟨Z990,(R u101 Z1985 101),Z2839,Z3973⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1224,(R Z2222 u123 123),Z3304⟩,⟨(R u12 Z473 12),(R u63 Z1569 63),(R Z2434 u127 127),Z3620⟩,⟨(R u96 Z813 96),(R u36 Z1825 36),Z2691,Z3828⟩,⟨(R Z1041 u92 92),(R u36 Z2023 36),Z2888,Z3997⟩⟩,⟨⟨⟨Z179,Z4134,Z179,Z179⟩,Z1296,Z2330,Z3334⟩,⟨(R u12 Z521 12),(R u96 Z1646 96),Z2483,Z3691⟩,⟨Z899,(R u101 Z1898 101),Z2764,Z3877⟩,⟨(R u21 Z1083 21),(R Z2059 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4043,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R Z352 u69 69),(R Z4157 u60 60),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u91 Z1393 91) u123 123),Z2372,Z3456⟩,⟨Z657,(R u36 Z1726 36),(R Z2589 u122 122),Z3760⟩,⟨Z946,(R u101 Z1940 101),Z2803,Z3914⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1194,Z2188,(R Z3207 u122 122)⟩,⟨(R u65 Z443 65),Z1518,Z2395,Z3524⟩,⟨(R Z747 u16 16),(R u36 Z1773 36),(R Z2644 u123 123),Z3789⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1995 101),(R Z2856 u127 127),Z3977⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,(R u96 Z1228 96),Z2261,(R u96 Z3308 96)⟩,⟨(R u14 Z478 14),(R u96 Z1582 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3653⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2698 u100 100),Z3832⟩,⟨(R u85 Z1064 85),(R u36 Z2029 36),Z2901,Z4001⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4138 u60 60),(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z1312 u28 28) u58 58),(R u14 Z2339 14),Z3341⟩,⟨(R u91 Z555 91),(R u96 (R Z1655 u92 92) 96),Z2487,Z3710⟩,⟨Z906,(R u37 Z1906 37),Z2768,Z3881⟩,⟨(R u85 Z1104 85),Z2064,(R u121 Z2942 121),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
