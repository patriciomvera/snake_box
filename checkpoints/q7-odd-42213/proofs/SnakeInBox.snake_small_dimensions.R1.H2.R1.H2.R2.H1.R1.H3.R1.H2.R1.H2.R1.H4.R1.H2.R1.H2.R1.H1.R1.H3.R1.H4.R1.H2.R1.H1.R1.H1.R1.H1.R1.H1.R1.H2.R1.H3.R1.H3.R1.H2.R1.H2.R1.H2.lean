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
private def s2696131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176596) (lf 57349) (lf 57349)) (lf 7315267629) (lf 1080987069898670284) (lf 132507057856721)) (node (lf 112709673787525) (lf 1482805) (lf 6376087635) (lf 7382745150)) (node (lf 14429642899) (lf 17248526513) (lf 6510313552) (lf 3178833)) (node (lf 95119098552453) (lf 1794255) (lf 1080992019110461608) (lf 14227767331))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 1744981) (lf 811059)) (node (lf 7674638256168252850316) (lf 12752142502) (lf 68725987057749) (lf 3252619)) (node (lf 120407194820755) (lf 1613893) (lf 9445746396616225063072) (lf 3162479)) (node (lf 11745435815) (lf 15906513101) (lf 62129722662957) (lf 16912449571))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 972894631594852500) (lf 140754200363224)) (node (lf 12013756563) (lf 4094124085) (lf 1135030266232520908) (lf 3309863)) (node (lf 122606352326799) (lf 1630279) (lf 130307497435301) (lf 117657408552976)) (node (lf 26391030824968) (lf 7449731087) (lf 130307497500845) (lf 13087703092))) (node (node (lf 2751537159) (lf 132503030833297) (lf 999917878962176150) (lf 68727664771132)) (node (lf 117110136283269) (lf 4228341791) (lf 6375989279) (lf 3309887)) (node (lf 1351843) (lf 4765294601) (lf 1071984270166999238) (lf 123155906297886)) (node (lf 876591) (lf 6510223437) (lf 132507191861423) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 15772319828) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 5839167571) (lf 141303419314353)) (node (lf 87420906365063) (lf 29140413874196) (lf 16846135515) (lf 141304224686305)) (node (lf 14429642887) (lf 1153025970829394080) (lf 123710025179297) (lf 3277151)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 1925227) (lf 15033172003))) (node (node (node (lf 9463472261) (lf 131956428636256) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 50583239802900) (lf 2056403)) (node (lf 1543675923) (lf 104465551376534) (lf 8389402717) (lf 3350935)) (node (lf 119857371898002) (lf 5704818693) (lf 15504023779) (lf 3309935)) (node (lf 127004935774343) (lf 15906611405) (lf 68726792429645) (lf 13087604776))) (node (node (node (lf 4765048839) (lf 16643981419) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 52232641470535) (lf 8389615675)) (node (lf 3556941843) (lf 68723570810925) (lf 53332690034719) (lf 3244331)) (node (lf 8191210140627843072142) (lf 5839052807) (lf 1062975421309026468) (lf 15771762704)) (node (lf 128104984289445) (lf 16040730831) (lf 9298226494919463764140) (lf 125356405981236))) (node (node (lf 73733) (lf 16174686353) (lf 123709622509781) (lf 139105067049149)) (node (lf 116560313360516) (lf 12819325087) (lf 123710025162959) (lf 3227973)) (node (lf 1351717) (lf 4698177544) (lf 1071983720075411622) (lf 15771877406)) (node (lf 1417379) (lf 7584096337) (lf 1076488969238724782) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 5839151123) (lf 8892402629997261095088)) (node (lf 96217938911367) (lf 103366241173652) (lf 1810525) (lf 17249018097)) (node (lf 1476558856) (lf 565315) (lf 123709890961569) (lf 3162467)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 1007723) (lf 15435874339))) (node (node (node (lf 11074117765) (lf 15301697636) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 121510599237843) (lf 1728691)) (node (lf 5570224147) (lf 8254890043) (lf 123709890978005) (lf 3178789)) (node (lf 6241624085) (lf 125908377247941) (lf 55531981545509) (lf 3219847)) (node (lf 15503515783) (lf 1695823) (lf 110016824868412175078228012) (lf 125355600674856))) (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 47834259308566) (lf 16980598971)) (node (lf 434197) (lf 16980091067) (lf 6510338127) (lf 3178801)) (node (lf 15100813471) (lf 98531217821735768159698950) (lf 61029808136231) (lf 10603487262)) (node (lf 1044928033423917192) (lf 13893165199) (lf 62129856897071) (lf 131953475846196))) (node (node (lf 335881) (lf 3557187603) (lf 123159866687700) (lf 1153060609606779068)) (node (lf 2080563207) (lf 12819325087) (lf 122609976598687) (lf 3211591)) (node (lf 55528894308389) (lf 876623) (lf 136905372803303) (lf 11274616867)) (node (lf 1532079) (lf 101553901350691461298487312) (lf 62129856716849) (lf 1925315)))) (node (node (node (node (lf 873787397950718084) (lf 15772336214) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 14295916691) (lf 1007715)) (node (lf 927837191354310790) (lf 12819259559) (lf 68725718605909) (lf 3162371)) (node (lf 163848) (lf 1614019) (lf 8302034753247350751392) (lf 3195245)) (node (lf 56628003282983) (lf 7315628109) (lf 2056427) (lf 1925283))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 119311307415701) (lf 140754200363224)) (node (lf 14161191059) (lf 16845873339) (lf 139103322218709) (lf 3326245)) (node (lf 34636696870935) (lf 1026937276964839618) (lf 55531914428452) (lf 92368640737296)) (node (lf 26940786647049) (lf 6375989319) (lf 139104396091597) (lf 131952670539816))) (node (node (lf 11208417415) (lf 97318390276241) (lf 122610110881943) (lf 68727732019293)) (node (lf 5704687637) (lf 16980091053) (lf 52232909938719) (lf 3277107)) (node (lf 303139) (lf 127008023044231) (lf 60480052314150) (lf 10603749406)) (node (lf 368675) (lf 1712209) (lf 7449927727) (lf 14228676692))) (node (node (lf 92368171745412) (lf 12148170899) (lf 1794139) (lf 7449862207)) (node (lf 47830836371463) (lf 12819243169) (lf 53332622934096) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 132506789388457) (lf 548899)) (node (lf 1053944579064430754) (lf 132506252353741) (lf 62129789599792) (lf 16644595832))))) (node (node (node (node (node (lf 548871) (lf 125358553464916) (lf 548871) (lf 548871)) (lf 4094009381) (lf 1008921229322190992) (lf 132507057856689)) (node (lf 112711552835717) (lf 33538661834789) (lf 4501428942933745877018) (lf 141304224751857)) (node (lf 10671546503) (lf 104466222547104) (lf 141302345490653) (lf 3162451)) (node (lf 125905692598437) (lf 1925327) (lf 1117020816129425576) (lf 14228414548))) (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 51132995624981) (lf 679987)) (node (lf 7674638256168252850312) (lf 12752142486) (lf 6510321749) (lf 3260675)) (node (lf 120409073901723) (lf 5704884293) (lf 1859683) (lf 3211631)) (node (lf 127005338443943) (lf 14832738501) (lf 68727060930637) (lf 16912769148))) (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 62125695688745) (lf 990909030104334484) (lf 2056315)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 1826911) (lf 3326247)) (node (lf 7010483411371519295630) (lf 5839118407) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 97318121824421) (lf 4058707078566841466894) (lf 139104127393965) (lf 116560312827956))) (node (node (lf 73735) (lf 11879653521) (lf 972895731106496662) (lf 68726725247036)) (node (lf 98966046916740) (lf 4228243487) (lf 105784551419033653416149022) (lf 3326271)) (node (lf 1368227) (lf 5436399625) (lf 1071984270166999206) (lf 125354929586206)) (node (lf 876603) (lf 7583965261) (lf 131407143362735) (lf 15301640259)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 6107603027) (lf 132506789224625)) (node (lf 96216999387271) (lf 32988905898004) (lf 14967070931) (lf 17249050865)) (node (lf 963857191810515078) (lf 140750240481440) (lf 123710025113761) (lf 3293535)) (node (lf 125906229502117) (lf 1679437) (lf 893035) (lf 15033720928))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 46734747664404) (lf 2056371)) (node (lf 3422724115) (lf 1531963) (lf 68725718556749) (lf 3227927)) (node (lf 119859250970779) (lf 6778560517) (lf 8634112179769926238370) (lf 3342703)) (node (lf 11745419399) (lf 14832738445) (lf 68726792429613) (lf 116559507521576))) (node (node (node (lf 9597689991) (lf 16644923512) (lf 9597689991) (lf 9597689991)) (lf 11215841098488869093392) (lf 52232641372183) (lf 1007707)) (node (lf 5704425491) (lf 8389107765) (lf 53332690001999) (lf 3260715)) (node (lf 8191210140077751713934) (lf 6912794631) (lf 1062977070777794724) (lf 131951059927056)) (node (lf 792726454291169416) (lf 14027448463) (lf 1957999) (lf 126455917625396))) (node (node (lf 2751602697) (lf 8855234388183685070992) (lf 136903762043093) (lf 139104127525053)) (node (lf 1237015) (lf 1564847) (lf 123710025162911) (lf 3293509)) (node (lf 29140078370853) (lf 5369282568) (lf 132506789404901) (lf 131951999451166)) (node (lf 1532077) (lf 6510223377) (lf 1974385) (lf 876611)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 102157552558725185994768402) (lf 9445818464107209818288)) (node (lf 113811198697607) (lf 99517749035156) (lf 53332555817045) (lf 17249018081)) (node (lf 180244) (lf 581699) (lf 123709890896033) (lf 3309923)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 1941739) (lf 15436374118))) (node (node (node (lf 13221601413) (lf 15772450916) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 117112149942421) (lf 137454121795762)) (node (lf 10134659219) (lf 4228341811) (lf 139103322218715) (lf 3227941)) (node (lf 32987093827596) (lf 117111747289221) (lf 59930162274341) (lf 86871082516496)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 139104396091621) (lf 126455112319016))) (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 51682885550102) (lf 16846119099)) (node (lf 696341) (lf 139100906021045) (lf 53332689936415) (lf 3211569)) (node (lf 15100813457) (lf 127008023109831) (lf 60480052543558) (lf 10940039198)) (node (lf 1044931881915957384) (lf 16040845519) (lf 7584211023) (lf 136351522422836))) (node (node (lf 92918464454791) (lf 11289668610479358230546) (lf 136354006221012) (lf 1139548160517701820)) (node (lf 5838725143) (lf 12819226783) (lf 1008928926708908190) (lf 3227975)) (node (lf 55528088969221) (lf 876635) (lf 132506789404841) (lf 11275624488)) (node (lf 1925295) (lf 132506252353743) (lf 62129722499121) (lf 16107044931)))) (node (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 14698602707) (lf 1007699)) (node (lf 360297316978098184) (lf 12819259543) (lf 6241869909) (lf 3187075)) (node (lf 1269787) (lf 1630403) (lf 9445746397716005191840) (lf 3244397)) (node (lf 56627600613383) (lf 3984911095072614285324) (lf 1941613) (lf 16107044899))) (node (node (node (lf 7231862348606289805445) (lf 15435915366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 121510330671253) (lf 17181909224)) (node (lf 10403111059) (lf 16845889723) (lf 139103322218701) (lf 3211559)) (node (lf 52228882915351) (lf 954875284410613892) (lf 59380406452260) (lf 98965710602256)) (node (lf 26391030841380) (lf 7449731143) (lf 139104396091565) (lf 136350717116456))) (node (node (lf 13355901063) (lf 132503030833321) (lf 119311441649815) (lf 68726792364093)) (node (lf 3556941829) (lf 139100905971885) (lf 6376087583) (lf 3309875)) (node (lf 319523) (lf 963883583311200390) (lf 128108608413863) (lf 13087522846)) (node (lf 483373) (lf 6510223439) (lf 110620845065368920025317422) (lf 14362001475))) (node (node (lf 92368641532038) (lf 1532083) (lf 6376104027) (lf 8188182622)) (node (lf 10256777031044682629126) (lf 17248542897) (lf 6510329948) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 136904835899561) (lf 1597475)) (node (lf 1417261) (lf 123709085556881) (lf 62129655382064) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 1080978823360118928) (lf 141303419347121)) (node (lf 112161729937549) (lf 32988906012708) (lf 14967087323) (lf 141304224751841)) (node (lf 118208171532423) (lf 140750240579760) (lf 123710025212065) (lf 3227987)) (node (lf 99517145063557) (lf 1794243) (lf 1117024664621465768) (lf 14362001443))) (node (node (node (lf 4630683653) (lf 15033262176) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 51132995510293) (lf 67076786634802)) (node (lf 7674638256168252833928) (lf 11946737814) (lf 68725987057741) (lf 3293443)) (node (lf 120409073868947) (lf 6778626117) (lf 6913040483) (lf 3244399)) (node (lf 11342766215) (lf 15906480325) (lf 68727060930605) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 16107044971) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 990910679573102740) (lf 1024123)) (node (lf 1220629) (lf 8389107771) (lf 53332690034775) (lf 3162411)) (node (lf 8191210140627843104918) (lf 6912860231) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 128104447402149) (lf 14027448519) (lf 8855504637150434525356) (lf 117659824472116))) (node (node (lf 2751537159) (lf 16174686377) (lf 999917878962077846) (lf 139105067180253)) (node (lf 116558232961156) (lf 1432179320012783646) (lf 123710025195735) (lf 3350935)) (node (lf 1466531) (lf 5436383241) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 10994736881380318609442) (lf 5436448785) (lf 1080995317913796782) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 5704933395) (lf 9445818464107210014928)) (node (lf 96217938927759) (lf 103915996881045) (lf 16846151899) (lf 17249050849)) (node (lf 1543675913) (lf 140750106263712) (lf 141302345490593) (lf 3318163)) (node (lf 125905692565637) (lf 5436448837) (lf 909419) (lf 15301640227))) (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 414377900465750036) (lf 1859795)) (node (lf 5570207763) (lf 4228358203) (lf 8389369941) (lf 3277079)) (node (lf 119859250946194) (lf 55531042086981) (lf 1876069) (lf 3252619)) (node (lf 15503581351) (lf 15906480269) (lf 110016382146554406048989228) (lf 117659019165736))) (node (node (node (lf 10134560903) (lf 16912449643) (lf 10134560903) (lf 10134560903)) (lf 11216124826914795126800) (lf 51682885648454) (lf 1007675)) (node (lf 3556941843) (lf 8389107757) (lf 6510338135) (lf 3309867)) (node (lf 10805829777) (lf 56630687948871) (lf 1892455) (lf 136349106503696)) (node (lf 1044931881915957412) (lf 14966972615) (lf 7584211047) (lf 12080472116))) (node (node (lf 139273) (lf 1466419) (lf 136904298930391) (lf 1153060609606910172)) (node (lf 2080563219) (lf 1564831) (lf 123710025097375) (lf 3342661)) (node (lf 55528357437477) (lf 5369266184) (lf 136904835916005) (lf 136350046027806)) (node (lf 1925293) (lf 7583965201) (lf 62129856946257) (lf 1925187)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14430150867) (lf 9445818464106941382832)) (node (lf 113811198828687) (lf 846776247694688404) (lf 68725987057755) (lf 17248952545)) (node (lf 1476558856) (lf 680003) (lf 141302345441441) (lf 3342691)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 1958123) (lf 1925155))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 121510599237829) (lf 2039929)) (node (lf 10403094675) (lf 12819341499) (lf 139103053766869) (lf 3260709)) (node (lf 50579279872012) (lf 125907840311429) (lf 59380406698052) (lf 9663963152)) (node (lf 1384489) (lf 6376005711) (lf 132507057823949) (lf 11275165736))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 16174686383) (lf 119311441748167) (lf 1135045110511911098)) (node (lf 3556941829) (lf 12685058221) (lf 6510338079) (lf 3326257)) (node (lf 123156108132496) (lf 118211393151111) (lf 60480052543526) (lf 92369580261406)) (node (lf 1044931881915941000) (lf 16040714383) (lf 7584210991) (lf 138550545711156))) (node (node (lf 92918464454789) (lf 1482931) (lf 136354476007638) (lf 1153060608667254972)) (node (lf 5838659591) (lf 12819341489) (lf 1843297) (lf 3162443)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 136904835915945) (lf 12080021539)) (node (lf 1532067) (lf 123709085573265) (lf 62129789829200) (lf 16107724912)))) (node (node (node (node (lf 1409359877) (lf 136353804124246) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 14430134419) (lf 1007667)) (node (lf 7674566190327676371080) (lf 12013854871) (lf 8389369947) (lf 3195139)) (node (lf 6107160603) (lf 1728707) (lf 9445746397716005126304) (lf 3309933)) (node (lf 10846892702916925472774) (lf 14027432133) (lf 68727060930661) (lf 16107462768))) (node (node (node (lf 1105927) (lf 15772467302) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 990910679573217476) (lf 17181909208)) (node (lf 12013723795) (lf 9224227824150620029082) (lf 139103053717709) (lf 3227943)) (node (lf 52231030431767) (lf 1026932878448541828) (lf 130307766132933) (lf 13087408144)) (node (lf 22542538801160) (lf 5302181903) (lf 139104127590605) (lf 138549740404776))) (node (node (lf 13356032135) (lf 11879686289) (lf 118211661586583) (lf 68727664902236)) (node (lf 5704687637) (lf 1135011022429913260) (lf 6376054863) (lf 3211583)) (node (lf 417827) (lf 1035941177349128326) (lf 127008828350631) (lf 116558836432926)) (node (lf 876589) (lf 7583965263) (lf 132507192058063) (lf 14362894422))) (node (node (lf 92368641532036) (lf 1466515) (lf 6241869907) (lf 8188182590)) (node (lf 10671546515) (lf 17248542881) (lf 53332622934096) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 136905372803241) (lf 1335363)) (node (lf 3288703013) (lf 132505178579089) (lf 132507192107185) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 14227955796) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 1728595) (lf 132507057660081)) (node (lf 112161729912964) (lf 32988906012692) (lf 14832853203) (lf 17249050873)) (node (lf 14429708439) (lf 140750240579744) (lf 123710025179345) (lf 3211615)) (node (lf 125906229469349) (lf 1925339) (lf 1117024664621449384) (lf 14362632278))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 50583239802948) (lf 2056419)) (node (lf 1204243) (lf 12752044182) (lf 6510321741) (lf 3326211)) (node (lf 102265185853586) (lf 6778691653) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 15503532199) (lf 13758931085) (lf 62129722466349) (lf 11274838056))) (node (node (node (lf 4764917767) (lf 16108052592) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 1761367) (lf 8389615707)) (node (lf 172051) (lf 4094074925) (lf 6510338139) (lf 3195179)) (node (lf 8191210140627843104910) (lf 6912925767) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 128104984289447) (lf 14966989007) (lf 9298240007368015970476) (lf 123157382692916))) (node (node (lf 2751537157) (lf 132503030800529) (lf 999917328870719638) (lf 139105067180221)) (node (lf 116560313360530) (lf 1564859) (lf 123710025195679) (lf 3178821)) (node (lf 1859747) (lf 5369282628) (lf 1071984270166769830) (lf 10604077086)) (node (lf 1433773) (lf 62128917192781) (lf 1080995317913600174) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 6107619411) (lf 9445818464107210014896)) (node (lf 113810124972175) (lf 103366241173668) (lf 9224371956933029675162) (lf 141303956250849)) (node (lf 1476558856) (lf 1597507) (lf 123709890961617) (lf 3342687)) (node (lf 125906229436549) (lf 6241787981) (lf 876643) (lf 15302156388))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 50583239688212) (lf 1859763)) (node (lf 3422740499) (lf 4094124083) (lf 8389369933) (lf 3326231)) (node (lf 6241296397) (lf 97926681115943859833552900) (lf 59930162520133) (lf 3187075)) (node (lf 127005338427527) (lf 8707854109071898083468) (lf 110016824881924623630434348) (lf 123156577386536))) (node (node (node (lf 11208302727) (lf 16913358972) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 51682885648406) (lf 16980599003)) (node (lf 172037) (lf 12685107381) (lf 53332690001951) (lf 3326251)) (node (lf 123705863954577) (lf 56630687883271) (lf 61029808365639) (lf 138548129792016)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 62129856897103) (lf 15772057652))) (node (node (lf 2751602697) (lf 3959857203) (lf 136904298930389) (lf 1153060609606910140)) (node (lf 5838659603) (lf 12819226783) (lf 122610245099679) (lf 3162439)) (node (lf 29139809902597) (lf 745549) (lf 128108608659625) (lf 138549069316126)) (node (lf 1433763) (lf 62128917192721) (lf 62129856946225) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 14362173526) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 14698586323) (lf 9445818463007429755056)) (node (lf 927837190414786694) (lf 103366241058964) (lf 6510321755) (lf 1157563659344281824)) (node (lf 180232) (lf 811075) (lf 9445746397716005191888) (lf 3178861)) (node (lf 1368103) (lf 5167947789) (lf 1925347) (lf 1335403))) (node (node (node (lf 13221666949) (lf 136354743648356) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 121510599237781) (lf 141303956185305)) (node (lf 12013707411) (lf 12685107355) (lf 123709890928845) (lf 3309861)) (node (lf 1302559) (lf 125908377182341) (lf 59380406698020) (lf 10939924496)) (node (lf 26940786663461) (lf 7449747535) (lf 132507057823917) (lf 15771959336))) (node (node (lf 13355835527) (lf 11879686313) (lf 122610110881991) (lf 2072701)) (node (lf 5704425477) (lf 16980091061) (lf 6376087639) (lf 3227955)) (node (lf 1335331) (lf 127007486173319) (lf 56631426072614) (lf 98966650126366)) (node (lf 385069) (lf 8781650092566125265038) (lf 7449927759) (lf 14227767363))) (node (node (lf 79174032212100) (lf 12550840499) (lf 136354476007636) (lf 8255299647)) (node (lf 47830836371475) (lf 12819341473) (lf 53332690051153) (lf 3195211)) (node (lf 55528894275589) (lf 1695949) (lf 136905372803301) (lf 12080930868)) (node (lf 1925307) (lf 132505178595473) (lf 62129789829168) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 8043744303020015894674) (lf 811091)) (node (lf 7674638247921714299016) (lf 12819161239) (lf 53332555767885) (lf 3227907)) (node (lf 102815008776339) (lf 1859779) (lf 9445746397715736690848) (lf 3342701)) (node (lf 10847144907794593103878) (lf 14832771277) (lf 62129722662989) (lf 16644333688))) (node (node (node (lf 1543577607) (lf 131956831289446) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 990910679573217428) (lf 16712007896)) (node (lf 14161207443) (lf 1548349) (lf 1008927827197329612) (lf 3260711)) (node (lf 88521357615255) (lf 1026937276495052932) (lf 128108474179749) (lf 116557896908816)) (node (lf 26391030841352) (lf 7449862223) (lf 139104127590573) (lf 12080144436))) (node (node (lf 1122313) (lf 16174686381) (lf 999917878962176198) (lf 68727664902204)) (node (lf 117110136283283) (lf 1564735) (lf 6376054815) (lf 3277119)) (node (lf 811043) (lf 5436399685) (lf 131407143297191) (lf 117658348077086)) (node (lf 385059) (lf 62128917192783) (lf 132507192058031) (lf 15033172035))) (node (node (lf 5167521805) (lf 12550824083) (lf 8255152219) (lf 8188051518)) (node (lf 118208171532435) (lf 12685025441) (lf 6510329936) (lf 3342667)) (node (lf 99517413531813) (lf 1695939) (lf 1117024664621465828) (lf 1597603)) (node (lf 4094042157) (lf 132506252353681) (lf 141303419363505) (lf 117661971955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8a42bc3470899 0x191433f485984ea 0x2176204844e90b7 0x217e32e861b084d) (w 0xa1a430c61b0cfd 0x8fc04b486381b2 0x219e317856290cb 0xcf2434c5cd0cf9)) (q (w 0x10f421f85b3006e 0x21ae20b864f0cda 0x21b627684e70711 0x21be3368629087d) (w 0xa1a438c4090851 0x9ec096487381a2 0x1c9c35f487584fa 0x1f542d987c88d7f))) (q (q (w 0x1a4c41648778fa2 0x5443b748798d0e 0xbbc0fc487b905a 0x14942a942ef85d2) (w 0x20ac0a8876c90fb 0x220639886f690ff 0x150a441c61f0a71 0x191433d48858b66)) (q (w 0x222630d867a910f 0x1024215488b889a 0x223e322867c911b 0x7e2448c6510579) (w 0x133427e489382fe 0x225612b81f889fb 0x19d244bc2650619 0x18ac33748998b66)))) (q (q (q (w 0x1b3438686fc9137 0xa9244ec1e506ea 0x9e4148489f834a 0x37c00c48a181be) (w 0xef41e0888a9147 0xf0616b8670877b 0x1b3e0f286a90d9d 0x222e17681a5054d)) (q (w 0x14e2452c27d0545 0x19440fc48a78c42 0x1aae39686aa9153 0x1aba455c5cd0d01) (w 0x82c0fc46af8d52 0x1e7c3fc8018915b 0x22be0d385668ff3 0x19c2458c1a1054d))) (q (q (w 0x58c0e8450d8a1a 0x166c33a48b382c2 0x22de325867e916b 0xa9245cc5b30c19) (w 0x187433f48bb8c62 0x22fe327848e917b 0x792460c6230855 0x1d6c00c46cd8d9a)) (q (w 0x594152475b8ea6 0xb2c33048c382c6 0x38445148c58952 0x231e32286609147) (w 0x1982464c6450cbd 0x167440548cb8922 0x197c25088030d22 0xe942e348cd8cc2))))) (q (q (q (q (w 0x23463298632919f 0xa1a469c4cd0899 0x220439148d58c46 0x1a7a391c5db06ea) (w 0x1436488d78e5a 0x151c10a85c691b3 0x8540ea48db8a86 0x7e246ec5c7041e)) (q (w 0x124422148df85b6 0x237e16988de91c3 0xdd400288d70df1 0x238e43a814a91af) (w 0x18cc15182bb0ca9 0x224c14948e584fa 0x239e19b88da9127 0x197a474c6190a6d))) (q (q (w 0x9d414948eb857e 0x23be03a81d491db 0x14e2478c4a30a01 0x1aa435348f382e2) (w 0x83c30288ce8d4f 0x61c2a281d50a8e 0x1aa630f85348c0b 0x8440fc48cf884e)) (q (w 0x2164149829105e2 0x9ec31948f584ea 0x6ea329c41b0ca6 0x9ec0fc48f782e2) (w 0x23ee322865c91f3 0x10a247ec64f0c65 0x240625188ff81ba 0x1402481c1710a75)))) (q (q (q (w 0x83c306490587d2 0x172630685c90c2a 0x45a483c3e909fd 0x12a427d490981e6) (w 0x2436038836a9217 0x17ea487c0eb022d 0xb74182491187d2 0x24562ad863a9227)) (q (w 0x109a48bc327085d 0x34c48b4919864e 0x1a8434f80049237 0x8d411683048d3f) (w 0xa2431184288d43 0x247e0cb81bc923b 0x248611a822d0611 0x1852491c32706d1))) (q (q (w 0x1ac08b492587b2 0x133426a875e924f 0x234620d88d09253 0x16dc2da81f90712) (w 0x1c41b4492b8b26 0x24be19387c8925b 0x44a498c59b0c21 0xe5432e493381d6)) (q (w 0x6b447c82a2926b 0xc9c3d848f982c6 0x23e414c892a926f 0x164c2db8163035a) (w 0xdec1be88e48533 0x151401c80190676 0xa6614c88e58a86 0x18ca495c275051d)))))) (q (q (q (q (q (w 0x68c0fc49398576 0x24f606c842e9277 0x239249fc59b0cb9 0xc6c31f845b08aa) (w 0x250616f867c91cb 0x1c44a1c3e906d5 0x25141938834928b 0x252613180a4928f)) (q (w 0x46246cc8d903c9 0x2536038894b81a6 0xcea4a7c18b1255 0x15142a3802f074a) (w 0x2392302c1870c0a 0x24fa472c05d02c6 0x156c47286450942 0x239632b84210aba))) (q (q (w 0x79249fc3e906cd 0x186c32e46c98d92 0x186429a49518852 0x1be637c837492a7) (w 0x24dc2508947085d 0x7e249bc4a1085e 0x69c49b4947859e 0x239448a83410d22)) (q (w 0xae444948e581a6 0x1982449c5990c56 0x255621389378c36 0xfa44abc32706cd) (w 0x256e02f811892b3 0x24524aec8c10511 0xd4148495f8d0e 0x258e108829092c3)))) (q (q (q (w 0x1ce24b2c0d90511 0x18ea4b3c07100da 0x16fc2a249698d0e 0x25b625184fa92d7) (w 0x1a6634d86990009 0xa6234dc0710379 0xc9c496429982c6 0x116c22a82991072)) (q (w 0xc6c0d387bd0c7e 0x15742ad805d0682 0xa6642983530842 0x46222ac2ed0605) (w 0x25c6038896f81b2 0xa640d389450f79 0xa661a088e512be 0xc0a472c4a30851))) (q (q (w 0x3ac2294973857e 0x13d4238863e92eb 0xa6614c84210ab6 0x44a4bbc14d0605) (w 0xd942804979818a 0xd6a4bdc119085e 0x34408c497d8636 0x2606034811892ff)) (q (w 0x151a4c1c41508c1 0x1c408b4985866e 0xd6c1c18946930f 0x18fc148821108d6) (w 0x228c0d6827511da 0x156c02e81630636 0x2626254865c9147 0x202430288030b3a))))) (q (q (q (q (w 0x25143d54605901e 0x15741a0831b0c0a 0x1a44405855b0c8a 0x228c4af880f122a) (w 0x35408c455d8532 0x228e348880a8c0b 0x250e03883411285 0x228a4c5c1710379)) (q (w 0x228e14c89151286 0xa6445181a70f55 0xa1c30e86608533 0x231632288c49147) (w 0x207c48ac4cd120d 0x1a44429863f08d6 0xa644af855b118a 0x257e03887549287))) (q (q (w 0x3444c6c0710231 0x26460758148931f 0x18ca4c9c4cd0f59 0x234a4cac41904fa) (w 0x24543e84997881e 0x250c3e286911333 0x156c31d83530aba 0x250e235863e8abb)) (q (w 0xa642ae831b06b6 0x242a14cc05d0ab6 0x167432e435b89aa 0x266e248865c8abb) (w 0x26762d282c90cbd 0x22061ba88810e0d 0x11424cfc237012d 0xb544a349a181d6)))) (q (q (q (w 0x268e05f841e928f 0xfa44d2c4a909f1 0x1ffc40589a7899a 0x26ae2ea867a9353) (w 0x26b62a383a50a89 0x19824d7c4150881 0x14da4d8c2cb095a 0x26d614489b38c42)) (q (w 0x6fa4dbc4ad10e1 0x268c31949b980e2 0x16641c385970fe2 0x54008810a9347) (w 0xd1c26f84529377 0x114430f8552937b 0x26de06989b6937f 0x18f24e0c0b301c9))) (q (q (w 0x82c14749c388da 0x2716107866f0c56 0x10a24e3c3ed06d5 0x173433d49c9895a) (w 0x2736237863c9397 0x273e2b8868f0c75 0x15b44e8c5290ac9 0x24003810a93a7)) (q (w 0x275e069842a93ab 0x117a4ecc6931385 0x258449549db89d2 0x26ba4eec27512c3) (w 0x139422f49df88d2 0x107423149e18836 0x220c21549e38202 0x4043fc4883864e))))))) (q (q (q (q (q (q (w 0x279e075811093cb 0x1426233850908c5 0x14d44f4c6190cb9 0xb5c427894693d7) (w 0x27be190854893db 0xa3a4f8c5250aa9 0x27ce0f582770326 0x27d602d805d0549)) (q (w 0x179a4fbc169052d 0x176444e49f9879e 0x12b446349fb8bae 0x27fe30f855693fb) (w 0x158a500c4910a2d 0x17344f84a038a52 0x281e2e68552940b 0x1472504c5cd0bed))) (q (q (w 0x18642a94a0b82a6 0x1f3c4368756941b 0x97c177486d8f82 0x147a507c307061a) (w 0x13a428f4a1189d6 0x167432f4a1387e6 0x285e1a08568942b 0x286640f84df0edd)) (q (w 0x286e231855b0549 0x65c50ec0eb0549 0x28862b6863e943f 0x1bc511c3ed06d9) (w 0x289e116830a944b 0xc1c186825d05dd 0x28ae07582a29453 0xb9c175825f03f1)))) (q (q (q (w 0xa82516c307061a 0xd1c2294a2f835a 0x28ce17381f89463 0x260a51ac51108c1) (w 0xc8429c4a3788d2 0xac01682969473 0x28f606289f69477 0x213a51fc5b30cdd)) (q (w 0x17344024a418cde 0x17342aa4a439016 0x22b611788ac948b 0x22b2523c0510ac9) (w 0xc34148829704ee 0x292e26f885c9493 0xa4a526c32106d9 0x1a9c0024a4f8c5e))) (q (q (w 0x14a42b585648d4f 0x294e037836c94a3 0xa8252ac255128d 0xa92513c2eb144e) (w 0xbac4a34a578362 0xa4a52cc30d0616 0x8e41504a5b831e 0x216411a82a494bb)) (q (w 0x29860fc8a5f84ea 0x17342fc4a638ca2 0x258c1494a6587da 0x65c16f82a692c7) (w 0x29a616f82a094cf 0x155a116c22d054d 0x29b61a38a6b8a4a 0x19d2537c6430cdd))))) (q (q (q (q (w 0xafc4fe4a71842a 0x29d6349863c94e7 0x29de39f82491015 0xc2a53cc0b90c65) (w 0x39253dc15105de 0xa8253ec00f000e 0x12e421f4a7f80b2 0xb6416881f89503)) (q (w 0x79c0f882dc9507 0x2a16294856083e3 0x8b6175822d0615 0x28b2543c2ed054d) (w 0xc3252aca5914aa 0x152252cc2d504be 0x2a2e3368a898c4e 0x292431585930cdd))) (q (q (w 0x292616b83070522 0x216a546c3271071 0x84c0c94a8f89be 0xf544324a918062) (w 0x267e02a899e90cb 0x1952548c1611521 0x16542f446558b32 0x17962ca85e48bd3)) (q (w 0x14aa1aec31b06b9 0xc6419c452b863e 0x107e18e841e8673 0xcf219dc3190675) (w 0xc6419f433d8632 0x6ce0b181b2867f 0x17122f3c5950bcd 0x164c2e345c58b26)))) (q (q (q (w 0x64e0b081928b8f 0x6520c8c1610321 0x584456419582c2 0x27e62ca89f8915b) (w 0x16ba2d8c58b0b61 0x162c2d645af8b16 0x6760ad819c8b5b 0x9ca0cfc15b033d)) (q (w 0xc54209427382ba 0xcbe188832e8827 0x5e21a8c31306a1 0x16342ed417982b2) (w 0x149e2c785268bb7 0x5f20bdc15902f5 0x40c445417d82b2 0x26f607989bc9117))) (q (q (w 0x23724e2c2db1389 0x7d44f948dd8b26 0x28a60a68a2893e7 0xef2435c38510d5) (w 0x16344fd43bd89ba 0x23d652f88f493f7 0x12352c6a50009 0x1a8c002469d8d3a)) (q (w 0x1a8e36281e4800b 0x792362c6c703c9 0x1b5c13941e58d96 0x1b2e36c82728d8f) (w 0xdd2139c6db04e5 0x1bdc1ba46d78dea 0x1b6e37d83748db3 0xdd237ac6fd06e9)))))) (q (q (q (q (q (w 0x1c1420943758dfe 0x104e38184128def 0x149a37dc7150a4d 0x1c4429346fd8e26) (w 0x1bbe39786ee8a4f 0x1a8a37fc72f0e41 0x1cbc36b46a38e5e 0x104e39784128daf)) (q (w 0x1c62293c72f0a4d 0x1cc434e47038e62 0x1b1639886c48d3b 0x1aca36cc7310db1) (w 0x1cb435e46b38e5a 0x1ba639686e88d7b 0x1b1a379c72d0de5 0x1cb437b46c78e5a))) (q (q (w 0x1ad639386b48def 0x792002c7270009 0x1c9c36d41e58e4e 0x1bae38686ea8db7) (w 0x1a92382c70d0e15 0x1c3437a46a58e1a 0x1b8e37286e28deb 0x1b0a35cc6e50d71)) (q (w 0x1b9436a46c38dca 0x1b963f880188dab 0x621bfc37f0031 0xc6400c431d863a) (w 0x1c2e3bd80188633 0x62386c7ef0031 0xc6c00c430f861e 0xc7e18f80188637)))) (q (q (q (w 0x621bcc3790031 0x1ea400c4385870a 0x1c4e3f280188e23 0x6238ac7d90031) (w 0x1fd400c47198ffa 0x1c9e3ee80188e43 0x62396c7e90031 0x1f0400c472f8fc2)) (q (w 0x6639e80188e63 0xe2200bc0170711 0x341c4473d8efe 0x4e0098388801b) (w 0x1b921c4c7990e79 0x59c29546e58f32 0x1c2e0ab870a8a57 0xc3a386c7970e19))) (q (q (w 0x59c18f430f8efa 0x1bee0af86fa863f 0x149a37ec15f0df9 0x1dcc388452782be) (w 0x1c4e3c787128e23 0x1c6238ac7830e29 0x1e7439047198f46 0x1c9e3c387268e43)) (q (w 0x1cba396c7930e59 0x1ddc398472f8f16 0x6639b80188e63 0x21aa39bc8f9054d) (w 0x5c44da473d86f6 0x5c445382848ef7 0x9c413788d88efb 0xa2c143816f0eff))))) (q (q (q (q (w 0x4c00b87f88f33 0xa123d4c84b001a 0x69c2b247c19366 0x171410c86708fb3) (w 0x1f861a387ca8fbb 0x114c20883490d3d 0xf941cd47e5889e 0x16a4257832500fe)) (q (w 0x1f442e687ca80ff 0xf960c282928737 0x1fa645d81a50639 0x145a3eec7dd0cd9) (w 0xfb42fd47ef87e6 0x1fd60d385628fe3 0x28ca3fec1710509 0xc34183825304ba))) (q (q (w 0x23e6175830a90d7 0x26ce4358a8304a6 0x110a4dac49109f5 0x18743fe4a938642) (w 0xd41474a95942a 0x7e44f9c9f304ee 0xc3418389c5045e 0x27a429b4a979492)) (q (w 0x103420588d693d3 0x2a661f4836c91af 0x2a6e25180d3085d 0x187c14b81690a71) (w 0x2a762178427018a 0x235a54fc2150b89 0x23041434aa180c2 0x19c410788a89183)))) (q (q (q (w 0x11ac31e48a98cea 0x6640cd88d89547 0x2a5e16b8a9691b3 0xa4401a82150325) (w 0x19d4338862b051e 0x9dc4f98290954b 0x97412981f893e7 0x2a9e13a829084bb)) (q (w 0xb5c554c98d018a 0x1a0417086ce9557 0x125c1ef85f106ea 0x135427d84ff094e) (w 0x131c45b4aad8eba 0xf7c1f38374916f 0x2ac62cf85f4955f 0x2abc33e864d0d9d))) (q (q (w 0x462559c8b70be2 0x132427d4ab5819e 0x162c2c685f68993 0x56c0ac81ba956f) (w 0x107407f80c29573 0x1d8c0a687449577 0x3ec00286ac957b 0x32c55fc0450d5b)) (q (w 0x46408b81bf01ae 0x19c5504ac19572 0x34c08c84291543 0x1c742d84ac38946) (w 0x102c2144ac58dea 0x2b260658112958f 0x41c565c2ed0545 0x1a9a567c275159b)))))))) (q (q (q (q (q (q (q (w 0x2b0406b80cb01e2 0x1892560c119022e 0x24cc153452f8a5e 0x124c2134ad1832e) (w 0x2b5626384fa95a7 0x124c2644ad78926 0x32c07681128993 0x10ac51e853895b3)) (q (w 0xc5418883170fc6 0x18456c869e95b7 0x1be45578ac100ce 0x2b061f383df0992) (w 0x2b5256ec6510ce1 0xe9c0434ad5892e 0x31c0678abe95bf 0x2afe08c8117037e))) (q (q (w 0x10fa570c0710381 0x135427f4ae381c2 0x2b9e06386a495cb 0x17ea574c525140d) (w 0xfa41b681c10a66 0xc9c1b64aeb80e2 0x17d2577c07115db 0xf9c5504af18b36)) (q (w 0x140408c842907be 0xb8433f4aa181a6 0x2bd6078811695e7 0x14dc3c64af780c2) (w 0x261a57cc15902be 0x3144704afb81d6 0xdb408c85010642 0x238620a807107d2)))) (q (q (q (w 0x14d257ec4d512d9 0x2c063fd8aff8b3a 0x19f457c85911565 0x2b6c47885f10be6) (w 0x1f5c4038aac9567 0x2b3c16f8ab30f02 0x1f8a556c241060a 0x2ace18883171602)) (q (w 0x1a5c12382431559 0x2132556c4f50bd6 0x2b6e2c585910cbe 0xf9c2f98af91585) (w 0x23c655988f107be 0x200c561c6451429 0x2b6c4788b01901e 0x2aba478caad057e))) (q (q (w 0x140432382b10d9e 0x23c2158c6630cba 0x2b0457246639556 0x2adc55c8acf0ede) (w 0x128455048f19566 0x2ae45558ab311e2 0x200a478c663156e 0x198e33188f115d6)) (q (w 0xc22478c0c5087d 0x164432e4aa185be 0x17cc28042b18562 0x198a158c4a90562) (w 0x1924330466391c2 0x169447d48e1858a 0x90c12382b0955b 0x204c40f8aeb0f0a))))) (q (q (q (q (w 0xac65558ab30cc6 0x2792331c59d11f5 0x12a448249e58212 0x88c112867c9583) (w 0x88c112868095d7 0x2c1606281189607 0x18408b80450379 0x16bc38186d2960f)) (q (w 0x1c0e1008391049a 0x162c36b87170b5d 0x2c261a0836a8b5f 0x1b42585c2010b5d) (w 0x1c02586c24d0d46 0x257c58247018dae 0xb5c26a8acf154e 0xc44496495f836a))) (q (q (w 0x257c27d4b0f8626 0x163c357837492bf 0x1abe583853701f6 0x1b22588c58f0a6d) (w 0x1dba589c2b30d8e 0x1c6258ac4d5159e 0x2c5258bc1090202 0xdd24afc4fb12be)) (q (w 0x16a41268b158daa 0x197457581ff0b16 0x191446384c709a2 0x2c3415786249633) (w 0xc543bc87eb062e 0x231c58c8aeb03fe 0x5640de42af8c8a 0xfac1574b1982b6)))) (q (q (q (w 0x233a157c5010562 0x27aa196c5a9065a 0x257a4f5c5a9071a 0x155a157c4fb055e) (w 0x35c08c495f808e 0x149429b4b1b80ce 0x230c4f68296963b 0xee41df8552963f)) (q (w 0x2c8e16b8aa69643 0x257a592c0350325 0x1c0c57c495f808a 0x149429a41df83be) (w 0x2ca60cf869a964f 0x24aa595c3db0df1 0x2cbe4268b2d85ae 0x46407580c5163d))) (q (q (w 0x129c36c4b1f822e 0x2c7c10f824d0da6 0x5a40fe81b9165e 0xe4c1cc853a963f) (w 0x1be4063869e9663 0x76c172867c9667 0x1ca4575824d0bb6 0x1bd430c86df0daa)) (q (w 0x14dc2c786db06ea 0x2c7c5988b0b163a 0x1fca36ac4d108f6 0x26a58fc7fb0d16) (w 0x5cc3568043025e 0x2c2c35740438152 0x2c6405480431662 0x1b5403581170232)))))) (q (q (q (q (q (w 0x13dc23d84d509a2 0x11f405684128087 0x14942ed409b8846 0x19ec58983b70c4a) (w 0x2a437f809b0cfe 0x45c08c86d10c9a 0x6e4597824d161a 0x2c0c140816903fa)) (q (w 0x1cac3618b288137 0x186433d83b70bb6 0x26c5838b1d0a6e 0x13fc581870303be) (w 0x10e02184ff07d6 0x26e1588b1f055e 0xa54056c62b0ce1 0x10a0dcc2d7025f))) (q (q (w 0x22d2021c2af0562 0xc5c3fd853505ae 0x124404d80430622 0x163433d4043855e) (w 0x1c458c409b8b22 0x936292895e83bf 0x19b2211c4150885 0xedc33d46af8b36)) (q (w 0x2c4236ac4d109fe 0x7fc32f46ff8b16 0x197a583c5ab0e07 0xe418c495392a6) (w 0x2c461f5836c9617 0x10e15784a90085 0x64a157c1ad0551 0x1a2c01a86750b76)))) (q (q (q (w 0x6d416b8b2d1646 0x20d425488390922 0x10a2589c2b10086 0x13ea058c0cb0162) (w 0x2c7e3b18b1989aa 0x4c3894b29959e 0x2ca2597c00d002e 0x1972021c0431626)) (q (w 0x19c0e04b138b5a 0x135442d4b2982e6 0x2cd607087189663 0x9d41548197037d) (w 0x2c145534b37921e 0xb5c3d189ec9673 0x2cdc1758b3913db 0x2cde02184a900e2))) (q (q (w 0x2c2a59dc4c310b5 0xe444674b0b82c2 0x1c942ed4b3d871a 0x2cfe326867c8e4b) (w 0x1c455c8b0f157d 0x10c27d84d51573 0x27cc0fc4043966e 0x25062e58940957f)) (q (w 0x2cde1c6839110bd 0x2d0637a871d0b59 0x1cac2ed4b438412 0x177c0d68562968b) (w 0x340098726968f 0x2aa25a4c819002e 0x2d2e25488c7057e 0x9545a6c2eb0609))))) (q (q (q (q (w 0x19c42dd865103f2 0x1e1c40c84910cea 0xc125a7c68b05ae 0xb5c1208b5185da) (w 0x13ec26a875f0d16 0x2d4e40d881f169e 0x2cb45a889c51649 0x2ae2592c2d71646)) (q (w 0x2d3c27d84d516a6 0xac440d8b4b103e 0x279423040438086 0x2ae6251880c8563) (w 0x2afa5a5c40b084d 0xcac1b44abf91be 0x2d4e0b4891e969f 0x9a45aac14d0611))) (q (q (w 0x2d661a0846496af 0x19d25adc4a910a9 0x27740c98215136a 0xe8c19e4b5d9256) (w 0x2406f843f0882 0x13061c084c096bf 0x64a5b0c6510cdd 0x19ba5b1c92b13ba)) (q (w 0x7e446f8b658b76 0x2b6458d869e96cf 0xc841b44af795ee 0x2dae006833c96d3) (w 0x2db626884c70de9 0x2dbe26884c70df1 0x10fa569c40b15a5 0x11825b8c41508d6)))) (q (q (q (w 0x2dce20a846b121e 0x13ea5bac0e111d9 0x243c42c4b778942 0x2de417b8b3896f3) (w 0x2a8c3c1880914aa 0x9540fc4b398d22 0x253459c4b7b84be 0x5841474b3980e2)) (q (w 0x2ce40214b7d82ca 0x2dfe31582929673 0x3ac5c0c34108cd 0x2dce0388b729707) (w 0x191455482bf1199 0x23360218687101e 0x2e161f484a10a01 0x10c5b9894d1199))) (q (q (w 0x2dce2ce85f4919b 0x19ea5c3c3e90b9a 0xb5c5804b8996de 0x2a8c4058aa9057e) (w 0x2334038894b0086 0x242c42948cd9672 0x1a1c26184ff07d2 0x241c4a5880a9717)) (q (w 0x130c5c58aa300e2 0x23360218b39119a 0x255654e82bf12a9 0x233e250859d119d) (w 0x1c8254ec4f308bd 0x2ce642380170026 0xe225c5c0df0635 0xc7c18d816511fa))))))) (q (q (q (q (q (q (w 0x14ae2cb852a91fb 0x14dc4f881b70bed 0x2e3e20e831c971b 0xa525c8c2f3145d) (w 0x2cc43af443b8876 0x1c45bc82df05da 0x17345c64b93919a 0x13545ae4b8d8a4a)) (q (w 0x1a1c16b8b250ebe 0x10c0da8b93103e 0xf242f34043919a 0x2c460368b10919b) (w 0xf6c1b383b909fd 0x2d760318116964b 0x2e4e19285a90a69 0x117a5cac6b302f1))) (q (q (w 0xe9419e4b978682 0xd9c03183509733 0x2c8427f4b9b86da 0x1bae375871c973b) (w 0x2e7e1db83b30aa5 0xd041b34b9d973a 0x2e8e1a5819c9743 0x2e9605180290141)) (q (w 0xa82269c4d309fd 0x81c0bc4ba78342 0x2eae05f841e9753 0xa9a5d6c3eb09fd) (w 0x17342fa4baf81d6 0x2ece342863c9763 0x29225dac59d0bed 0x14142864a498d1a)))) (q (q (q (w 0x2ede344866c8a1b 0x23e25dcc5b30cd9 0x28b41688a8316f6 0x25561938954945b) (w 0x232a216c61f0859 0x1441ae48cb857e 0x2eee230846309d2 0x1d52523c04f148d)) (q (w 0x1a2c5164bbd89aa 0x2efe343863c945b 0x17ea5e0c6830c79 0xf341ae4bc387de) (w 0xd142a94bc588c2 0xd042b04bc78b9e 0xa4c4b181929793 0x2f362df86729797))) (q (q (w 0xa9c0cb89ff10ad 0x27fe51882df01d6 0x15125e7c34710b6 0x158a5e8c5b70316) (w 0x15125e9c5610532 0x15dc31d4bd58a52 0x15b4294854297af 0x297611e8a5c97b3)) (q (w 0x2f6e07e81030e21 0x2a3a5eec41508c5 0x37c3884bdf85be 0x6c44e94be181c2) (w 0x9d453f885897c7 0x2f9e3418bd697cb 0xa9a5f4c0590365 0x1643884beb832e))))) (q (q (q (q (w 0x2fb615182a10166 0x2a8a5f7c56d0c75 0x174c33d4bf18d0e 0x3bc07a86a697e7) (w 0x2fd637c83750fca 0xd0c1dec3bd0785 0x1acc37c43c38ba6 0x64c51d809e97ef)) (q (w 0xc9c29c423b8476 0xc0a5fdc52517f3 0x2ef25fec14d04ba 0x4b40a54bbd85da) (w 0x135456787548297 0x1b45114bff9326 0x194410a8a609447 0x298649586710cea))) (q (q (w 0x292a456c2e71159 0x22b44954a4b81e6 0x29d62378a74915b 0x271a600c4b90ce9) (w 0x54c4d949c780da 0x300e256891a9367 0x10aa602c10917b9 0x12042144c078d52)) (q (w 0x2d345194c0988f6 0xc544eb4c0b860a 0x14a43194c0d8622 0x30463228624981f) (w 0x304e21e8037087d 0x44a60ac0d30225 0xc4c1b44c1781a2 0xc546084c198622)))) (q (q (q (w 0x3744464c11862e 0xc44189893e9837 0xc5c1888534927f 0x1a241ff851c983b) (w 0xc5418988d2983f 0xc5418984509843 0x30961ec83669847 0x309e18b831111e5)) (q (w 0x1472614c2150321 0x3742154c2b8d2a 0x110a616c311062a 0x12e460085418a82) (w 0x30c61fa851e985f 0x30ce23083cd08c5 0x2a0261ac46b08c1 0xe8c2204c3788de))) (q (q (w 0x16c2304c39887e 0x10542358c3b88be 0x17c13381ce987b 0x31061e985e6987f) (w 0x151a621c5b30a89 0x1642314c458676 0xc5c1898a06988f 0x1c00780e2940f)) (q (w 0x312e03681169893 0x19c2626c26d0c65 0xb643384c4f856e 0x313e627812698a3) (w 0x185a629c5cd111d 0x16cc5b04c5584ca 0x315e294854696c3 0xf0245fc4e5117d)))))) (q (q (q (q (q (w 0x30ec18d4c598d1a 0x3176314866c98b7 0x317e1ce83a1087a 0x171a630c3ed0bf1) (w 0x106c61d4c638432 0x319e32289b098cb 0x13fa634c3c90c1d 0x17843074c6b8986)) (q (w 0x31be26784fa98db 0x1182638c35d08bd 0xb2c4634c738836 0x151c614854298eb) (w 0x147263bc62d1853 0x1a2444c4c7987b2 0x31f613682a898f7 0x13ca63fc6830c75))) (q (q (w 0x18c41514c81890a 0x321625c843c9907 0x13ca643c1a70549 0x47c15e4c8986f6) (w 0x322e0c388ec823f 0x1c52503ca070fe5 0x2024009800d002e 0x11841ac8b8e991b)) (q (w 0x8cc2f34b8f88ca 0x61c13b828e991f 0x225612788949923 0x324e1cc847b06e9) (w 0x64264ac46f0c71 0x150c1088c978072 0x155c114819c9933 0x14a43ec4c9b8aa6)))) (q (q (q (w 0x19741c98366993b 0x22fa64fc5a307c6 0x2ce245fc4b30836 0x324a59cc847001a) (w 0xa1c32f80230d4e 0x72a650c2850cc2 0x72a014c0310052 0xa1a651c0350056)) (q (w 0xb24330477f8efe 0x329e079844e994b 0x9640e74ca98812 0x327212cc0750302) (w 0x133442e4c9d8ade 0x8545a681f89957 0x19d455281c90ca2 0x2cb45df84370ce2))) (q (q (w 0x2c8c34382d70c76 0xa82656c79502ae 0x29b43c84caf834e 0x1e142bd85750f1a) (w 0x56c026810903a6 0x32b665680e49963 0x277413a82910166 0x55c3ca82eb11be)) (q (w 0x14ac15d8a789967 0x6940d381f90e16 0x9d43ca815702fe 0x144457e878894f3) (w 0x1a1c5df830d14c2 0xa9453c8abf0416 0x37c3c0828f1966 0x237c14889dd0e16))))) (q (q (q (q (w 0x9d40ab879505d6 0x32b2530c2ed0ea2 0x2afe13a829113ba 0x2afa656c46f1765) (w 0xbac46f8a61001e 0x28ca530c1570f2a 0x237c1478a610316 0x9d43ca815705d6)) (q (w 0x1c2c16b89dc9467 0x21645f28b230166 0x7246584a339466 0x1c44844a6180b2) (w 0x1e2453a80e4957f 0x298445681d29963 0x1c2c5f2804d00b2 0x2774148828f0166))) (q (q (w 0x2e9a02cc2750f2a 0x1644a38a6185d6 0x1e540ab81df0ee2 0x55c4a3405984ea) (w 0x2e9e02c8a5f0f2a 0x2be253cc18714f1 0x1e34348879b0b3a 0x216417381f90316)) (q (w 0x1e5402c8a5f02ae 0x1e8413a8ba7051e 0x62c57c4cb39466 0x55c42c82e703f2) (w 0xa3c3ca805914be 0x19fa65ac275174e 0x6cc0078cb109aa 0x32d42ce879b0ae2)))) (q (q (q (w 0x27741528a7905be 0x191417687510522 0xb9c0fc818b0f1a 0x9d41478a5f02ae) (w 0x32cc31d8a330f42 0x1e545d3805910b2 0x56c1a3855680b3 0x29143c84a3382be)) (q (w 0x12444634a458f36 0x15bc2bc8a4494f3 0x57c0ad81df0ee2 0x29145fc878c948b) (w 0xf925d3c15f02b2 0x224c1484cb181c2 0x9d408080df14be 0x227e084889e9127))) (q (q (w 0x18cc65888930e16 0x1e442958a330f0a 0x16743b8879b0ae6 0x1e340ef8af9080e) (w 0x2e9c3c08a450c4a 0x57c0ab815d0c8a 0x2b542d7478184ea 0x14e42ab8395068a)) (q (w 0x15cc3c6879115f2 0x5640ad85eb0af2 0x1e043bc81d902be 0x76608382a482bf) (w 0x13340d387510f0a 0x1e6c483857f09aa 0x9d40af8059148a 0x57e0ef877080b3))))))))) (q (q (q (q (q (q (q (q (w 0x724605405980b2 0xb5c3ca815702fe 0x2cb402c87890d1a 0x6f20efc7810f42) (w 0x1cd40ac815b00d6 0x1e540ab868d1366 0x1e043d081df0ee2 0x24e202cc0590f12)) (q (w 0x5fc0c381f90a56 0xa3a0adc79502ae 0x7520efc275056a 0xa3c106873592b6) (w 0x2e40ad81df03f2 0x31402c879502ae 0xa940d3885914be 0x8344b0415b84ea))) (q (q (w 0xac0ea81df03f2 0x6940ad870b030a 0x55c1528a5f10b2 0x24cc02c82750f2a) (w 0x17c0ea4059818a 0x77e51c844282b7 0x1e540ab89470521 0x9d4530805904ea)) (q (w 0x55e0d68a0280b3 0x113a385c59b0a6d 0x1640af47519112 0x57e035811880b3) (w 0x1dc625d85c50cdd 0x8fc3bcc3d50bcd 0xe541b347818292 0x1e261d2833a8f0b)))) (q (q (q (w 0x1e3632284cd0cf5 0x2c123c8c2cf1921 0xf3c4be479580be 0x344144479b8ac6) (w 0x22263cd87d88f43 0x57402c87a10ee9 0x1a4431d405982b2 0x9ec15041598ae2)) (q (w 0x1dd615f88b482bb 0x86e1d6821b0b89 0x14821d6c6851929 0x186c46947a1878e) (w 0x13fa36ac6d50766 0x15f431d489387b2 0x68c62048b58d22 0xe419d41a38ac2))) (q (q (w 0x16e41fc86169273 0x28ce1d485c69407 0x1bea37ec3170df9 0xc5c29346fb862e) (w 0x28e620a8c348a4f 0x324a522c39f18bd 0x12d439e4af98b16 0xcb6255832c8e7b)) (q (w 0x26ca562c58b1589 0xddc26049b38d1a 0xf0e26e83c28983 0x1ee03d800700f9) (w 0x1f6073800901d1 0x2cf2073c41916bd 0xe3c4f540e9871e 0x27ae2558b368833))))) (q (q (q (q (w 0x2cb21e1c3dd0785 0x127c1ba4b3782fe 0x149447944938926 0x1640678ae691e7) (w 0x4bc314854095cf 0xa22097c6710cea 0x98430b454182ee 0x15f463f42618b76)) (q (w 0x24662048918967b 0x24925afc3a50ce9 0xe8c49c49258b96 0x10440778450974f) (w 0x146a61ac3471817 0x14fc19e4c4188e6 0xd1c2a9453f8072 0x2cba63fc52518bf))) (q (q (w 0xb6c33a4b2f9066 0x187c2144c918b76 0x32ce077844e9927 0x2e2a65ac34708a1) (w 0x24d42134b8b81c2 0x7f40be4cb78956 0x12a41f585009973 0xfa41f5874a9977)) (q (w 0x1fc62ce87f0997b 0x23a62ce88e91429 0x28ce21a8a330a85 0x4c00680170031) (w 0x1e8428d4cbf8e92 0x11f424084f88f43 0x88411485f888fb 0x2fce30d8bf28903)))) (q (q (q (w 0x1dea660c4691909 0x10944814cc381b2 0x5c42ce89e90ef6 0x17e41008ac493d3) (w 0x168444e4cc58bea 0x16429c8537072a 0x192c26b867a998f 0x3cc26f87509993)) (q (w 0x3cc26c844e9997 0x135c26e889c999b 0x9bc4314ccf80b2 0x1f742df866c99a3) (w 0x13fc1c784fa99a7 0x335e341863899ab 0x1e624fdc05913f5 0x16446c479980b2))) (q (q (w 0x1a6602c869891b3 0x1a72002c0590009 0x16446b469d80b2 0x1a9e02c86a691af) (w 0x1a9234fc0590d3d 0x16436646a580b2 0x1b3e02c86ce8d9b 0x1a8a364c0590d91)) (q (w 0x16436246a380b2 0x79602c81e48d8b 0x1ab23f2c0590fc9 0x16444e46ad80b2) (w 0x2c3602c8b0c913b 0x2cca57bc05915ed 0x1645fa4b3380b2 0x1dfe02c877e97eb)))))) (q (q (q (q (q (w 0x18fa02cc0591941 0xc9429a4ca18af6 0x219c1524cd9913a 0x69c2b7856299b7) (w 0x5c43d64cdd8a52 0xf5404f4cdf9026 0xa940d081f899c3 0x1ada671c62b0ca2)) (q (w 0x339e0bd8ce58d4a 0x33a636486bd0339 0x17e2675c46d1765 0x4c3974ced87d2) (w 0x33be4138017001a 0x1182678c6a706e9 0x2d7a679c41d0202 0x193c25f43a38746))) (q (q (w 0x7325afc66f0cea 0x19b267ac1d3005a 0x58c49d4cf78c56 0x2e3c1ae84649277) (w 0xa1c0118ce699f3 0x83c1844ce7850a 0xed42fa4cfb8432 0x113267ec5d30cf6)) (q (w 0x44a67fc4dd0686 0xd642b24d0181e6 0x131437c41a98352 0xc8c67844c58996) (w 0x340e07084428997 0x33ba682c197142d 0x137c6534d078086 0x34260b881c0994f)))) (q (q (q (w 0x124449e4d0b80e2 0xc9c2c98675127b 0x9a44f488469a1b 0x9040e0806f0e92) (w 0x343442789e982e2 0x15a2686c2f505f6 0x24f42904d0f834e 0x1edc1318265080a)) (q (w 0xe0c1be83271a1a 0x19ba49ec2fb05f2 0x147a686c5930b32 0xdf42028d119676) (w 0x24e42a24d138706 0x344c2b589398a86 0xb7c2cb859306fa 0x3434427842105f2))) (q (q (w 0xbec17a893d1066 0x164c1be8938927b 0x34144dc4d138b2e 0x34162cb8595121a) (w 0x344412083d90f6e 0x3434427893d04c6 0xbd417d82f905be 0x131c161889c927b)) (q (w 0x1fb42c485d5118e 0x168c2d284f9077e 0x17ec5208d118942 0x90442383e919da) (w 0xbd417d85930b32 0x15ac5768b2e9a2b 0x100c1f5806f0c1a 0x1edc68a8269197e))))) (q (q (q (q (w 0x33bc17d85930b2a 0x34561c3837d0706 0x17ec6868d11109d 0x32fc42383eb19da) (w 0x90468a826304ca 0xe0c67782f505f6 0x24f4688c38706fa 0xbb45988768927b)) (q (w 0x3ac60b4b3185be 0xbb454787689a2b 0x1444be4d1785be 0xa6c59d84609a33) (w 0x345c5a484150c66 0xe1c1c1837d0b32 0x343442782df0b2e 0xbec17a893d1012))) (q (q (w 0x165c2ca87f4927b 0x15bc3f88b2e8feb 0x98c65f82410fea 0x211c1be83870706) (w 0x164c2cc8a4104ca 0x34323f8c2fb05ea 0x344a3fac2f505f6 0x266c28e4d178ad6)) (q (w 0x216c44784c30bda 0xd041b583d90c8a 0xb7c2cb85950ad2 0x211c03881bf032e) (w 0x34444f488331a2e 0xbec17c82410842 0x1fd442787f10f6e 0x209c59d851c9337)))) (q (q (q (w 0x10d41b683d907d2 0x5c441985490642 0x164c03881c102d2 0x158a4f4c2df0b2e) (w 0x5c40cb88330ad6 0x165c2ca81c1037e 0x211c1348cbf00de 0x213c4cd880913d2)) (q (w 0x24f43f887b70fea 0xe1c1c1837d0482 0x15823f8c2fb05f2 0x165c2ca856300ba) (w 0x6c44fa8568927b 0x1b924cdc5970b2a 0x258414886330172 0x266c4f4c5970b32))) (q (q (w 0x9d43f887cf05ea 0x2cba3f8c7f10f9e 0x102447f499b82e2 0x34462e68cec91ff) (w 0xdb268bc06d0231 0x15fc03683ed13de 0x9940e48cbf108e 0x18d42cb859304c6)) (q (w 0xdf41c183870fe2 0x2d2423488268393 0x213c42d8a8f09aa 0xe1c1c1837d1a1a) (w 0x346c4b888089a37 0x7243db82ed0ed2 0x72617a82fb05be 0x7243e78aa90f6d))))))) (q (q (q (q (q (q (w 0x314c42341c985ea 0x343442781c904ca 0x20f417a82fb05be 0xbb43b441c98fe2) (w 0x182c28f8cef09aa 0x314c42d88470986 0xe1c17d82f905be 0x1fc441e837d0706)) (q (w 0x164c2cc8a410392 0xdaa0e4c2f505f6 0xf6403581bf0aa2 0x9943068cbf0f6e) (w 0x314c33e884704d2 0x164c2ca82410c8a 0xe0c1c382fb05be 0x7243f8883d06fa))) (q (q (w 0x2ed20e4c7f5109e 0x1fc441e82410b9a 0x2d8c68487ce8c17 0x1edc035852d03da) (w 0x211c1348265197e 0xe0c1c382410c16 0xbd4686884f06fa 0xb7c629460b85f6)) (q (w 0x2906686884f0feb 0x1904201846f1a25 0x211c13485770c1a 0x212c30588331482) (w 0xbd43f8883d0392 0xe0c1be859505f6 0x5a44f741c98b26 0x164c0e0836d0807)))) (q (q (q (w 0x243c153460b8b2e 0x90403781bf032e 0x9a465f87b70392 0x1fc61be83870706) (w 0x1562425c1970541 0x26e43db4a4186c6 0x2ed603887b69553 0x13343b481071691)) (q (w 0x33bc2e6888709aa 0x16143438693109e 0x15341c3838306fa 0x7040b48545108e) (w 0x2aa40cb82a7176a 0x7242cb85930482 0x2ed63db88330fe2 0x31c2684c9431a25))) (q (q (w 0x344a638cc3d082a 0x1fc4419854d0b0a 0x164c2c285449a27 0x1a7c5c44d1b8b2e) (w 0x66c066861d07ce 0x6ec14582850bf2 0x64425c801b19de 0xb5c33682bf0f9e)) (q (w 0xdf42cc81ed1a1a 0x164c2c483870706 0x17340b487b70fda 0x14742c28a329713) (w 0x17e426183d90a3e 0x165c0f681530cf6 0x147e4278645108e 0x2e2428f8d1119dd))))) (q (q (q (q (w 0x9046898d1b0b9a 0x15341c3838306fa 0x211c0f981ed04d6 0x147e5da88330fe2) (w 0x33b2519cacf0ed1 0x169444e4b898482 0x211c2e68b889a23 0x17342ac4b898fe2)) (q (w 0xa9c07589be9a27 0x20641a38d13032e 0x7245c488271386 0x211c2e6851f176a) (w 0x23fc404451f8fe2 0x1fc633684910972 0x5c43e782751095 0xa8a425c1c1037e))) (q (q (w 0x342a5c4c2a117d2 0x27b46864bb58482 0xa82689c1f3109e 0x2fa613a885917d2) (w 0x346e2a681c903e6 0x1edc68d8bb50f9d 0x904630451f8a3e 0xe1c1c18263197e)) (q (w 0x99442385cd06fa 0x904532451f8a3e 0x166420a8632976b 0x346e13a8c618b2e) (w 0x148268ec13d0225 0x9044254d1f82a6 0xe1c2b68b2f0392 0x1edc038838306fa)))) (q (q (q (w 0x348628f883d0aea 0x5c4691c0d10515 0x1a4c23686409a4b 0x24f45e9897d104e) (w 0xe0c2ca8d210ac2 0x24f628f883d0b2e 0x1edc03682630e91 0x158a690c90d06d6)) (q (w 0x98c3db89b9032e 0x183442383ed0e92 0x164c1208d2107b2 0x165428f883d0b2e) (w 0x20f42cb85610682 0x522693c5950a3e 0x1c45264d2982a2 0x51c05d812c949b))) (q (q (w 0x34b66258cbe9a57 0x2aa60cb81c71551 0x1c40e0840306d1 0x54c69644038b0e) (w 0x34b61c3838306fa 0x25d2697c0710c15 0x2aa24bac2a90682 0x9042014d318482)) (q (w 0x34c42b483410b26 0x165428f883d0b2e 0x212a699c7b7127a 0x34cc2b58b2f00e2) (w 0x20f40e482410f6e 0xdf41c183870a3e 0xfb469041c99a4e 0x99465f88471097)))))) (q (q (q (q (q (w 0x15a41a081c904c6 0xe0c1c38d271a62 0x20f42cb859506fa 0x212c65f41c98a3e) (w 0xe1c1c1837d04c6 0x165c2c984029097 0x15a41a0884b0f6e 0x211c2cb85950482)) (q (w 0x20f449e81c90c12 0x100e1208aa90a3e 0xfb469083410fb1 0x98c1328cbf108e) (w 0x147c41e84030b2e 0x18261be8383070e 0xa3c2a2899b0f9d 0x7040cb816910ce))) (q (q (w 0x18243db8071037e 0x165c2c985950482 0xe0c1c381c90602 0x100c28f883d06fa) (w 0x164c2cc866c8393 0x151464b85428603 0x100e24885008707 0x147e15f89fd13d9)) (q (w 0x165c2cc84070c65 0x212e21488088c13 0x330249ec4cd1031 0x1054609499b882a) (w 0x22ec23049fd8972 0x165c2ca8d0e9553 0x32fe13a82a0992f 0x330610182090a6d)))) (q (q (q (w 0x268e13a89a30549 0x2362687c86110ad 0x13fa690c26f04e2 0x3ac1544d27899a) (w 0x191c24c865c9a63 0x2ebe16f8bae9a67 0xd72623c05d188d 0x243c232405d80ba)) (q (w 0x17462e8889c9a6b 0x1e3269bc8c50f9d 0x1a1c4278d398b9a 0x165c2ca8bd3107a) (w 0x1a4c4138691108e 0x2dcc4194d3b8c76 0x20f42e68d0907d2 0x211c2cb859517a6))) (q (q (w 0x213c34988270d22 0x34ec40c863b0d0e 0x34261938a9a96e7 0x34ee64d86a50d81) (w 0xa1a69ec4911209 0x35063198d3f84da 0x166427a84bf0862 0x3442cb838706fa)) (q (w 0x246c40444318c7a 0xafc218882708de 0x18f416b87cf0922 0x16642c9866d1a1a) (w 0x5a414544318d0e 0x15ec4c687b69a87 0x2dcc06884311066 0x1a1c68682d70f9e))))) (q (q (q (q (w 0x10c26689a48863 0x213c2ba87b70a5a 0x15c442383e90862 0xb2c54a4d4596e6) (w 0x1edc6a287cf152b 0x2dcc2b888470aea 0x349a6a2c431109e 0x1654423861307b2)) (q (w 0x13344e581c90b26 0xfa45d84d478c8a 0x1edc1ec8aee9763 0x2e1c423857d0c26) (w 0x351c40c846b1012 0x7242c985950c7a 0x20f4218884f16e6 0x6dc2aa4d479a8a))) (q (q (w 0x211c5c3883c9a93 0x213c6a28d470d22 0x12b448c4b878862 0x10c442789cd1012) (w 0x209c34989c31032 0xd1c5744919970e 0x7dc0f68912970f 0x34e441e49138392)) (q (w 0x20cc2bb88470ada 0x10c44278b731232 0x2ddc26a8a329a73 0x26c64d887ce9467) (w 0x11ac40486451466 0x10c44278d391032 0x3c20f4a338c7a 0x9d44d186330366)))) (q (q (q (w 0x165c1c381f30b32 0x107e5b9856d0af6 0x270c20f87f51225 0x213c5198827139a) (w 0x20f42bb88470862 0x2dcc48c88330ada 0x215c30f8c5e883f 0x268e26a89ca8feb)) (q (w 0xa9c3188c470365 0x1da417681071712 0x17343c688191346 0x18dc34988270c8a) (w 0x15b4423883d083e 0x2464419857b0aee 0x2dcc0f98431109e 0x10c6156889c883f))) (q (q (w 0x227227ec3e909f9 0xd7248cc5a10b3e 0xafc4394a3380ae 0x34e6193842a96e7) (w 0x14026a2cb731a19 0xf644138d478952 0x23ac4954d4b9a26 0x14cc3e78d130c8a)) (q (w 0x65c0de898b02d2 0x24341b683410ad2 0x15cc41987b700e2 0xf6430785970ad6) (w 0x164c42385950c26 0x5dc3564d4d8392 0xa2c26684d5049a 0x9c406884ff0226)))))))) (q (q (q (q (q (q (q (w 0x1fb46868d45057e 0x2314427424d904e 0x20cc3e7824d1a8b 0x183c1ec85791a96) (w 0x164c2ca8613104e 0x9b4630424d8392 0x34345dc8b73097e 0x1f3c1c3837d0b32)) (q (w 0x164c2ca86131a96 0x352c3e78d450392 0x160c48683471032 0x107c413824d0f6e) (w 0x165430983d90c1e 0x20f40e48593108e 0x109438d8b12849b 0x182c08c8af7048a))) (q (q (w 0xc8c41985790f6e 0x1da468d8809064e 0xdb41a38819159e 0x1fb4689864506d6) (w 0x1d2403683d90c1e 0x164c2ca861307fe 0x2cea1bec8470392 0x213c489845f05be)) (q (w 0x20244cd8469082a 0x183c2bc8833064e 0xc840e485930b2a 0x182e01a8190870f) (w 0x11a420a85490882 0x1c6e2cb859303da 0x160c38d896f1011 0xd1c1908819070e)))) (q (q (q (w 0x1f3c1b5836d0682 0xffc3a4806d06fa 0xf646a6883d049a 0x164c2ca860f0c26) (w 0x93620f88470392 0x72430883d91a8d 0x25521bec5930b2a 0x13345e743878942)) (q (w 0x1a2c69b884e8e37 0x244e4238695104e 0x213c34a837d104d 0x20621bec8470d16) (w 0x1c6e38d8b139a36 0x2cee29c8ba90a69 0x1f3c1c3871b1011 0x15e441e8833118a))) (q (q (w 0x209c345884f0ae6 0x9bc14243878d2a 0x2ea637983508e37 0x15340f98b3117d1) (w 0x1824075844e9663 0x216c16f82750546 0x20f42b58043099a 0xe1c3db89131662)) (q (w 0x209c345884f06fa 0x19ea1bec8470d2a 0x18121c3c4d10bae 0xdf4126460980ce) (w 0x1a9c376832e849b 0x211e1a0890c86fb 0x2d2a489c4d719e1 0x1132598c3270932))))) (q (q (q (q (w 0xd1c5a5c40f09ae 0x34de3518716979f 0xfc26a2c2710d59 0xd3c53543f18e02) (w 0x137437c47018336 0x353626e83749a97 0xf841b683930a01 0x354606c88c09a9f)) (q (w 0x212a058c0b10d59 0x34433684910972 0x1f3c6868b730c46 0x166432b868d1a26) (w 0x34c604484b8b26 0x354e1dc890c9a1b 0x24326aacacf0f9d 0x89c4dc4d57868e))) (q (q (w 0xed42e985f89ab3 0x17b469788329ab7 0x2272697c24d0b3a 0xb343f68589093a) (w 0x197c2fd82ad071e 0x17542e98d2f0cba 0x213c322885b0cf6 0x35763db824d1096)) (q (w 0x70401180d102f9 0x2be435c80710232 0x1b741724d5f8fda 0x227436284db1ac3) (w 0x35643f685891ac7 0x223c6af88c7055a 0x16742d285a31a5e 0x35746ad884b109e)))) (q (q (q (w 0x356612687b7104e 0xe3c16282cd1139 0x17dc2fd847b0baa 0x356c6ac865d0cbe) (w 0x19143f685891aba 0x934413884b109e 0x1894224890c9ab3 0xb842718d570dfa)) (q (w 0x1b6444e87070566 0x1624463847b0dea 0x17cc12382430fda 0x19ec447859d0b46) (w 0x213c3228d590bde 0x9343db88271096 0x1c1c1568d628e0f 0x91c12187ed0b12))) (q (q (w 0x223c322867b0b46 0x212c4278d590bde 0x354c3db824d104e 0x19142f785f30cf6) (w 0x934413884b109e 0x1972383c7b71ab2 0x212c4278645093a 0x355e038836c9aa7)) (q (w 0x1b346a984af0de9 0x1fb42c4885b055a 0x197467e82470486 0x212c42786450cbe) (w 0x22726a9c7b7049a 0x1fb42c48d5b858a 0xe4c1c78d569abb 0x197c6a9847b1aba)))))) (q (q (q (q (q (w 0x91c3838cfd0cba 0x213c3228d590486 0x209c12687b71096 0x9341f484f88e0f) (w 0x18745b987ce9097 0x17b4339867b13da 0x166427d84ff0922 0x213c126859303e6)) (q (w 0x1734682883c9aa7 0x9341f4824d0bf2 0x1f3c1598b729a0b 0x19cc44e89ed167e) (w 0x17cc28084910732 0x341412182470bde 0x16646a984c709a2 0x1fb42c9858903e6))) (q (q (w 0x213c12687b70e0e 0x10c66187ce9a0b 0x2446488824c9987 0x19ec325864d1139) (w 0x16241f383df0be2 0x91c12184ff0fda 0x330a1efc24d1222 0x2d4c2a44cc38a5a)) (q (w 0x355c1a083210ad2 0x173441e8071121a 0x165c2c985950bea 0x33446aa4b53849a) (w 0x17c444e8b3f055a 0x330c4198b5307ce 0x133426a88190ed2 0x91c1ef84c709a2)))) (q (q (q (w 0x1fb42c489110486 0x5ac36743df849a 0x9bc557828b1356 0x2dcc56a80d10c3a) (w 0x19cc15f89ed0f9e 0x166427d84ff0922 0x1fb42c9858903e6 0x2dca488c84f049a)) (q (w 0x10c33987cf189a 0x16642808b530922 0x10541f485970b26 0x202448884cd1032) (w 0x1c1c4278d0507be 0x2a821efc24d0f6e 0x17b43a4888f029a 0x1a5c0e4850107de))) (q (q (w 0xafc2f584f50cae 0x212c26a8769118e 0x107e20f824d0942 0x93433d85ef1a5d) (w 0x34bc67645978c8a 0x211c2334697849a 0x105434b85f3020e 0x133426a88190ed2)) (q (w 0x107c40485970986 0xf7c3228989049a 0x19721efc7b70e0e 0x1a9a20fc64708f6) (w 0x197a2cbc0ef01ea 0x1a5e44e86490586 0x1f3a383c4b90601 0x16643468d130fe2))))) (q (q (q (q (w 0x1d2642788270b26 0x2dcc1368a2b0225 0x3643dbc1c9060a 0x344c38387cf1012) (w 0x1fc642782df0d1a 0x19d2423c5d50d91 0x10a41438491057e 0x202406c8861117a)) (q (w 0x1a3468987070f9e 0x213c41385930fe2 0x1fc60ff889c8e0f 0x272a425c05b12f9) (w 0x3ac69649118c8a 0x285415f82a70606 0x20f40d38cdd1066 0xf7c0e485951396))) (q (q (w 0x209c16f8645049a 0x1c1e383885b0e0e 0x2626292832715fd 0x1c1e12689070e0d) (w 0x26ae2fc82010be9 0x20ca515c49f1139 0x325c66e834112b2 0x256612683df0b2a)) (q (w 0x3bc07a80210d4d 0x2a861ba81130232 0x1fb42c484dd09ae 0x21c406983930e0e) (w 0xc02446c0d3111a 0xe5c46b43018d1a 0x10bc48e8027026a 0x4ec18084910852)))) (q (q (q (w 0x1edc176876909c2 0xfc3468d130f9e 0x1fb42c481130232 0x209c42780d30e0e) (w 0x33cc61d86e4826b 0x2024234841513fa 0x130c3a48819026a 0x4d6413884f0e0e)) (q (w 0x156209dc49f0a01 0xa8c0cb86311702 0x41c1768a870b9a 0x13544ac8769107a) (w 0x1c1c26184cd1032 0x13343834301849a 0xc061808134872f 0x19ca1cbc3970269))) (q (q (w 0xe5c589449f9a7a 0x1c1a1cbc3011012 0x2dcc24f4749927a 0x164c2cc8c6104da) (w 0xe5c3e78749049a 0x213c09a83011012 0xc064468818826b 0x3d4010869f1a95)) (q (w 0x5a4474439781de 0x322c14982bf1066 0x4d41ef8275154e 0x222c3b4449f849a) (w 0x37c08986e501e6 0x9d424f8cb1018a 0x1f3c180880907be 0xb7418143019032))))))) (q (q (q (q (q (q (w 0xe3c2fa42dd85da 0xb7224fc5a30cba 0x7b426f876902a2 0x195c38381c903ee) (w 0xa0409a8819104e 0x7cc28f41c98602 0x7ce1dc836683db 0x227c40481ed13d1)) (q (w 0x7b61ef82751a36 0x7220f9c3b503e5 0x19144d881ed83da 0x127c44e41f7826a) (w 0x162433c82e305c2 0x4d4322824d0fda 0xb7638384db09c2 0x20cc50a8c9f1ab9))) (q (q (w 0x314c2ea883d19ba 0x138426d82dd0cfa 0x117c08383410ed2 0x130c1ef8595146e) (w 0x4d4322824d0e0e 0x202420a882708d2 0x4d432281f7133a 0x7b43e781c9049a)) (q (w 0x4d612681351582 0x1e620e4c2ed0615 0x184a0f6c28b02d6 0x18642aa41f787fe) (w 0xb762e689cb049b 0xc06113822b0aa9 0x17ea0dbc1b70509 0x3d408a43df8412)))) (q (q (q (w 0xd3c228451f80c2 0x18922c4c5970d4e 0x164e2c881e30d96 0x11342cac3bb110d) (w 0xee42ca459989ba 0x1b2e2048d388b2b 0x19f22c9c58f0b25 0x191c33046e58c32)) (q (w 0x1b2e06986ca8e0f 0x1d263b782ed10b1 0x6f40e08221033d 0x2cb401a80e48ed3) (w 0x1ac0e047b79646 0x1fb616f888e8f9f 0x202616b868d1549 0x18940be81db04e5))) (q (q (w 0x1aec35b847f0ed2 0x1bec038834317ea 0x3bc2cb869d0d4a 0xe4c226831301ea) (w 0x3d407780050b26 0x197a0edc44d0626 0x2c6c0ed447f8c92 0xa04214842b068e)) (q (w 0x34c42e8409089a 0x1a343b041db8d96 0x192616b8455061a 0xdd2365ca870edd) (w 0x142c9890d076a 0x112c07783110b2e 0x76c60482811636 0x10a421583930a3e))))) (q (q (q (q (w 0x17d442240058812 0x34c002811283b7 0x6f465c81be800b 0x20661b081188df7) (w 0x209e204842b089a 0x20ce22883610229 0x302441983970231 0xe4c3da87a7104e)) (q (w 0x1420484290856 0x1024419842a800b 0x160698004872f 0x10aa413c6a504e5) (w 0x11343d280d91032 0x20ce4a680050812 0xaa241ec0d91a71 0x1a3418488a91242))) (q (q (w 0x84302484f826a 0xe5c6a687a70b2e 0x1ed43d388331812 0x364214842b0726) (w 0x14204894d0f4a 0xca41a18cf0800b 0xb5c346830c872f 0xb7453388aa8c0b)) (q (w 0x223609a8a629067 0x7e244fc1b10ac9 0xa9417382eb02c6 0x1892474c1350546) (w 0x1da2490c5910b1e 0x23ec426493d8d76 0x193457949598b16 0x27a632583749363)))) (q (q (q (w 0x19fa056c0ad109d 0x1bf2427c64d055a 0x90c3644a638dea 0x126437c4aaf848e) (w 0xb0c38d4af38956 0xdd4361819e8e37 0x6ca0cfc343068e 0x350c545405580aa)) (q (w 0x16cc44c82bf1627 0xc8c1a483969637 0x2d4e1ca8ac4872f 0x2dce0b281630541) (w 0x2e060b582c70515 0xda2626c2710d4d 0x1f1a032c34900ca 0x702630c82d165a))) (q (q (w 0x189c2a14c8b840e 0x327e2b58542992f 0x327a65cc5bf0321 0x21dc3e88c9f8a52) (w 0x7e2661c7c90f96 0x4d417741f9826a 0x239e09a88e685df 0x23d239bc1350e6d)) (q (w 0x4d446d48f5826a 0x251e09a894691b7 0x283a2e4c1350b91 0x4d452a4a0f826a) (w 0x28a609a8a2894ab 0x2a0a53dc13514f5 0x4d446f4a83826a 0x3609a800c91bf)))))) (q (q (q (q (q (w 0x21aa54bc135152d 0x4d4454486b826a 0x97609a825c9153 0x5a009c1350025) (w 0x4d45b34017826a 0x2dae09a8b6a96cf 0x28b25bdc13516f5 0x4d45fe4a2d826a)) (q (w 0x26ce09a89b297fb 0x2252456c1351159 0x4d449d4895826a 0x4d609a8ce29277) (w 0x2952671c38d0a01 0x2fac0de4d058d2a 0x344e120830297d7 0xa9a68dc00d0e61))) (q (q (w 0x89c4474d2d8206 0x19642974d2f8452 0x34f625689588cb3 0x3400b80130e59) (w 0x352e13281c89a87 0x346e00b80131a35 0x35360c185b70a89 0xfc1b54d538af2)) (q (w 0x35660a883069aab 0x1c426aec2d11129 0x1dc26afc00d002e 0x225445487910ca2) (w 0x181444b824f138a 0xb9c44a460585ae 0x23e23b8c30d060e 0x1dc41688a83112a)))) (q (q (q (w 0x23e64af8c9a912f 0x1f1a4afc56f18ad 0x5841494c5781b2 0x167429d4d6382ca) (w 0x359e0c3895e9acb 0x26ee0b189bb0549 0x946128825b03f1 0x1c626b4c0f3182d)) (q (w 0x35ae3de876f1116 0x7226b6c1871255 0x84433a41c99aba 0x357632384828423) (w 0x7e26afc0131abd 0x9d46434d6f85ce 0x321c31787d89ae3 0x165c1d983749ae7))) (q (q (w 0x35c27f8ad719aa 0x133442e8313099a 0x1024472840911a6 0x35d6059873095af) (w 0x18126bbcb2310f5 0x2c8c41646058d1a 0x23a407e8d6a9af3 0x614524876f04ea)) (q (w 0x292614b816102fe 0x1b2c07e83e51ad5 0x27b43b781a104ea 0x35dc6bc8a4905ae) (w 0x6840fc43e5929a 0x29261778a87057a 0x29243b18bfb0ec9 0x2cc05a8d71026a))))) (q (q (q (q (w 0x2cdc3db8d6d02d2 0x2df42108275165a 0x224209ac87b05ae 0x6143978895016a) (w 0xbb413a864905ae 0x1d844168c611116 0x34e441c40b58f16 0x19266b684090c0a)) (q (w 0x22460b08b2d0f45 0x1b2c65180b31ad5 0xb3c4f688950342 0x2d444886050c92) (w 0x34c1f28135129a 0x1456b84df136e 0x29260d28d2c8c93 0x1a340a881c90ee1))) (q (q (w 0x1f545fdc7570393 0x1432487770f8e 0x19264db84df15ae 0x1964312854f0df9) (w 0x19ec427847f0566 0x3dc1cb46598c8a 0x1bd4370822b05ca 0x113433d83bb0622)) (q (w 0xeec37a86590812 0x10ac226867b0622 0x21c442e84ab0932 0xe5e204864510b6) (w 0x181442e80eb0e91 0xf9409a80b51122 0x34c1cb800515ae 0x2d63248ca90c92)))) (q (q (q (w 0x1f540e48a4b0ead 0x1ddc3e380d3072e 0x1456b8649016a 0x2d61758d6e800b) (w 0x72c0e985790329 0xe5e00d86a6826b 0x1cba1f2c3290995 0x1a9a265c0fd0206)) (q (w 0x2a82302c0cb01ae 0x21c421583110726 0x137426b840901a6 0x19662ea867c8c93) (w 0x1bf664e89f919b9 0x14723a4cc1b0009 0x17da42ec68907e6 0x321c3c948718baa))) (q (q (w 0x15cc6b94aa182ca 0x306e2d98c9695af 0x206264bcbb90af2 0x1924204844d084a) (w 0x206634a8d4a8c93 0x13d4429876f10f6 0x32a607982e490f7 0x732324c6490e91)) (q (w 0x23fa3a4ccf5032a 0x5ea002c0050c92 0xb7c68946498406 0xe3e1c7836691ff) (w 0x20ea689cb7b0611 0x1c342aa80fd1ae2 0x209c35f801b033a 0x16340f081e30b26)))))))))) (q (q (q (q (q (w 0x1f343da87eb0b1e 0x1fae0778ac88d7f 0xd3c4188c9d1075 0x5e422886ff0682) (w 0x1afc35a800101ea 0x1fac3da81dd0b26 0x137c16f87671492 0x1024312867b0cfa)) (q (w 0x1ed42c7858d0b22 0x20ea0bcc005129a 0x16340cb81a70aaa 0x34c408941dd8b1e) (w 0x9b42c6867d05be 0x102431280d903ba 0x5e44a687b50b1e 0x1fe2002c0050b22))) (q (q (w 0x15920bcc10301fa 0x15562ba84098f36 0x23a22c9c9f90ac5 0x251a35ac27512c6) (w 0x2f7c15046bf94c2 0x1afe13a86be8f37 0x96c3f5cd1903a5 0x8f44fc83cf03f2)) (q (w 0xa9c2ba88670fb2 0x96e152827b0c5e 0x209e18289410c1d 0x25aa4a0c5750c75) (w 0x12b432e4a498306 0x177e2ef856294c3 0x184a564c4ed10b9 0x1a245dc4d198bc2)))) (q (q (q (w 0x28362e68a0c9a63 0x352e2d985790a89 0x15126b5c4c310ad 0xda26b7c5470f12) (w 0x21c25e4c5cb1792 0xdc3c4487195d6 0x7e23c4c5470a8a 0xa4414b827702fe)) (q (w 0x34462d18d109ae7 0x18ea6bbc33b11b5 0x1b41b54d7b8af6 0x12cc25d8d1a9afb) (w 0xf3c12887ea9aff 0x321c56b827b10ce 0x18c08a47eb834e 0xd246784d8181ea))) (q (q (w 0x15560d385549b07 0xc6a6c2c6bd1935 0x18646c24d8793ea 0x3f408187189b0b) (w 0x17341a389be9b13 0x12ac24c889c9b17 0x363e69b85ac9b1b 0x34de2d8864d1a6d)) (q (w 0x5721f7c3ef0a01 0xaa20aec89505f6 0x69c37e82fb85e6 0x364e1fc85209b23) (w 0x2852216c42d15fd 0x58c0e64aff857e 0x69c2bf4d9582c2 0x1a34266882a9b2f))))) (q (q (q (w 0x366e1e487a89b33 0x7e26cec97d0ad1 0xaa4317827b0bbe 0x2d41824d9f85de) (w 0x368e13285bb1b43 0x1e726d2c3eb06d5 0x18f26d3c1611a96 0xc9c4eb4da988e2)) (q (w 0x36ae11788a893af 0x36b622780eb1065 0x15c62b88577105d 0x2a926d7ca2d0b01) (w 0x36c616b8a970a22 0x6cc6d9c0b30549 0x6ce53e81e701ca 0x21ac18582d104b9))) (q (w 0x45253ec2ed029a 0xc441f24db580e2 0xf963438da88623 0x2e224e0c9c111d1) (w 0x1dea5c4c2a10d42 0x22f23bac28b0eea 0xbba534c26d14d2 0x36a633783050b76)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,792726454290980997),(33,1026920227353051177),(42,1035923583082487951),(44,170161456337575601869779096912309474443270),(46,126457663250599),(50,47833319546887),(61,11275468937),(62,14228553877),(63,68726255362065),(77,876638),(86,5192923324204900807452212732362902),(88,227806962269875431708943237124),(90,12819202210),(115,1026939476591943827),(116,55531042119757),(143,75564874335441879278280851),(151,633901773121805020831254225044),(154,596741507091464576815783280772),(157,53332018856013),(165,549711270910478344306795102350),(171,1071984270167023791),(172,16712081639),(173,1044931881915940873),(174,1157522422356033698),(175,2751627281),(188,1116980128896811128),(189,10773348923201055662084),(190,10773348927599370608644),(200,810742502202318980),(201,1026915284316102788),(202,1026919682631049348),(206,1324083581899038726),(207,2150158273491089234897139394732038),(209,594281345077933878622146601127),(212,8560329705974398263431),(217,69521056849064283098751108),(219,2213848007116476194855),(220,9445872497403442266260),(228,1139534412125585567),(236,118209446723743),(237,1080924390957080656),(238,11342766187),(239,66498779337617297264885796),(242,1806001728584532012),(246,262463237818372264576912883718),(248,138551150149807),(249,6375989316),(251,77380144857966263972266129),(252,102266259734690),(264,9445872506202152607909),(269,131957302001805),(278,140749233717398),(285,2542568099300901199494519804879232591740412044),(294,67627347927078),(296,1085469776657326242),(300,8560068465856640852101),(301,75264155630635960069537942),(302,102266460979345),(304,77380587593332631719485585),(313,1819486138784964626),(332,1121523314164293729),(343,1040435979474034838),(344,74961592143371466978656376),(366,62129319952422),(375,105014904504479),(381,801736952080752790),(384,56631426015279),(391,80273342496835),(392,32039855016569794759639046),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(406,68726255427661),(407,11953940565911115702276),(412,125358554316997),(413,116561924366468),(414,125358017388676),(415,125358554259588),(424,12027736550504854511622),(429,8389402655),(430,126457663250566),(442,15053020595190753755202),(444,923326993851793540),(446,247613398103503846055725809668),(447,932334193106534532),(449,71335183677961894102401192),(450,986377388634980484),(451,67077122302031),(452,119860593524899),(455,51132458647620),(459,1842045369547112454),(461,1080990366486618164),(465,1153060606586691772),(470,1139547610493493461),(478,4058707082415199346758),(480,1153060609606779061),(481,7584014415),(495,508950742452011053),(498,1139547609956532436),(503,62128917282833),(504,2271892347914856037619194541916176),(513,14831853648),(516,8560329705974331129990),(521,14351972260597132320786),(524,68726255394893),(527,68726725271643),(529,990910129817288852),(534,37783101282031965672341524),(536,2150158270771006118244577354039340),(541,66801010733996155004666020),(554,103365905481887),(574,53332421533776),(575,68726724984891),(576,62127776063527),(585,123314344747336099095494722),(591,563017031214809165),(608,138553499295951),(610,119687567288493311217205314),(612,53332421550111),(613,1008893737839919200),(617,53331683303455),(638,62128917282903),(644,8302003222551192674454),(646,9335178524913900683425),(655,47831507435527),(659,213861857525859),(661,15436906723),(663,4501496501875354673202),(671,128106796458149),(672,454892702778163205),(682,9187519004480455909510),(686,563017031214735452),(696,1121528814003601508),(708,123616465476733269268643844),(713,72544109506583723806933158),(714,8389255239),(715,1842020080779714564),(716,68725315878991),(726,13429734148748914294828),(727,307042983687519092713074475052),(728,13429788191944442740780),(738,1080994217999302828),(739,1135039063399170220),(740,633901471333153050184327495884),(744,18777597050402363529304283675741339692),(749,13503521126143398363182),(751,8892375605650314879142),(754,131957436235950),(755,131957436039342),(756,131407076245678),(770,1842018981268070406),(772,3557105669),(773,810742502202318997),(804,10773348932546904498180),(809,124259512541371),(810,138555311210682),(812,67077793103919),(817,68727060865116),(843,20771378196846996932004104412875571244),(844,1751936540138848260),(845,2751774756),(846,1769950938648330244),(847,1787965337157812228),(848,140750106255527),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,59380406575172),(853,3252503),(854,25994340227052891329839108),(855,1153060609606778989),(857,3252517),(858,12147933332),(860,3350821),(862,3252519),(863,103915996913826),(865,3350823),(866,1769972931565568044),(867,1787960941393371154),(868,1783483730447679532),(869,1134998375629815838),(870,1819512527466643500),(871,1842030525603495980),(874,53332153081935),(875,14352044320389790793794),(876,14499618272979467206722),(877,14794766178158820032578),(881,3350847),(882,7382786110),(884,3252549),(885,2990405),(887,3187015),(889,3252551),(890,14942340130748496445506),(891,14647120165776485146642),(892,14610298737421724516418),(893,88255274414892394825711620),(894,1080990919531282601),(895,7181475876),(896,463926292795170823),(897,563017030878765101),(898,3318111),(899,68725651497020),(901,130298906689572),(902,80273342496875),(904,756685010740740136),(905,1026900988382969956),(906,954843394345042004),(908,1134987379439861884),(909,68723436593188),(912,1080944183911415920),(913,2271904730338006202848682145497134),(914,14610325770565971460142),(915,963850593599782998),(918,1035908187637710950),(919,1008886589873487968),(920,810728206269186100),(922,1044931881915940884),(923,127006345101462),(926,9445872508950864920789),(932,70126110063690805182537894),(936,60479448473622),(941,711649014467035166),(948,10847144905045612494854),(952,1153024870042583200),(954,633901772789227611178028793876),(956,131957435777167),(957,486444288650321940),(958,454900949786730537),(959,2150098844208105591415719610859524),(960,72544367720448565267652758),(962,59928753053766),(964,8560320698774942154901),(966,68726859505751),(968,125906632220841),(970,1220745),(972,2150098844208105591415721020260358),(973,801732001526374431),(976,9445746396616225054880),(980,1117012568181407864),(987,139102449475730),(992,486444289120182308),(999,26391030824977),(1004,1044962122311188649),(1006,77380587633869427754893516),(1008,1035926876180766772),(1010,14647138180723541983236),(1012,7785287196512965771396),(1013,72846340961480782017478806),(1014,12818817134),(1015,77380144799411771899838671),(1016,2150158270771006118243477641109550),(1018,60480052510807),(1020,1116972980930379896),(1022,454896551270432809),(1028,9335079445721897148584),(1036,1085491216597123231),(1043,77380144848956863211241594),(1049,82470956228702),(1054,55531042127925),(1059,14610330274165867102252),(1061,117661570228375),(1063,6308732987),(1067,56631157776466),(1068,12752167062),(1069,8389378110),(1070,76473450434700800018735264),(1071,563009333223923780),(1072,6308913214),(1073,46733271146546),(1074,131401304367238),(1075,1071984270166614182),(1076,67077793439806),(1077,1153024869572804753),(1078,8302039248048467902494),(1079,77380587570808037050065044),(1080,67077793480751),(1081,4026966066),(1082,14631198875),(1083,8744567407048492089396),(1084,141303955292256),(1085,9298172415982827339806),(1086,60480052568134),(1087,1116981226327769118),(1088,12950091770787864870978),(1089,55531041751060),(1090,9335137996365948010692),(1091,8389509214),(1092,70126220951341720818466950),(1093,11342700679),(1094,9335183004320849477782),(1095,8389509182),(1096,12148039804),(1097,14026547294),(1098,102266461036706),(1099,1153060604170485920),(1100,9445872508951536042172),(1101,1153060608666992819),(1102,262470492037476332793191841836),(1103,1044962122311188615),(1104,117110606307475),(1105,563000534983155732),(1106,12751913107),(1107,55529901023268),(1108,77380587498732848208527522),(1109,62129319952446),(1110,105015978401969),(1111,1071984270166769833),(1112,104465350074518),(1113,127554691555464),(1114,16712081577),(1115,6510305342),(1116,77380587593335931865440464),(1117,14161330326),(1118,6308741171),(1119,1139534415481462938),(1120,382843355748802580),(1121,1335446),(1122,8389402677),(1123,8389361724),(1124,8389492796),(1125,121508719468666),(1126,131957436063918),(1127,4612194980717128228932),(1128,1017933926738911410),(1129,53332153090118),(1130,45633759518740),(1131,262468981064678267941168398340),(1132,2150190453584585897409895756611588),(1133,76171182117838041390874820),(1134,76171182140357687318487176),(1135,1139514621721690274),(1136,8389361723),(1137,67103426624810402723315854),(1138,53332018872340),(1139,623994323909329235074650570885),(1140,11946786966),(1141,103912238432364),(1142,12148048020),(1143,8560081976655388745861),(1144,990910679573217301),(1145,463926291520200745),(1146,815240603667447956),(1147,454892702644117542),(1148,10847149439983603220503),(1149,8389492828),(1150,626461136084909589234153734276),(1151,103364830945329),(1152,53332018872373),(1153,486444289657053225),(1154,7584096348),(1155,7584096350),(1156,5838725128),(1157,8389402718),(1158,5369282601),(1159,1237000),(1160,68727060881502),(1161,2150170652891555898194179481714692),(1162,7584096343),(1163,55531511914516),(1164,2292182188181463838263381710028846),(1165,6778749013),(1166,414377898519330836),(1167,91811972677640),(1168,7181320242),(1169,55531042029576),(1170,9445818460804647608401),(1171,2751643665),(1172,117658348167263),(1173,12617949348),(1174,4698177577),(1175,1026919676791791668),(1176,8892402627796626964589),(1177,1237012),(1178,563017029805252677),(1179,68725651431484),(1180,8707908163813708038348),(1181,1040433780048076967),(1182,14462706743492684611590),(1183,7584096323),(1184,140754200354985),(1185,136904768676053),(1186,62128917102633),(1187,103915996954786),(1188,7674606730970861240456),(1189,696328),(1190,696361),(1191,125906699329709),(1192,563009333223923732),(1193,563009333827764284),(1194,815220258809544789),(1195,55531042111558),(1196,16912310364),(1197,1122324),(1198,382843355278901268),(1199,1040457421158686884),(1200,103366241173637),(1201,99517749108884),(1202,46732801359908),(1203,11275468809),(1204,16980582632),(1205,9335097462319832473764),(1206,6510329941),(1207,5704687624),(1208,5704687657),(1209,104465417109565),(1210,7342659923133277651031),(1211,855787295105867921),(1212,1220630),(1213,53332488658964),(1214,117661570228358),(1215,434184),(1216,163845),(1217,999917878962200726),(1218,8560320698775009263749),(1219,335894),(1220,563012082741321813),(1221,454892702174330888),(1222,335892),(1223,434217),(1224,8191210140627843006487),(1225,963862685744357416),(1226,137454121820307),(1227,53332421566534),(1228,1080962873125691444),(1229,1139534415213011140),(1230,563017031214342189),(1231,113260906021007),(1232,83018967040070),(1233,549501283859177503),(1234,68725987065936),(1235,68727060832343),(1236,8855401042257464008788),(1237,62129789599789),(1238,1044961022799618212),(1239,972895731307806868),(1240,6308716575),(1241,139103321735313),(1242,14831853662),(1243,8389320789),(1244,3221561382),(1245,117659690885278),(1246,6912925727),(1247,495452589698629654),(1248,954860989081362564),(1249,140754200305879),(1250,1153060604975915181),(1251,7583875089),(1252,68725181661204),(1253,67077793439838),(1254,140754200305877),(1255,136905372786913),(1256,1044962122512515238),(1257,1121523316177813670),(1258,117658348609669),(1259,6778691666),(1260,16711950551),(1261,8302007728900404797638),(1262,12617949317),(1263,1013428127954141332),(1264,1013430327178879174),(1265,118761685827731),(1266,1117010915222388856),(1267,10133602312),(1268,15053097165180512075842),(1269,68725181653069),(1270,103915996954748),(1271,1062975421308764229),(1272,60480052568102),(1273,1026924081684324520),(1274,13356122247),(1275,103366240927781),(1276,131957435981998),(1277,33551491928950896100589612),(1278,9335065929974877429893),(1279,463922444504711231),(1280,9445746397715736690781),(1281,77380587593332632860598448),(1282,62129320009766),(1283,16106971203),(1284,62129655570480),(1285,9445746397716005126289),(1286,67627549253702),(1287,9445818436614452674719),(1288,77379554463065167451390111),(1289,77380144799408473029337248),(1290,563017031214735420),(1291,1071983720075149383),(1292,1135024764445753439),(1293,70428452361209934345814166),(1294,11946737687),(1295,11945697303),(1296,136904701681880),(1297,7583858705),(1298,62126970707985),(1299,140749435166880),(1300,1153024869572796561),(1301,17614238568165740802326436309092384812),(1302,139104395477152),(1303,127006345150639),(1304,56631157776406),(1305,126457663250575),(1306,68010268703105347361185942),(1307,1013431976379195542),(1308,1121518367436087446),(1309,103366240837765),(1310,103366240018453),(1311,9445872513900143747260),(1312,495452589295714313),(1313,1080990368634101844),(1314,9445872495206566863053),(1315,1044962122310688903),(1316,9335097462319832473769),(1317,5839167519),(1318,13221101609),(1319,124806717800596),(1320,1085494519158849702),(1321,43985028849681),(1322,1153054007906025632),(1323,127005539614855),(1324,1153054007906115744),(1325,1031423832416747653),(1326,16040476847),(1327,12148138134),(1328,68727664902229),(1329,262474119626695511910847709250),(1330,62129319575569),(1331,10066845735),(1332,11140841523),(1333,56631627399206),(1334,56631627538470),(1335,1153060608666992763),(1336,9445872497403912102053),(1337,12684599381),(1338,16711950549),(1339,8855391997672062066729),(1340,14832083004),(1341,9445746372424016085151),(1342,1153060603700699281),(1343,104465551253639),(1344,9335065929974743187604),(1345,139100905914530),(1346,1071984270167023814),(1347,11141374102),(1348,1130533264211607716),(1349,77380587570812985120686244),(1350,1135032458745126981),(1351,68725315715103),(1352,125355601207437),(1353,990909030103941189),(1354,563012082606710825),(1355,77380587534757796332716192),(1356,62128917086216),(1357,6510256196),(1358,554663032026981189669787058334),(1359,1080994217999302821),(1360,92919672520806),(1361,140754200223957),(1362,77380587534779238151790760),(1363,12617949332),(1364,999917878961815702),(1365,16980025385),(1366,68727060791341),(1367,14610330271413866733609),(1368,508967237811044429),(1369,138553766846531),(1370,65541),(1371,7584178224),(1372,1117009263874285661),(1373,7932901679850289528979),(1374,1026909232437641232),(1375,5838807071),(1376,8389533793),(1377,68727060865084),(1378,307042076661112988414421516332),(1379,50583642480660),(1380,76473450434699699634307231),(1381,11946680470),(1382,14429864095),(1383,14429888671),(1384,12751003668),(1385,53332421550148),(1386,794715),(1387,1085494517078237334),(1388,5704507411),(1389,16912310332),(1390,1153060607593251003),(1391,108313439215748),(1392,3221561380),(1393,8117540287063797440645),(1394,6510215199),(1395,222655533981702),(1396,62129320009798),(1397,8187682863),(1398,55531042111496),(1399,55531042111529),(1400,130299712094288),(1401,119688268305299409180672066),(1402,2080440327),(1403,1787975785739788319),(1404,15053034108739421585474),(1405,1237033),(1406,6510256159),(1407,851249057237966949),(1408,9298185950420471021628),(1409,6308634671),(1410,1220616),(1411,563017030409003053),(1412,13355319304),(1413,108312969494662),(1414,33853833920188962826453008),(1415,548905),(1416,6510116881),(1417,5192923327529778987898149756379156),(1418,11252991316006586122306),(1419,1135025313731870844),(1420,6510313503),(1421,633901773564567414845756317716),(1422,59380540940324),(1423,1026907583170748508),(1424,56631426277455),(1425,16980025492),(1426,6510207044),(1427,59380540940356),(1428,55528558764037),(1429,119687567288490562035482690),(1430,16980025508),(1431,1026940575633997924),(1432,68726255476821),(1433,262470492037476332790708486148),(1434,76170185763930494244798588),(1435,139100369035433),(1436,1080983771162443888),(1437,88255311515560969450618884),(1438,139104932995241),(1439,7382483003),(1440,2271899778577775274351287710793772),(1441,2271899778577775274351287710793789),(1442,15053047628335000698926),(1443,1085495069049110703),(1444,981902380337037398),(1445,6107619398),(1446,140750106263727),(1447,55530034888709),(1448,140750106263711),(1449,307042076661112988413951754284),(1450,9445588753034396295313),(1451,9445818437715709124753),(1452,999917878961684551),(1453,1135043453593067613),(1454,180231),(1455,77380587570810235804811452),(1456,9445872508951535780027),(1457,1026924081281597608),(1458,9445872513900143411373),(1459,633901773896662832675353378978),(1460,13221019656),(1461,1026940575633998021),(1462,14942340134597927993410),(1463,14610298741271156064322),(1464,1121517267924459668),(1465,1556643),(1466,117110136406149),(1467,68725987065941),(1468,12752166920),(1469,132503634845858),(1470,12617949347),(1471,138000857333908),(1472,29140078370836),(1473,999917328869679127),(1474,68727060832341),(1475,62129320009815),(1476,9445768898119808204968),(1477,7859209291242790887558),(1478,508966138433806377),(1479,69823657410009289765077124),(1480,127005539819679),(1481,68726255534157),(1482,14646949005897947717636),(1483,999917878962176071),(1484,130307430326404),(1485,12027736550504988786756),(1486,56631426293839),(1487,56631426162767),(1488,13355319364),(1489,10847149425138585632807),(1490,7674638256168252850309),(1491,121510263562405),(1492,14647174208971610841094),(1493,981902380739747991),(1494,6510329873),(1495,11140587543),(1496,62129655570529),(1497,139104932864216),(1498,97314363203601),(1499,9335178533710866424028),(1500,9445872513900143747292),(1501,69521536635570077949935753),(1502,860279894314836008),(1503,16980582616),(1504,139104932995288),(1505,508966138030718993),(1506,69521204589670402033369222),(1507,62129319985231),(1508,8560329705967418114056),(1509,8412530547011919970436),(1510,9335178527112722612397),(1511,6912958551),(1512,8892375604550803300525),(1513,9187550532977523703905),(1514,1062977070912282788),(1515,140754200436965),(1516,1121526065091354820),(1517,756692158707171368),(1518,972895731307823254),(1519,105011749773343),(1520,7859128219301800099880),(1521,1121523316177813639),(1522,12752167047),(1523,139104932995301),(1524,1035932380047982760),(1525,855766395324235784),(1526,7010564481112278597672),(1527,140754200355045),(1528,139104932782293),(1529,62128715882575),(1530,262471701406067351385574752260),(1531,10810269458237556883522),(1532,55531914567716),(1533,76472859936199317129691166),(1534,7010609527005029589137),(1535,815243898041131048),(1536,9445872506202488479932),(1537,8389435477),(1538,972895731307823239),(1539,486444290798026772),(1540,52232909922324),(1541,5839044627),(1542,696387),(1543,1126026915805282482),(1544,8389156914),(1545,990910679573217413),(1546,696342),(1547,434198),(1548,548872),(1549,9335183037310225391812),(1550,7248584771),(1551,76473450434700800018350225),(1552,6510272579),(1553,5839020054),(1554,14026326084),(1555,55529833930793),(1556,70126147164355531113824388),(1557,8892344075504718577824),(1558,5704802357),(1559,5192923325414011198102466804883604),(1560,77379554490087314904318097),(1561,972895731106570390),(1562,6912925715),(1563,9335174021313602404500),(1564,972894631594926228),(1565,999917878962176135),(1566,1121518367436087431),(1567,72846340682231216505757705),(1568,633900261816965561004399952032),(1569,9335137996365948010660),(1570,70126147164364328817426564),(1571,972895731106242695),(1572,12080816263),(1573,180241),(1574,15089733919010300411908),(1575,77380587633858427940462738),(1576,1153060609606779053),(1577,68727060881470),(1578,9445818463007429755049),(1579,1008905279020638229),(1580,1139548159779504309),(1581,549710667370013849059780083844),(1582,1153060608667254995),(1583,60480052543575),(1584,1008896484806754356),(1585,1135039063399170237),(1586,999919528296767623),(1587,8389304373),(1588,77380144848956864620781744),(1589,14966071376),(1590,77380144848956864486310063),(1591,53332488675359),(1592,75264118773202451481403598),(1593,999919528296767638),(1594,8389361717),(1595,70126147096801536703266948),(1596,9445746397716004733009),(1597,9335137994716412084412),(1598,104464745938995),(1599,60480052568151),(1600,1008928926910234782),(1601,14161526934),(1602,9335065929974743187652),(1603,127005539770518),(1604,1008928925903593630),(1605,490918750682685448),(1606,981901280825409620),(1607,131957436039345),(1608,9445872508950931742893),(1609,54432000286740),(1610,1153058409375604949),(1611,77380587593330983257538729),(1612,584377824689863841435209760933),(1613,10847149439983603220486),(1614,127008962560169),(1615,1085497268072390852),(1616,136904567357609),(1617,792726454291046533),(1618,563017029805056045),(1619,5839142943),(1620,11732521078685365026839),(1621,53332153114646),(1622,139104932864213),(1623,127006345150633),(1624,959366238378991749),(1625,51682885648403),(1626,56630687973398),(1627,563017029335531597),(1628,76473302878739515617616004),(1629,8389402641),(1630,131951059804241),(1631,12752167078),(1632,55531914371117),(1633,59244006547491298290204724),(1634,2515298598550835422096582739853378),(1635,18777495625973433720823837405930176548),(1636,7382720599),(1637,7382687775),(1638,50033618206751),(1639,262472003526792244406432153644),(1640,46733271195701),(1641,77380587633869427217891501),(1642,6510329933),(1643,1139547611097530584),(1644,17946728128607861300258957993254961196),(1645,1071984270166507670),(1646,130857387729065),(1647,8412679160296561352741),(1648,72240992499850645983035528),(1649,53332488593477),(1650,1319590975911280644),(1651,2028404386586195586886435954900998),(1652,32038674249289998237229062),(1653,139104932864215),(1654,62129789739056),(1655,1008926177124515936),(1656,262470492037476332790507159556),(1657,122060287959187),(1658,1044931881915957381),(1659,1153060608667254963),(1660,549710667369995814319500083332),(1661,1153051809486839968),(1662,67077793480783),(1663,5839142991),(1664,5838725140),(1665,8117526774614708363397),(1666,1085491217402445984),(1667,564568365803740094410720460841),(1668,6778789973),(1669,55528894365737),(1670,6376087637),(1671,56631157776446),(1672,2535581007852476998544656895000622),(1673,77380144641767090962055328),(1674,1237045),(1675,163857),(1676,77380144848943670346776751),(1677,981897982156111924),(1678,52231030431764),(1679,9445746396616225063057),(1680,2150190453584401461496005454520324),(1681,4026966052),(1682,55529364168745),(1683,6510272592),(1684,8302034736750850654350),(1685,549711270910478344857154936974),(1686,104464746012807),(1687,8388993063),(1688,9335178533710396661980),(1689,68726725238869),(1690,999917878962077704),(1691,307046308233595102631970586668),(1692,55531042127892),(1693,255045269358210324930184134660),(1694,138546854584405),(1695,98410317651988),(1696,9224389965823309422612),(1697,1035947774888738918),(1698,212945635988693620552458354692),(1699,8389402704),(1700,4058747620857078947877),(1701,9335137994716478775460),(1702,8892375604550803234985),(1703,6510190600),(1704,46733808074805),(1705,1085493419445690537),(1706,43985162919943),(1707,5369266217),(1708,1153045212417196191),(1709,2535563670948496279326199803920428),(1710,4612109407376003186714),(1711,981897982156013608),(1712,1765445692438200350),(1713,12148039828),(1714,563012082606833700),(1715,1040457421158785193),(1716,5838905375),(1717,122602459422802),(1718,125906699329705),(1719,8560320698774942154884),(1720,127005741097110),(1721,6936791018916199809172),(1722,6641507992001781465140),(1723,623994323909329235074583462020),(1724,1008905832266432608),(1725,140754200338601),(1726,5369282577),(1727,9335065932723052249140),(1728,5838635015),(1729,2150158273491163044394182490865668),(1730,14647268793909097332742),(1731,896314193254432900),(1732,1134994527406293116),(1733,62129319895062),(1734,2535563671855448907461402672087084),(1735,277331515939669825596911108140),(1736,72544072604061986840633494),(1737,77380144799410672119685280),(1738,127555161366691),(1739,9150666052578913362087),(1740,9482766000939929952343),(1741,9150661540731674001528),(1742,71939609680763667063554182),(1743,596757225156261413453569450134),(1744,1153024870512427170),(1745,77380587593335379156344994),(1746,53331011706888),(1747,9335083949867857633392),(1748,633901773896662833774529364127),(1749,77380587498734498214191266),(1750,508963389050642514),(1751,76473155309316913847615648),(1752,633901773084934052880525361314),(1753,97867676164243),(1754,2751643668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696131,get4 s2696131 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696131 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a6dbc1510ea9 0xc2265cc5431972 0x93c1824db99506 0x22cc44a81d29b77) (w 0x225449d81cc9167 0x14a43c881871492 0x164e2c985649b7b 0x2cdc6dfc0b50541)) (q (w 0x21d26e0c275034e 0x50e0a4814309ce 0x344a6e1cb370169 0x13403b4d1385de) (w 0x20840e487629b8b 0x37261768b729b8f 0x7b23a4c1a10e91 0x372e15f8a83043e))) (q (q (w 0x185a6e6cb6116f5 0x16ec0fc4dcf8b72 0x19445a386751ba3 0x185a6e9c6710c4e) (w 0x37561c185450416 0x375e1c1820b0a89 0xe0a5eac56b17a9 0x45a6ecc66d0c4e)) (q (w 0x6b417d4ddb80c2 0x377619d8cb885f7 0x8462df821112d5 0x17424b5ccc91139) (w 0x8fc6ce45cf8b9e 0x2b7a048c0950122 0x9d465845d18066 0x27f623489fc95bf)))) (q (q (q (w 0x369a501c6891405 0xc5446b4d9d82ce 0xbd617a88ac91af 0x31c2456c40f1999) (w 0x195c6614c7188d6 0x26ee0b289ba9987 0x23d2666cb7d1ae5 0x162c68848f59ac6)) (q (w 0x24662c589189a23 0x36f26b1c68b1b45 0x1e3c6e34d738ade 0x173e2c685ce9b47) (w 0x36c2048c2370121 0x15cc3f54da78d1a 0x67e1a4819e8fd7 0x67a37fc6ff198d))) (q (q (w 0x6cc5b1419f8626 0x6ce13a89dd0522 0x19c433a86511ba1 0x36c631582a8998f) (w 0x32743f583cf1095 0x8242fb47eb99ba 0x36f60b782889097 0x2f526e3c2d313e5)) (q (w 0x123a64cc5291932 0xb7c3404dd18246 0x18bc2e582a91bbf 0xd0407585650ace) (w 0x378626688d3089e 0x7e2500c4c31401 0x19c256ec8df15ba 0x8f437e4de38c4e))))) (q (q (q (q (w 0x379e4c687ae9bcb 0xa223bac1710ee9 0x193c3ee4de984e2 0x12d425e8d5e9bd7) (w 0x20a4656880a9bdb 0x1f0c65687c69bdf 0x133e26784fe9be3 0x22a26f9c0350889)) (q (w 0x2fd2129c30904a6 0x1a41ed8363132e 0x46466a84ff132f 0x26343d387b51326) (w 0x241c3dc4df5888e 0x6b463e4df79326 0xb645418287016a 0x6b40fc4c7d857e))) (q (q (w 0x37ee4c687a49bf3 0x5226fec16f0ed1 0x32326ffc4ed011e 0x1eaa700c4b30976) (w 0x10fa701c005131a 0x6b46d84e0581c6 0x22a618486711152 0x36c26f3cdf51bcd)) (q (w 0x22a633888a902c6 0x31f40b281630551 0x1dec3b14df59152 0x7e4600859b0b7e) (w 0xbac17387531506 0x3ac0798df505da 0x1dee6da868d0972 0xbec31780910285)))) (q (q (q (w 0x1d5c17688a91506 0x12e422380eb01e6 0x36d4048c7770d1a 0xbb43aa41438ef6) (w 0x1dee07580f31bea 0x22a610381fd0bf5 0x50c3d2877b0225 0x1cca0a1c68d0972)) (q (w 0x44c079875500d6 0x50c0a881530232 0xc320a1ce031bce 0x96a3bdc3071b56) (w 0x96e0d3854d1542 0x15d42aa805b0fb1 0x133e1f484ce8aab 0x2a8625a84bd0f51))) (q (q (w 0x7e26d5cc8f039d 0x69c444422f845e 0x379e1f185f49113 0x2d433782150399) (w 0x321c153862b05f2 0x21426fac897034e 0x1d245414e03922a 0x374c13287eb05b2)) (q (w 0x1d5a3a4c68d0972 0x26643e347eb9a02 0x14a40c489849ba7 0x159c43389749c0f) (w 0x218433d82df0b96 0x25d62668de10c36 0x1f640b483cf1b55 0x9b431788670512)))))) (q (q (q (q (q (w 0xe546674dab834e 0x22f432c85390a6e 0xa0e30e86210506 0x36ac6f0ca471111) (w 0xc6c3ec4dab8c5e 0x379466e4e09863e 0xa2413782829bcb 0x256c0e742838516)) (q (w 0xdd42cf8de69c17 0xb1c3664de79992 0x5d43bf4e0d8582 0x379c2ea8e0d0516) (w 0x3d407785970d4a 0x150419588a69c1f 0xe7419e417782ee 0x229e6e489ba8a83))) (q (q (w 0x464079806d0e65 0x26ee0e489b30226 0x1d8c0bb83c31c1d 0x2a1c3ac87670ed6) (w 0x69c08980eb01e6 0x383e48387d09b93 0x15cc4dd8dc91ba5 0x31f46fa4dc98ade)) (q (w 0x1fac63ec11301d6 0x4523f5c68d0392 0x74c02f8dab143a 0x69c63e868b02ba) (w 0x28744ba87c6943b 0x37243f581a7088e 0x50e0a18447114e 0xa1a3f5c27b0551)))) (q (q (q (w 0x18bc1504a1d84de 0xd042e582df0ad2 0x113c229875110c2 0x172c50b844c98fb) (w 0x376250bc68110c2 0x5c43e04dab8422 0x33dc30088668f83 0x4c00b83189b93)) (q (w 0x374e19b83310712 0x2dac00b831d0885 0x2dae1c48013001a 0x37d62b981a712e9) (w 0xdb41b583251b05 0x30640868c229b07 0xc4c18a844c9833 0x1f941dd87249c23))) (q (q (w 0xa9a392c4530ea2 0xf8c5264e1380b6 0x101c20786f90886 0x24f2526c44f0fca) (w 0x3440a1493d8d3a 0x299e0758a669c2b 0x1f1a6edc0f51bb5 0x1ddc26684df17f6)) (q (w 0x1d5c0798c7c97f7 0x2fec0d387770392 0x385c48387c69c2f 0x24408b4bfb97f6) (w 0x1f0c26f875702a2 0x1d5a70bc071000a 0x246079809102a2 0x12e41e18e17149a))))) (q (q (q (q (w 0x143df87cd0f86 0x1f1a526c7a50fa2 0x33c5fd8a4d122a 0x38543e88143018a) (w 0x1d246fa87c6949b 0x1ddc3e184470ae6 0x8ac4304749800a 0x1c963928751089e)) (q (w 0x1f0c0678e170122 0x1d243d285eb0f7e 0x2cca048c0050a9a 0x261c3a8c0f507b6) (w 0x33c66a84ff15aa 0x1d243d287bf0f9a 0x293404887c7099a 0x31ba048c1431c2a))) (q (q (w 0x12f468d41438922 0xbc04e4749896a 0x103c2274a4d8066 0x17e42d38846889f) (w 0x1be455783e30bf6 0x1a7c07c87e48b4f 0x13fc56a8b2a81f3 0x129c44e484799aa)) (q (w 0x20842cd87c0955f 0x2a4a595cbb90cda 0x1dd43be8a93818a 0x2d163678b4497f7) (w 0x19d432885bb1a25 0x166c4f74d138ce2 0x37d66b4876493df 0x326270ac1711639)))) (q (q (q (w 0x113264cc5b30ad6 0x3d40f64e178c3e 0x3866068811301a2 0x77a549ca931205) (w 0xc120efc4070c3e 0x5fc1474e1b84ca 0x10ee21d85489c3b 0x36a4177862b1c39)) (q (w 0x387e16b82651c36 0x25844e28dcd0325 0x387c596827516a2 0x38c2214e2185ae) (w 0x34009831d1c47 0x16f46e98389002e 0x389e6b487549c4b 0x38a6150819714d9))) (q (q (w 0x2e22713c98f1c4d 0x345c39c4e2b816a 0x263c3b980d114fa 0x193c6e94e279c4e) (w 0x19ba64bcbb9192e 0x8ec0aa4a9f953e 0x36a45b385bb0c02 0xa5c3158a910cde)) (q (w 0x2dec21b83050522 0x2a5c6e38aa50c76 0x2f9c16b8b7d0c7a 0xa5c3158a9e8477) (w 0x2a9425e84370522 0x208a548c63d05ae 0x1f1c3d788211c2a 0x2fec3148b2a953f))))))) (q (q (q (q (q (q (w 0x110c19089029657 0x19d4481c6290b36 0x31459582bf0ce2 0x36043bf4b2b8eea) (w 0xa2c10f817516cf 0x54468982bf1506 0x35a4068875502ee 0x2df63da87730f4e)) (q (w 0x18a4310870b176d 0x5c425c8bfb0ffa 0x300448186708e17 0x1dd4062870b057e) (w 0x87c70c470b8972 0xafc5dbca831207 0x2fee3f1878f1062 0x1f8463f89251219))) (q (q (w 0x1f243d285830f96 0x344e037836a924b 0x36063e3898f0f5d 0x36a622180c51635) (w 0x217470ac3d30c25 0x182c2214e1987e6 0x35a43a9460b8a92 0x5442f08a830ea7)) (q (w 0x38661f98e190c26 0xbfc5bd8ac90ea5 0x34623a9c2d11c32 0x2b261688a8316f6) (w 0x9d459689610325 0x2d340fc4e1985ae 0x10ec0c5878b1c5b 0x2d8444c86270c56)))) (q (q (q (w 0x1e2c16b8a3f1b9a 0xcac29c4e2f8b66 0x2a0c663417382e6 0x114c50f8a6c8a73) (w 0x12f46774a1f868e 0x331e64b84b5896a 0x29241288c6d03f1 0x15e42d986270ca2)) (q (w 0x5d40bb8b6684a3 0x371409a4b678516 0x2d40d088b113aa 0x79c13281c91366) (w 0x12e4636c53913ab 0xb5c1474dc5888e 0x2daa718c16102ca 0x21be39e886f0b72))) (q (q (w 0x1dd2128c251192d 0x325e41a8b6b81a2 0xafc54189030fa1 0x12e4327867118b2) (w 0x1e7442287f30f72 0x189c314860a9207 0x300433682d905ae 0x240c59c8dd30b7a)) (q (w 0x34ac0a449038972 0x54427682ef012a 0x2a0c3e88d690ed6 0xe0416c82d705a2) (w 0x25fc3e840958f3a 0x6e259cc7b900e2 0x12e43388629185e 0x6bc1ab85688373))))) (q (q (q (q (w 0x37c1bf8e2b0bc6 0x7e459c81b901c2 0x378c2df862b0ca2 0x1e7404a8c010ce2) (w 0x7243b540958972 0x6e605980e2835f 0xb5c70e85c51801 0xd5e25c87dd0c56)) (q (w 0x184a3eec6291909 0x35ac28b4b398bd2 0x30dc437840707e6 0x1c4582846f0972) (w 0x11bc31c857110df 0x14f43ee45718f62 0x14f625c8c010ce2 0x374c7128c5d1909))) (q (q (w 0xe2418e46398972 0x11bc29e83ac8fbb 0xc9466085ae8a7b 0x5c447987fd163a) (w 0x324456e45af8a4a 0x30de1f98ac8985f 0x2425d5cbab0c65 0x2444114c5d8502)) (q (w 0x103c2eb85ae990b 0x34ae42b8c7f0c46 0x1aec27f83e10db1 0x31fc47c840f0bae) (w 0x264c1a38a3110ae 0x149422387a70f6a 0x195c2668d2a9ad7 0x309e6b58c270bd6)))) (q (q (q (w 0xa044c780910f65 0x31342d74c27984e 0xe5419584d706ea 0x2a7c47987011a56) (w 0x12d404883b11046 0x1f7c41287af1656 0xa042f58657184e 0x1d8c5ab87448b5f)) (q (w 0xb7c6b48bfb175a 0x2a7e266885710c2 0x1ec454f8091105d 0x16be14085af1042) (w 0x1d5254fc0cf0225 0x38647108c910286 0x1d420a1c7730f4a 0x13fc66a8ad5019e))) (q (q (w 0x30840388119022e 0x16bc26681430136 0x1d46062898c8287 0x50c3d787c71af2) (w 0x14020a1c5af0cae 0x2cae1f085af894e 0x3092613c2d71549 0xc846e98ac9068e)) (q (w 0xb5c64c860b0f66 0x189c314864f05b2 0x1dcc2d98bb91132 0x224c5b98ac8989b) (w 0x18a42d98da91ba6 0x19fc16f88990c9e 0x224e2668bb90c86 0xc8430987e11849)))))) (q (q (q (q (q (w 0x32643bb860b16f6 0x22642d982d705b2 0x2ee432886290c4e 0x190c33d85cb1126) (w 0x346a449c4cd1772 0x309616b87771592 0x224e26689b51125 0x189c16c82d70705)) (q (w 0x34ae2d98bb91132 0x110a449c8930285 0x3602146ca8b051a 0x50e44981431c5e) (w 0xc84449c3471259 0x156431081b69517 0x1dd20dbc34718be 0x33ec2e247759526))) (q (q (w 0x2a4e2238df68b8b 0xafc04d879d176d 0x133448384cd1842 0xb5c54984cd1c1e) (w 0x1abe32186ae976f 0x36b25dbc143176d 0x263267dc9cb0c36 0x18a431a847511e2)) (q (w 0x111c27d84910ce2 0x50c5db8a93099a 0x2ede2cd85429527 0x37626b5c1b10541) (w 0x1534504859b0b0a 0x17340db8d818c6a 0x349441080911046 0xafc16c82d70f8e)))) (q (q (q (w 0x2a4c3d781431052 0x36c0cd86a69b53 0x5ac5c081bb019a 0x17e41c88375158a) (w 0x3362e68a091992 0x24441185cd036e 0x34946d484b50762 0x1f7c32b82d70f8e)) (q (w 0x2a4c41487af104a 0x1f1a0dbc2bf0286 0x166c3148775154a 0x6dc3d786750ce2) (w 0x32123baca931042 0x9bc138802511b2 0x1ff43be828b0b42 0xa0441287df0f82))) (q (q (w 0x1bfa2d0c17111ee 0x173429281991992 0x23dc2d082c1190a 0x5c414083b10fbe) (w 0x17bc137896a8b43 0x90c3e087fd0b3e 0xb94141459f848e 0x1b1436e8d6901a2)) (q (w 0x90c123859f0582 0x20943ef81710b42 0x2d443b042838762 0x386406289c51a02) (w 0xa0c3e386571af2 0x1ebc4108775096a 0x2a4c0db81431052 0x1d0c5aa87608507))))) (q (q (q (q (w 0x90412484df05be 0x17346c089cb0cfa 0x16fc32180911046 0x20a43d786750ce2) (w 0x167e0db81431526 0x35a43b082ed16a9 0x33412082490e86 0x12d41d880911046)) (q (w 0x1f7c32b82810b3e 0x2a4c41487af104a 0x50e29681b70286 0x3140dd80b515a1) (w 0x31846bc81690316 0x167e3e3878b0cae 0x904630818b1b41 0xa0c0a187c70b3e))) (q (q (w 0x6dc3d7878b0cae 0x2ad45fa41439526 0x335427f86d5132e 0x111c4c981b795aa) (w 0x16ba141c7b50f4e 0x3dc07c459f87ce 0x13340db40f78fca 0x13d4345814281f3)) (q (w 0x245442280f88287 0x18459940f99c22 0x16862cb8113022e 0x1684033c0671569) (w 0x50c26680f88b43 0x19ec11585da81f3 0x16862d083748287 0x15242a585290b09)))) (q (q (q (w 0x704190859b02d2 0x9240378a530bf6 0x26c407b85a680df 0x169e34587b88a97) (w 0xd1c30f88f908a5 0x29fc44645af90ae 0x98c0e545db84ea 0x36e06d81768dab)) (q (w 0x1be20bbc5cd1991 0x186c20786bd070e 0x16be04d88570b5e 0x76a37fc68b18a9) (w 0xcba0edc58b0b1a 0x1dd61b583670042 0x1f0606a80c90d4d 0x154a3f2c68b1c3d))) (q (q (w 0x16ba3fec61f0892 0x223670880f9036a 0x22324b5c0d51665 0x33542d7488d99aa) (w 0x243a2d7c0f9036a 0x14e417588b1132e 0x1e4c3f3883b0d16 0x124427f8cd501f2)) (q (w 0x265e446809109f6 0x265c4e2c907107d 0x22362668091111a 0x386a4cbc3410ab1) (w 0x294e16b8dc30d16 0x2cb22d7c4cd0b5d 0x30842d74a7f830e 0x133404d81b68b5f)))))))) (q (q (q (q (q (q (q (w 0x1f9c4d08d70836f 0x16bc0db8313062a 0x150a07cc0f9111a 0x150a0dbc3a1073a) (w 0x374c0068013063e 0x1cf452283c9002e 0x99434586ff0c1e 0x19c67843a18b66)) (q (w 0x215c65a84d701ea 0x1d44220840719fe 0x24341b4838d0642 0xd1c23a8071186a) (w 0x20943ef8635088e 0x3e441180f90f5e 0x31345be87b08b5f 0x223634484b90f4a))) (q (q (w 0x24963bb8b7b1249 0xb44492870b17f5 0x263c49249a18d12 0x18d44d086710ca2) (w 0x16bc44686890972 0xfcc3a98c24911b 0xb6430583311ba6 0x189c63d85b30d12)) (q (w 0x12e4698864f0c52 0x3862305c5af111a 0x182c25c86891922 0x2a2c14647538b5e) (w 0x31ec6988c4d0c52 0x12e430587530b66 0x2d32146c5af0d12 0x14e412a860b05ae)))) (q (q (q (w 0x1a2425c828d0f26 0x2e1c3d8428d8b5e 0x2bc46d5460b8f72 0x36dc28e852307b2) (w 0x17344de84c318be 0x1ee4346860b19f6 0x18d414685850f66 0x1f42305c5af0972)) (q (w 0x2af428e4753992e 0x33ec5c389bd0986 0x24341ec875307da 0x20ba3a9c4b9068e) (w 0xa343a987cb16d6 0x1d4e30585af0972 0x32e204ac0951205 0x148c0cd8375072e))) (q (q (w 0xf0c62f85590b1e 0x30d44868321071a 0x332458783471126 0x152a1cbc0950b9a) (w 0x3cc456811501aa 0x85c6ec454b80e2 0x141c2de83af1802 0x139c31c8dd31a86)) (q (w 0x7b21d7c4b909da 0xafc541821f01a2 0x1bc1a4874704a6 0x1f9c28e83d9121a) (w 0x54441f87931076 0x1f2c25c82ed075e 0x1d9426f854a80df 0x20fc3e583c300de))))) (q (q (q (q (w 0x1d4c1cb87e71076 0x16bc31a828d0b0a 0x1be2d7868d0c16 0xe5e2d784b9184d) (w 0x36dc3aa82df028d 0x26f4049867d0986 0x2f8456e85cd19f6 0x1d4425c87731abe)) (q (w 0x16fc04a80df025a 0x190c1cb812f0b7a 0xb5c600864f0ca2 0x16bc03784b918b2) (w 0x2d442c4093851a 0x16fc062811501d6 0x1e4c0388397025e 0xb5c60080930f66))) (q (q (w 0x1a3403785af0972 0x165c376406f8b5e 0x66c013837c8127 0x24344dc81c107c6) (w 0xd1c61a80711126 0x18646a48288812b 0x1b74172867d0c3a 0x147c0f682c10d8a)) (q (w 0x2e1c410412d81a2 0x25fa0f6c0f91052 0xb041638ce900c6 0x1f7c0da80d116ce) (w 0x1e2c529428d904a 0x29b4114828c86fb 0xdf43e3852518be 0xa3607c806f1042)))) (q (q (q (w 0x111c45382811b89 0xe5e718877686fb 0x14e42238a5313a9 0x12e4037837d072e) (w 0x26ea146c68b051a 0x2e1c3ce437d81a2 0x1f421bec37d075f 0x176c1bc44ed970e)) (q (w 0x2cdc1ab8c5901be 0x13b45918dc315be 0x1a3425c83af06fa 0x137c6d141ed83da) (w 0x3e40f6883519f6 0x2d3a0f6c28d00de 0xd3c229428d80d2 0x1044659437d81ea))) (q (q (w 0xd1c61a8d3a875f 0x3d41a789be89db 0x12e41288d30869f 0x94634485eb1b3a) (w 0x99437f8c69198d 0x141e2bc85b30d16 0x15640758197150d 0x1d841a38cb50a97)) (q (w 0x173467d8ccb0ffa 0x141e07c85071052 0xdaa0d7c79d035d 0x1b6434e83e300d2) (w 0x19f4113819d0d76 0x317c2ac86190b1e 0x17341e1834f1992 0x30d450389bd035e)))))) (q (q (q (q (q (w 0x141c12881b5068e 0x26020cec06f03da 0x1aec360869d15ce 0x1e4c0e48df4835f) (w 0x94644a8e2c83db 0x316431586511c3a 0x1a340f687cb05ae 0x208c25c879300de)) (q (w 0x1cba037c19d01f2 0x9d417680351ad6 0x1d841408c611af2 0x11d407380711212) (w 0x1ebc31a84470cae 0x67607c806f0122 0x25da0f6c2490f9d 0x3704048450784c6))) (q (q (w 0x3e43c5806f033a 0x16be048806e833b 0x20222edca7115b9 0x6742d7860b8972) (w 0x176e46f85da833b 0x1b0657389810d49 0xa0403783971b81 0x22220cec19d0b5e)) (q (w 0x32fa36ec01102ce 0x1b0436646ff834e 0x1da446f89f68ea7 0x3ac07a81af05f6) (w 0x15344c68117018e 0x24243b0827500e2 0x1e2c3ef806f00e2 0x1d4407c87af0b5e)))) (q (q (q (w 0x2420d7c0f90f5e 0x1e2c0ce806f1ae6 0x4ba07cc1af01f2 0x16bc0ce84b905ae) (w 0x4be07c868d01f2 0x2cb45f682eb0bb5 0x1a34062898d04ea 0x16bc25c812f01c2)) (q (w 0x16bc32b889101f2 0x219c11981ce81f3 0xc6449d81f9148e 0x18ca0d7c27904ee) (w 0x359c0d785450cce 0x14a42b78a49030e 0x381c09784331ada 0x3e42d7856f1ace))) (q (q (w 0x111c36e806f033a 0x1bc0ce80f90ade 0x21446cc8cfa80df 0x3e6343868b1082) (w 0x349a097c06f1c4e 0x1d5c53e873b07d6 0x1f1c3bb87a5157e 0x4be03780f9025e)) (q (w 0x1eea0cec6a30da1 0x20da0d7c06f195a 0x9de344806f0e16 0x9dc344870b0ae1) (w 0x21420d7c12f035e 0x32540378837170e 0x1bc0d7858101f2 0x32b442041af825e))))) (q (q (q (q (w 0x6be097806f035e 0x1a141d6886f0b01 0x6bc3e987cb0f4a 0x3862097c06f025e) (w 0xf641f5874d04c2 0x20ac2c184cd09fe 0x4bc11d812f00de 0x1bc701882a835f)) (q (w 0x3e40d785810c76 0x3e6097860b00de 0x2440378aab0f75 0xb7c42c412f81f2) (w 0x9865488090835f 0x8ee341823b0121 0x4bc11d868704c1 0x8ee656812f81f2))) (q (q (w 0x12e407c88090121 0xc9c467412f825e 0x21141f481da84c3 0x9de0b88bf883b7) (w 0x296a1d6c05d054d 0x11a422f443381c2 0x320c2304571882a 0xe041e8814a8b5f)) (q (w 0xb7c26186808297 0x1ed22edc2a71552 0x34f4403460b931e 0x177454246858ae2) (w 0x2b8c16587cc8da3 0x1b7425688068dbb 0x1244084845d0e1a 0x256433e82df0b5e)))) (q (q (q (w 0x16342c8858b0cbe 0x21343428cf3109a 0xb94371870e88bb 0x7840f1837109c6) (w 0x34f442641e186e6 0x205c22e8469100e 0x70e0e1830483c7 0x16342c881af0cf9)) (q (w 0x4044b0870c86e3 0xdc408482d704ea 0x26c68e81e086e3 0xdc43e680d10cfa) (w 0x205c27a858d0b22 0x130c04d41e183c6 0x42438641e183c2 0x62c47441e38202))) (q (q (w 0x1e5c52f88df1256 0x63c596437184ea 0x201a1b8c37103c6 0x3ac0f18cb1182a) (w 0x65c4f8437384ea 0x117664382a51076 0x20c402187b506e6 0x209413a858d06e2)) (q (w 0x163422e4371902e 0x13545bb880686e7 0x41c0f187671962 0x20c402187b506e6) (w 0x340a1b9c275102e 0x201c2488415066e 0x1d9c26a8b7709f6 0x223a0f1c10703c6))))))) (q (q (q (q (q (q (w 0x21341b981e3035e 0x205c412858d06e2 0x163c2c68552835f 0x41c0ee8a8683c7) (w 0x209404d84d50ece 0x7840d787cd0c16 0x235421441af902e 0xdc606c811283bb)) (q (w 0x242a1b9cc811825 0xe542d6445d899a 0x2e7c1da8e168b1f 0x116c4fa897c8b23) (w 0x158c2b282a50bba 0x29ec1678b7a8c17 0x49a342ca59141e 0x1b7609f80bb056e))) (q (q (w 0xdec1c0873d0809 0x31ca387c80d0e17 0x1440e88bf027e 0x146c0a785170e1e) (w 0x180466b470f8966 0x19b41bd8381080a 0x53c28b864f0e1e 0x360a300c4b30a36)) (q (w 0x31c067836b0686 0x34c403688030232 0x201c39f87d7080a 0x11e41c0800500de) (w 0xf64259864f06f6 0x4fc58484648e1f 0x1cfc3ff806d117e 0x180438783d90e16)))) (q (q (q (w 0x12cc28b851b029e 0x21be0698d168f9f 0x4fc63988898e82 0x53c3e786010e1e) (w 0x4fe25985170a36 0x1c3c09f88bf1111 0x146c0a787cf0c02 0x49a09fc4b30a2e)) (q (w 0x38343bf460183ea 0xb9c30383048e1f 0x2ec36e81270cea 0x4fc28b88bf18e6) (w 0x2bb2303c4b30a36 0x181c3a0881300da 0xf643278d3107fe 0x181e00284b30a2e))) (q (q (w 0x1b7663986dd0ce1 0xe0430381530809 0x12cc28d851706f6 0x146c32786dc8c0f) (w 0x312a36ec8bf0966 0x1d7439f87ff01e6 0x145c09f81530e16 0x181c36e84b30a36)) (q (w 0x45c5c1836a827f 0x1c445887ac8c0f 0x49c05d811905d6 0x1e1c336821903f2) (w 0x351236ec671056e 0x464143803f00d2 0x1b7409b870b8226 0x344338848f057e))))) (q (q (q (q (w 0x1ffc3ed87c5082e 0x310236ec4b30c9e 0x1b7403784b30c6a 0x1f0c6b4875d02a2) (w 0x193c62c86dd00de 0x81409946dd8966 0xfc034877f0516 0x87c0688c170232)) (q (w 0x1f0c33882bf1506 0x1f5c3c188070782 0x1b7445f84690236 0x4ce09f84b30c9e) (w 0x18d42108473027d 0xbb42e242058266 0x19d2239c5bb02a2 0x11ce23985c585b2))) (q (q (w 0x1b764978c070f91 0x11ce259837b08e5 0x7e42398bb919a5 0x48c259864f06f6) (w 0x23f2239c205117e 0x119c239800b0022 0x106c45f81070242 0x8161bd8381040a)) (q (w 0xbcc15482371a51 0x11ce0758c14846f 0x81423981510459 0x59c31942058266) (w 0x54c44b422d82ca 0x1c403687a50e76 0x1f3e34687770232 0x313a300c0150c01)))) (q (q (q (w 0xabc0fc48898c9e 0x259c08c42af816a 0xaba467c0d3111b 0x304233835d18a2) (w 0x222400780bb024a 0x12cc1c081510c02 0x139420d864f117e 0x16ec2e248d58d1a)) (q (w 0x119c1ae82af11fb 0x3c05d81250182 0xdec1c084051112 0xabc1ae40bb8836) (w 0xe0400781250182 0x49c15b80ac8183 0x116c66980b50182 0x2ec60f864f06f6))) (q (q (w 0x1a3445f813f0a3a 0x313a056c4e50966 0x193c05684670202 0x1394259841b117e) (w 0x9746dc40ad8d1a 0x3724154408d811a 0x234202899f10ca 0x524233805706ba)) (q (w 0xe0409182ed020e 0x22fc056841b06f6 0x1394259868d0a3a 0x1e7c1028600811b) (w 0x4fc23688bf011a 0x23646a868d09ca 0x2b63e180050f89 0x1bc0568d690eb9)))))) (q (q (q (q (q (w 0x34468b40bb800a 0x1f14091c7410183 0x193c04684b30782 0x1cfa092c1530d1a) (w 0x32b43ae412780da 0x37c43e9413f8eda 0xf0427a813f1ad2 0x544346864f0966)) (q (w 0x49405d8125000a 0x193c04684b30782 0x1c52092c1510d1a 0x19c209fc06f000a) (w 0x1e1c08c80611b96 0xf043e280d10fb6 0x1a3432784b30f5a 0x1e1c346889703c2))) (q (q (w 0x2992030c125011a 0x28b439f8def14ee 0x1e0c40688051366 0x2142102c00509ea) (w 0x28b4185874d176a 0x1e7c42080b51366 0xabe3468205195a 0xaba202c9911b15)) (q (w 0x24433882d9024a 0x1a3432784b30782 0x225c3dd42af80c2 0x225c3d546018f3e) (w 0x18045d9846f114e 0x49404682af0d1a 0x2ea092c061000a 0x14092813309ce)))) (q (q (q (w 0x23425983c100c2 0x23da030c68d0c9e 0xc241208b291a42 0x2e0440282ed057e) (w 0x24405d828b0512 0x111c140817101a2 0x1bc3d588070fae 0x49644b8a96811b)) (q (w 0x1f0c6f8806f0fa5 0x20346d7863a8267 0x200c046868d112e 0x494048813301f2) (w 0x1a3444b808d89ea 0x28fc2d98c3681f3 0x90c09642af8d1a 0x3446b48b81019a))) (q (q (w 0x202c096ca43019b 0x195c70083b1055e 0x201c3eb80f90a5a 0x4cc34688970f56) (w 0xabe048880509ea 0x16f464683b10259 0xabc5dc866d1016 0x13d40488133100a)) (q (w 0x3e429680610cae 0x225c3d588070fae 0x2d4183412d8d1a 0xabe59682d70316) (w 0x14743b683cb0809 0x214467d84c309be 0x2d43d0846f1082 0x19c433682d91c4a))))) (q (q (q (q (w 0x4b403784b91772 0x18407c82af0122 0x289c54140f98d1a 0x1d32096c68d0c56) (w 0x2d41298309176a 0x31ec2df884110a2 0x12e409686750a7a 0x1a34157809100de)) (q (w 0x202c532873e825b 0xc241208dcd04ba 0x272c26e80cc880b 0x14b432b880b1486) (w 0x1eac40288070fae 0x3361578133112e 0x101419086691635 0x2ec06882ed1126))) (q (q (w 0x1eac4028205019a 0xabc0488133025a 0x1a3444b844709ea 0x23407c86510c86) (w 0x1e7a046c68d112e 0x2ee3c1806f195a 0x12e43468a5318d9 0x54c625874c819b)) (q (w 0x1bc27a887f01e6 0x3e605d808d195a 0x3402096c8950609 0x5443ae8b23018a) (w 0x81607c80bb011a 0x13d41028c170265 0x2340a8875d01e6 0x43a046c0f90176)))) (q (q (q (w 0x1a8415040bb81a2 0xc146e6826b01f3 0xb5c346818b016a 0x22444d98b2d04ea) (w 0x33cc3db410f8cae 0x369c25c85050ffe 0x224408781251012 0x496046868d0cae)) (q (w 0x200c3e1806b1315 0x3002099c73f0f56 0x65c099899b1732 0x40447482a505b2) (w 0x9f400481250d1a 0x204c25c8b6a8267 0x4cc3e287ff0f5a 0x26cc092808d0d1a))) (q (q (w 0xbdc5b280b48267 0x28b415282a70c56 0x7b40de880b032e 0x1f0c03581711a2a) (w 0x1a3439f87ab1006 0x2a020f6c9b3024a 0x105423489fd01c6 0x1eb45b58812840b)) (q (w 0x7b425c82050f8a 0x494046868d0266 0x1e1c10287828267 0x13a442e41ed802a) (w 0x262c11081c084d7 0x4ca157c17100e2 0x4ce046812503da 0x4943e1898f0f55))))))))) (q (q (q (q (q (q (q (q (w 0x15c46798c5a880b 0x11a44fe863909d2 0x25fc3e244e7882a 0x1c4346806109ce) (w 0x1a3403084e70f5a 0x4940f68133080a 0x34544584125811a 0x225c099c2f71506)) (q (w 0x101653f87c50d1a 0x19c42df865104a1 0x7b427384051802 0x234030868d14fe) (w 0x321a128c4b9024a 0x19f42e688151a2a 0x194444a830505be 0x12e4338862b0c86))) (q (q (w 0x1e1c066881b0d1a 0x1f14099808d024a 0x4943c3868d112e 0x36ec56e40cd811a) (w 0x33416b8b371b86 0x494046868d0f0e 0xe8c1ab40cd8972 0x195c44882d714a6)) (q (w 0xe8c00b41338d1a 0x33cc15184e905ee 0x225c102827d0202 0x11a44cd813303da) (w 0x1843468251019a 0x25fa066c125011a 0x1f0c3c189b3024e 0x1edc08088e88267)))) (q (q (q (w 0x4cc0f6c275166e 0x23409280cd0ffe 0x30c173812a811b 0x9f420e81010546) (w 0x46410a815a819b 0x19d42df8d630afe 0x17427484610a22 0x34c44b8ceb0a12)) (q (w 0x15fc39a41258d1a 0x19bc0c085bf1ac6 0xbe409286290fd2 0xa8c47482a505ee) (w 0x34c44b8ceb190e 0x18434681c9019a 0xbdc4588a82824b 0x143451a86708267))) (q (q (w 0x49431586310266 0x4b2092c68d112e 0x2252096c27b0536 0x442099c305057a) (w 0x56e10a81cb00be 0x4cc05a82f9053e 0x72409488970cde 0x1a3409680eb00c2)) (q (w 0x604014821c8253 0x1444332845f0636 0x19d2014c6290a0a 0x2d414f802902b6) (w 0x4a43288895060a 0x3ac34680d3112e 0x1840e480cd0212 0xa1c39d4029824a))))) (q (q (q (q (w 0x336069811100da 0x4a667a807703a5 0x332096c327164d 0x2a0c0d082a104da) (w 0x3ac01482bf05ee 0x26cc0f6807d024a 0x234210868d112e 0x33606c89328053)) (q (w 0x22443bb81259186 0xa604686570052 0x1d02099c3cf0c25 0x1e1c06989b31a2e) (w 0xa40adc08d000a 0x57e069815e8053 0x2344a6891b0f61 0x2320e4c4910052))) (q (q (w 0x166c35441ed929a 0x354415f86750856 0x7b43d287b1064e 0x2024046868d01a6) (w 0x119a0e4c0290392 0x19c431481ed9266 0x15a40b18df884a3 0x31dc0f6429b8a52)) (q (w 0xa2c19081690076 0x21414d85851182 0x94415f82d105b2 0xfd41e483c500f6) (w 0x33ac346826b0a3a 0x43c069842100fa 0xddc04680290392 0x223203dc15b09d2)))) (q (q (q (w 0xa4069807b02a6 0xc84589407b811a 0x21633a82bf1aa2 0x94c15f86671a81) (w 0x3405a831d063e 0x16fc1c48013002e 0x233c0a980850b7a 0x34c030868d00f6)) (q (w 0x1f3c04680290392 0xa40e4810f01a6 0x37fc39d407b811a 0x43c06987ce810b) (w 0x43e04680290392 0x5ea0f6c2e30cb1 0x1be414386b3058e 0xca419186230816))) (q (q (w 0xec448e842f0852 0x43c4c68d5f0f4e 0x1840f0852d0976 0x72403d80d30922) (w 0xa604680050052 0x1865a480051919 0x13ca03dc4e91861 0x23623284630916)) (q (w 0x43e26885d30d01 0x72608481010631 0x7862d2859d19cd 0x6242a3802f039d) (w 0x28a416c82ee84a3 0x94e134868b0616 0x47e32882d1023d 0x9ae6e984b70879)))))) (q (q (q (q (q (w 0xaf60c78a4f1309 0x10a401f802111ad 0xb460898119085e 0x107413e81010185) (w 0xc6c18e845e85b3 0x1b3c38f85b086af 0xf9e1f38ab0880b 0x203a245c56d0a8d)) (q (w 0x8f466d44e79352 0x14260f381ad0e6e 0x18f2286c0b30215 0xf9427385118d22) (w 0x139e22384f508e2 0xb7c1768a8f0eb9 0x2d8c10583048a7b 0xa840d689471256))) (q (q (w 0x2a543e182750a7a 0x1a4c40789cf1016 0x111c401878302b6 0x14f62738801036a) (w 0x16c606882cb0515 0x2d4714460182e2 0x1f0c13a81b305aa 0x6d440187830c02)) (q (w 0x56c407853d100a 0x56e22384e71002 0x46407580c511e9 0x1a4c31d41b3822e) (w 0x18e60a888188a7b 0x1a9a29ec53d1001 0x202a332c37516ba 0x201429e857d170e)))) (q (q (q (w 0x56c3d584e71006 0x14f434989408a7b 0x56c3d584e71002 0x139e01788dc82b7) (w 0x14f6002806f1001 0x1e92334c9471999 0x1a863e1892f1aae 0x9de13b861f1a71)) (q (w 0x1aa60b181670ac9 0x1cd63e2806f0159 0x6ea3d0c5771851 0x1ede0b68b1d0402) (w 0x10223e7c5b317a9 0x10260b381630022 0x1dd21c7c393071d 0x138a3f4c59d0be6))) (q (q (w 0x5842a248099102 0x16cc2a4481982ce 0x227242ec16702c2 0xd2c34f48658772) (w 0x22261ae85709103 0x26fa448c4c3172d 0x225e2e68c53175e 0xb7c1768a8f0eb5)) (q (w 0x22fe008800b002a 0x26b2460c9370851 0x171c46ac16702c2 0x135448348dd8a8a) (w 0xbb447bc75b11eb 0x2c00a801116e6 0x5840f488dc9207 0x67412548dd82ce))))) (q (q (q (q (w 0x9de06c8276833b 0x217e19185a310bd 0x1e2a492c0710e21 0x24de453890313b2) (w 0x38c43d18a730f05 0x15bc4c687109283 0x31450a878f11ba 0x1e8c4638491087e)) (q (w 0x240c3c58469057e 0x4400a800b1c62 0x105411686430bd6 0x12c428d48dd9282) (w 0x1394444497789ca 0x7d432a88898702 0x8b400889030f16 0x38c44a0841511ba))) (q (q (w 0x23760b0892b114e 0x1b560b181610da9 0x223c6648227033d 0x17cc2f681bf06d2) (w 0x1bf43888d5700e2 0x168c3cb81ef0bd6 0x59c0b085490642 0x1fe409f87a30b36)) (q (w 0x4400a800b126e 0x1cb41a3889682cf 0x285432f878f02ce 0x4fc3d1864502c6) (w 0x5400589370ff2 0x237439882cb0022 0x24dc3fc813f0f46 0x59e00880150016)))) (q (q (q (w 0x8b432a84b11c09 0x2c00a8469082a 0x3ac461419f83ea 0x49439841f58226) (w 0x4400a800b11ba 0xa446e819f0f06 0x59c39389030f16 0x49600580150022)) (q (w 0xc6c0b3c10708cd 0x1e0e092831d033f 0x119c3c7c4c3120d 0x1e5e092831d0636) (w 0x227246ec4ab10bd 0x35c3524903978e 0x3ac3cb49378196 0x11024a0c071022e))) (q (q (w 0x34c38a498188d2 0x33bc4c680c51302 0xc642b787111282 0xde41c2837f063a) (w 0x8e42f34941824a 0x161a4c8c5650ac2 0xc6c1bf89911282 0x69c2f5831f024a)) (q (w 0x26862358440933f 0x26a613a89470521 0x82c32a86870609 0x2d8c31989f3051e) (w 0x1cc24d6c275128e 0x267c03889ad1316 0x65c0d681a70e22 0x1c4c16f8385063a))))))) (q (q (q (q (q (q (w 0xc6c1bf89911282 0x267e2f5831f024a 0x18de34986371539 0x18dc551896f0e29) (w 0xc741538071020e 0x267c4c882df070a 0x4941bf831f0636 0x25042c387110bd6)) (q (w 0x49418d837f1322 0x45a31bc5eb063e 0x22c40e580eb00be 0x65464782df0c6e) (w 0x79c4c889410502 0xc6c4cf85690bce 0x17ac092837f063e 0x1c444ec8d068c6f))) (q (q (w 0x1cc24b7c4470aea 0x161c16f86370dfe 0x250431b873112de 0xc6c18f85eb1322) (w 0x4941bc838506fe 0xb7c0388b788c6f 0x140c21e46ff8e22 0xc0a281c4690ae2)) (q (w 0x61c44a854918c6 0x14544c48b2f0f22 0x1c5444384c306ae 0xc6418f85eb0a06) (w 0x173416f831d0636 0x1a3438c86370e5a 0xde41c2837f0dfe 0x70c4954503824a)))) (q (q (q (w 0x70e13a86bf0542 0xb7c09286ff0a06 0x18cc32189a28a07 0xc7c56782750eb6) (w 0x33bc31b872d063a 0xe141bc837f0a06 0x41c3ad4503824a 0x130c26a84670a2b)) (q (w 0x49418e831b110e 0x1afe31b872d0b9a 0x1c5406c8d1d0a29 0x33bc26184670ae2) (w 0xc7418d86bf110e 0x4941bc838506fe 0x1cb428187310b9a 0xa438c45038c6e))) (q (q (w 0x135428a45038a06 0xde41bf850319de 0xc7418d8467070a 0x2a7c5994515824a) (w 0x1240898cd5173a 0x272c30c864b0aa6 0x119c075851505ba 0xc7418d830f0e1a)) (q (w 0x33bc31b872d0b9a 0xe141bc837f0a06 0x41c5434049824a 0x130c27982dd032e) (w 0xdfc1c285030092 0x12631b872d024a 0x117a16ec4690879 0xc7418d885b0986))))) (q (q (q (q (w 0x140e38c8049024a 0x145626a87830eb5 0xde442d84c319de 0x12438c838506fe) (w 0x6ec3884637824a 0x2cbc2a4818702d2 0x19742ae859b0bde 0xdfc18c8385063e)) (q (w 0x1c54256812506f2 0x15a40cb863708d2 0x19f462985cb0e5a 0xc7c38c86450a06) (w 0xa402481250636 0x19fc26185148377 0xde40dd8cef0092 0x6ee092838506fe))) (q (q (w 0x6ec32182750c65 0x6ee092831d063e 0x452281c2031455 0x3ac0d380d9124a) (w 0x172c39684670ad2 0x216c4478c530986 0xc6c18f80290e32 0x1cc40248125063a)) (q (w 0x33423345158376 0x6ec398831d0636 0x140c1434637824a 0x193421485d512ca) (w 0x19fc4308681117a 0x1c3406c86370986 0x43c0dd8731061e 0xdfc28a8cef116e)))) (q (q (q (w 0x124092838506f2 0x13cc08387968377 0x216c38c899b19de 0xe141bf83190986) (w 0x1240dd871506f2 0x1e0c47b4049824a 0x1c54024857119de 0xdfc18d83850376)) (q (w 0x10b2024c12506f2 0x38a0ddc327095a 0x24545a4442d8502 0xe141bc837f0092) (w 0x29d46774503824a 0x2d2400287150a06 0xe141bc837f0092 0x124463a4503824a))) (q (q (w 0x18de2e68c5e8a2b 0xc6414085151c45 0x1c640028715063a 0xdfc0248b49027e) (w 0x1fe4092838506f2 0x299c62946bf8a06 0x272c3fe8cb50ab2 0x1bfe32283470b9a)) (q (w 0x140c3fc813f0e32 0xde41bf80491692 0x22723c1c125070a 0x127416282cd10e2) (w 0x16743c8ca15095e 0x1cb46b387130aba 0x1c3432283c30f06 0x4fc38c8319061e)))))) (q (q (q (q (q (w 0xde41bf80491692 0x140c3fc8125070a 0x1afe38886bf0e62 0x231c39882bf154d) (w 0x1d4422184910a2a 0x1438a831d0632 0x1fe409f87190d7e 0xdfc0248b490a06)) (q (w 0x126092838506f2 0x15a42b081a70b0d 0x103c20f844c827f 0x1afe2728c3a8a07) (w 0x1b3c68882cd0cbd 0x1a541ff8d1e8f07 0x914645865e8f2f 0x33f43c84245859a))) (q (q (w 0x1e462ce864511f6 0x14fe61c853f0881 0x13b6034806309d9 0x37ca368c3530da1) (w 0x1a445eb47f98072 0x21862da85428ffb 0x2682438c4151341 0x23de20a8039006a)) (q (w 0x69c0fc82bb0551 0x4045a3827d132a 0x12141e68dd2924b 0xf3620a8b8f08c6) (w 0x25061e783d308c9 0x45a061c62b0185 0x262a022c063008a 0xd4c4ed496580e2)))) (q (q (q (w 0x12dc258800c92df 0x50405247f98ff2 0x12dc6c94141813e 0xd7c63586069313) (w 0x9ec657436186c2 0x249a459c1a71166 0xe34197498b81e6 0x19062bb8640933f)) (q (w 0x122a4d0c4e518e5 0x7f4145448b8a52 0x6e44d049ad83fe 0x12c4234843f1826) (w 0x133427d49b38836 0xf1c1cf8d1a9377 0x12c468d43c7890a 0xfec1fa8d1a939f))) (q (q (w 0x275611f809887f7 0x276e3ea8be71331 0x276c11d8b3d1331 0x8ee3ea8447015a) (w 0x1f524ccc1070ead 0x276e11d87c517e2 0x2a6a4fbc3fd1b9d 0x1f0c3438d7b125e)) (q (w 0x336a4edc7d513b6 0x142622d850913f2 0x1f5454d8be7125d 0x27f448287d093fb) (w 0x2c2422f49fd8946 0xfa4635841508d6 0x276c3d280710fa2 0x11ac5e0823b0f8a))))) (q (q (q (q (w 0x8ec3e289fd0f86 0xfe468d423b8faa 0x33ac05649db87e6 0x8ec3e387d50842) (w 0x27f465687c293fb 0x8ee3ea823b0f8e 0x146c29084e513b5 0x27344db87c28a37)) (q (w 0x8ec4ec87c50d26 0x26de689873a8a43 0x183437c859b0a05 0x172c2eb83d90d3e) (w 0x2e4c63f890d02e6 0x1f343df87e1186a 0x1d5a4fec7cb0a4a 0x54c0a8873b1316))) (q (q (w 0x1f2438089fc9317 0x1cd43ea87cb0f4a 0x16745c649fd888e 0x1f244fe87d1141f) (w 0x1cd43ea87cb0f4a 0x124463c49fd888e 0x252513c8fb0bea 0x1f2c3df87e10fd2)) (q (w 0x137437c86e9144e 0x127c4888cc90986 0x1f343df87d10736 0x1f543e580050c8a) (w 0x26da04ac4470e6a 0x1fa61ec83ff0fc2 0x375c29185cb18bd 0x21b24dbc6170c1a)))) (q (q (q (w 0x23ec248851d137a 0x1fa44db859b0b6a 0x262c4fe852d012a 0x1cd43ea87cb0f4a) (w 0x25629087d3088e 0x223c16f88eb0611 0x185c30a859b0b96 0x111c39a87d50c8a)) (q (w 0x25413285210fa6 0x1f846be873a90db 0x21b643683d907fe 0x111c39a888f0fa9) (w 0x14c1e5809691d7 0x137c3ab8147028a 0x225415b88870986 0xc2c183824f04c6))) (q (q (w 0x29e428e40538eee 0x25c2618886812f 0xb7c1838053057e 0x1f54436839b11d6) (w 0x14843e984470e6a 0x26f43ab4053812a 0x1f2c0298151012b 0x15640cb889680a7)) (q (w 0xe6c3e887cb0fc2 0x1a5422387350faa 0x14e29087d300a6 0x202417182e10f05) (w 0x28da0a3c64506ea 0xf4451942b7820e 0xaa411b805490db 0x52443684670c62)))))))) (q (q (q (q (q (q (w 0x1f143ab8151020e 0x130c1cd888f05be 0x1563e887cb1222 0x344444e87031411) (w 0xb8c17084db09c2 0x223c24f891100aa 0x14c3e687bf0c8a 0x1563e8839b0f96)) (q (w 0x15411bc0290fa9 0x284c4c489ce80ab 0x249a28dc4690a36 0x1f544478887027a) (w 0x54c39d87a50052 0x1a5428d81510eae 0x1a5425c8d2a8e07 0x12bc24e89fa912b))) (q (q (w 0x166c5bd865d0556 0x172c3068615048a 0x22543ea86450e06 0x26cc39d89db00d6) (w 0x1efc3bb851b02a6 0x223a381c6950f4a 0x1c5c4fd86a30602 0x187c205858f072a)) (q (w 0x197421788e1059a 0x34c25688c11392 0x225632287cd0f7e 0x225244bc34b06d1) (w 0x1c0c3e1852d0bd6 0x1f2c02987c500aa 0x2b246e686168e07 0x21dc6958d7f07e6)))) (q (q (q (w 0x17ac34a87030faa 0x1563bb852d00aa 0x183c1f981f10bd1 0xafc32f859b0c2e) (w 0x1cea0f8c7d50c8a 0x4b2381c15302be 0x172c30788958b36 0x1c0c18482df111e)) (q (w 0x319444448c18d2a 0x142e23489db0a16 0x172c32e8a01110d 0x142c30b86150b36) (w 0x23043e184690a36 0x191434a87c903e2 0x14c3e280290faa 0x7c63e587a500aa))) (q (q (w 0xbe417f827b1711 0x1b3449b89e685f3 0x6640cd816d0552 0x1ac0df81c1032e) (w 0x1efc3bb80b504f6 0xaac3e587a50f9a 0x1cec17c851b0f86 0x904134825f16f6)) (q (w 0x1f143bb869503e2 0x1ae02a87c900a6 0x1ac3e88a0f046d 0x1f2c3d280550f92) (w 0x1ae13188ee80ab 0x15142a383a509cd 0x128427c416d8312 0x30120cdc3e90476))))) (q (q (q (q (w 0x1a4432041f186b2 0x139e1f485f485ff 0x1d5c17681070b5d 0x8ea285c4c309aa) (w 0x66c3e145af934a 0x142c1f485ae8337 0x269c3e2450b8fa6 0x1f4c11d850b0b5f)) (q (w 0x142c28887d08a17 0x3fc1bf450b8fa6 0x222645a87d28c83 0x11ac3e2845d0475) (w 0x1e92460c7d30a16 0x23043e18889129a 0xe041e888e29113 0xa9c233829900ba))) (q (q (w 0x2b3417681070c62 0x66c26184d50eae 0x22243e8850b08d6 0x1f4411d85af0fa6) (w 0x221a0cdc7d31112 0x1914530450b8b96 0x66c29087c68b5f 0x4f4443419b8fa6)) (q (w 0xb9c3f5413d911e 0x9545418dcc85cf 0x9ae1358d1a8a43 0x2dc230848d0c65) (w 0x2f431940b78166 0x10fc2208489079a 0x2de2948415016e 0x13bc09080c3091d)))) (q (q (q (w 0x105421c84351ba6 0x10fc6098d74817b 0x9ac25889a10d7e 0x2da061c41512de) (w 0x257c6fd40b78012 0xcdc22080c5006a 0x1ddc05b81f10e62 0x15bc6fd41f1882a)) (q (w 0x10f406283a90a86 0x7c468d8dd31872 0x117a0f8c529082a 0x1f1c0f883530f1e) (w 0x30e3e884150186 0x1c44a283611531 0x11a43e384150f4a 0x15920f8c7d10186))) (q (q (w 0x15bc29484570346 0x9ae47a87d08347 0x9fc1c588d11a35 0x158c373893b0eea) (w 0x1a403185cb0d32 0x10843df836b0bea 0x29c3e883e90a5a 0x166c4af81830682)) (q (w 0x119c1a980bd0a86 0x9ac3ab80ff082a 0x1cc423487c70346 0x14a406181a91c0e) (w 0x2f2061c1f10ade 0x249439840bd81fe 0x15ac6a681a91c0e 0x60e3bb85290186)))))) (q (q (q (q (q (w 0x1d5c26a8bc9110d 0x1c423480bd0f8e 0x151c68d8321016e 0xe0c0c885b510ee) (w 0x17ac294852d0eee 0x1e94061856b0da2 0x22720d1c0090306 0x353c0e089b11606)) (q (w 0x1f1c3ab84d5164a 0x2dc0388469017a 0xc846e9816908f2 0x7ec2db854317aa) (w 0x1ddc3e687bf0346 0x30c2b586d10a52 0x110a05bc1830f4a 0x23ec0c88491006a))) (q (q (w 0x151c3ea859b0b6e 0x15342968cc3193e 0x2f62b585eb0a52 0x1cc41ac81b114a1) (w 0x2dc20a80bd066e 0x34d205bc0c30306 0x1c419083690682 0x60e1ea89d48187)) (q (w 0x68e03480630d3d 0xf6428041c18c0e 0x11cc3e141f18922 0x1f1c28784b908ca) (w 0x1cd41e283c703e2 0x35fc28087c684d7 0x9ae24883d904d6 0x9ac1cf84c10801)))) (q (q (q (w 0xd86083846084d7 0x1cec232806d121d 0x106c68d83fb078a 0xf1c135850f06c2) (w 0xbb40a44361873e 0xf2c39d8c4b01d6 0x144c2588d1b07f6 0x143e1839f078e)) (q (w 0x1f1a1d4c3610f8a 0xd843e283a909fa 0x1f121b0c7d10922 0x1cec0368d351212) (w 0x1d5c1e383c507ea 0xd86135850f06c2 0x143e2893318e5 0x346c25887c301a6))) (q (q (w 0xf1c135850f06c2 0xd046be426b873e 0x1f0c00287c508be 0x276c39d84b1090e) (w 0xf1c1ec850f07fe 0x7c43e3426b84d6 0x117a0f8c19b04d6 0x327a135c46b082a)) (q (w 0x173c2a943618b6e 0x13bc2788d1a873f 0x3fe07f87308753 0x59a1e3c68b0a41) (w 0x266423243cb880e 0x119a1e6c4c309aa 0x1b3214ec631053a 0xddc64443fb8baa))))) (q (q (q (w 0x10e62b586d0886b 0x45a0a1c1430cfd 0xf6c27c4457808e 0x85c043445f89a2) (w 0x14a42b781a8810f 0x1cd465d87d48353 0x35c46b842688e7 0x38c2e88422890f)) (q (w 0x14e40f3808b013e 0x13fc27d83d90922 0x22e3458007001e 0x118a244c2df10b5) (w 0x15e41d0448d86b2 0x222c3ab43a18fa2 0x1f52278c4d5091f 0x128c25487c30116))) (w 0x13c45d6873b09f6 0x22e028877704ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,2072801),(33,1026920227353051177),(34,319495),(36,80273342496881),(41,8560325201822665596980),(42,8560325201822666260532),(44,170161456337575601869779096912309474443270),(46,126457663250599),(48,981902380739707084),(50,47833319546887),(51,335877),(53,1044928033289543813),(55,139102516093015),(61,77379554463065167384281233),(62,14228553877),(63,68726255362065),(66,4564054725428507973046722634350608),(67,112162870763652),(69,596752086040972461006639603764),(70,67707815860246259181011094),(72,139103724535895),(73,1463717712080592900),(74,810734801258209332),(75,77379554490082913703403580),(77,876638),(86,117661972725812),(88,227806962269875431708943237124),(90,12819202210),(91,8523427204580276338740),(93,3556950024),(94,4888632711997064849634897444536372),(96,434193),(97,999917878962069545),(102,10134134837),(109,6778429445),(115,1026939476591943827),(116,55531042119757),(123,14647138180723542056964),(124,1153025970829410479),(127,64986404348308216452513844),(135,62128917176382),(143,9334908288042517389459),(145,117657408553013),(146,1335409),(147,116557896908809),(148,8560081976655522955398),(150,59380540940373),(151,1139536064345866327),(153,77380144848943670346965168),(154,596741507091464576815783280772),(157,53332018856013),(158,68726858965015),(159,74962256325246109626417350),(160,67405289081771194986889352),(161,13503566162689428013134),(163,170159960956082824858320945074964460486719),(165,549707946696533826645857058962),(171,1071984270167023791),(172,16712081639),(173,1121521665768611924),(174,1157522422356033698),(175,5704589329),(179,999917328870719647),(182,76171182117838041390588037),(185,55531914207237),(187,62129319927895),(188,1116980128896811128),(189,10773348923201055662084),(190,10773348927599370608644),(193,131402243891334),(200,810742502202318980),(201,1026915284316102788),(202,1026919682631049348),(205,12080578612),(206,32038674262801896899411984),(207,549710364953875309891970711684),(209,218257487446025),(212,1040457422433755271),(215,876630),(217,12148006920),(219,1044961022799651021),(220,98966181159044),(221,563012082606972948),(224,119994078919510046605328402),(225,1153025970359574690),(228,968382232652865668),(236,118209446723743),(237,16107004001),(238,414377898989232148),(239,8117526740523471757348),(240,20771479616315401206964439781539463174),(241,7181492294),(242,1806001728584532012),(246,67077792981023),(248,121510062096436),(249,6375989316),(250,1335316),(251,77380144857966263972266129),(252,102266259734690),(258,9335065929424987127954),(264,77380587552798587014054061),(269,131957302001805),(278,16778936483),(279,860289795288826018),(283,123707138736180),(285,136901278269492),(290,4612235482323690332168),(294,67627347927078),(296,70126147164344535259332741),(297,9335137957878409978001),(300,8560068465856640852101),(301,1121523315170943126),(302,102266460979345),(304,563012082607071317),(309,1121518367436087494),(313,1819486138784964626),(315,55531041890345),(321,92365487005736),(326,6778568709),(332,1121523314164293729),(333,8781690636507039613100),(334,999917328065257639),(343,55528894357545),(344,74961592143371466978656376),(347,1013431976379195551),(350,8560320691626036068485),(360,3911124121526622322708),(364,118207835963539),(366,8302025743299115630788),(371,12550717590),(375,105014904504479),(378,12819275953),(380,9445768896469802483873),(381,1040429382202810518),(383,136905372770520),(384,56631426015279),(391,80273342496835),(392,32039855016569794759639046),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(406,68726255427661),(407,11953940565911115702276),(412,125358554316997),(413,116561924366468),(414,125358017388676),(415,125358554259588),(423,60480052453383),(424,12027736550504854511622),(427,67103352950414751847989380),(429,8389402655),(430,126457663250566),(432,1085494519158833325),(440,5704687638),(441,554664543184246700757000372357),(442,15053020595190753755202),(444,923326993851793540),(446,56631157776391),(447,932334193106534532),(449,71335183677961894102401192),(450,986377388634980484),(451,67077122302031),(452,119860593524899),(455,6241755206),(459,16979877940),(461,1080990366486618164),(463,2292167330482734883046410131292204),(464,626466878851528162149753815092),(465,1153060606586691772),(468,8228216242956611608628),(470,1035941177349095574),(471,6308945939),(478,4058707082415199346758),(480,1153060609606779061),(481,7584014415),(483,1139543212245262498),(485,999917328065093715),(486,65289927250953359317524532),(495,508950742452011053),(498,1139547609956532436),(499,508967237811183693),(503,62128917282833),(504,2271892347914856037619194541916176),(509,14905478179345219928108),(513,14831853648),(514,307042076882518952194490089516),(516,127558852722851),(521,14351972260597132320786),(524,68726255394893),(527,68726725271643),(529,990910129817288852),(534,81923415244853),(536,2150158270771006118244577354039340),(537,1031441424804364421),(538,123160269267102),(540,1085494519158989007),(541,4787215711312250152694669966196900),(551,51683154124822),(554,103365905481887),(555,4764794887),(558,8389402711),(559,6510313551),(569,7896017178007578247185),(574,53332421533776),(575,68726724984891),(576,62127776063527),(579,262471096758649569837196681222),(580,12818817118),(581,1121523316177797284),(582,8523368657784918950023),(583,810740850719359006),(585,123314344747336099095494722),(591,563017031214809165),(602,9335061429123894853728),(608,138553499295951),(610,119687567288493311217205314),(612,53332421550111),(613,1008893737839919200),(615,62128917241887),(617,53331683303455),(627,62129789829217),(630,3800470679780835262473),(638,62128917282903),(641,563009333156831302),(643,855787294636105873),(644,72544109506578777078554790),(645,16040042590),(646,963857191810539654),(648,16712081624),(650,14832082997),(653,633898146196749706355379798068),(655,47831507435527),(659,213861857525859),(661,15436906723),(663,4501496501875354673202),(668,9445872508950931685538),(670,1139533859148005463),(671,8597155632980245651604),(672,125358352932996),(677,716132820804222999),(682,9187519004480455909527),(686,563017031214735452),(696,1013431976379195590),(708,123616465476733269268643844),(711,13429734148748914237484),(712,463918595811434566),(713,8855482117502895767718),(714,8389255239),(715,1842020080779714564),(716,68725315878991),(719,7584096333),(720,32039855025576994484535337),(723,1157564203730337832),(726,13429734148748914294828),(727,8389492821),(728,8389042212),(738,1153060608667254957),(739,1135039063399170220),(740,633901471333153050184327495884),(744,13221855373),(749,972895728153313390),(751,8892375605650314879142),(754,131957436235950),(755,131957436039342),(756,131407076245678),(768,68726255165481),(770,1842018981268070406),(771,999917328869752840),(772,3557105669),(773,72846340961487382308602022),(795,62129319985239),(796,132506252026015),(800,64987400486003394837790852),(804,10773348932546904498180),(809,124259512541371),(810,138555311210682),(812,67077793103919),(817,68727060865116),(818,262470492037476332790775693316),(820,815247201408401556),(834,77380144799389228018696351),(843,20771378196846996932004104412875571244),(844,1751936540138848260),(845,2751774756),(846,1769950938648330244),(847,1787965337157812228),(848,8412670159699879526452),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,127558852591779),(853,3252503),(854,25994340227052891329839108),(855,1153060607592718445),(857,3252517),(858,12147933332),(860,3350821),(862,3252519),(864,222655533957126),(865,3350823),(866,1769972931565568044),(867,1787960941393371154),(868,1783483730447679532),(869,1134998375629815838),(870,1819512527466643500),(871,1842030525603495980),(874,92919672479880),(875,14352044320389790793794),(876,14499618272979467206722),(877,14794766178158820032578),(878,8412526004923814805524),(881,3350847),(882,7382786110),(884,3252549),(885,2990405),(887,3187015),(889,3252551),(890,14942340130748496445506),(891,14647120165776485146642),(892,14610298737421724516418),(893,88255274414892394825711620),(894,1080990919531282601),(895,68727060881495),(896,463926292795170823),(897,8301845569618615631913),(898,3318111),(899,68725651497020),(901,3173137251242355179540),(902,80273342496875),(903,8194355943112834937595936186089476),(904,756685010740740136),(905,1026900988382969956),(906,954843394345042004),(908,1134987379439861884),(909,68723436593188),(912,1080944183911415920),(913,2271904730338006202848682145497134),(914,33853686508386851798302724),(915,963850593599782998),(918,1035908187637710950),(919,1008886589873487968),(920,810728206269186100),(922,1139528365549494324),(923,127006345101462),(926,9445872508950864920789),(932,9335047913926496256052),(936,1220649),(937,32038969451239472898392070),(941,711649014467035166),(948,10847144905045612494854),(952,1153024870042583200),(954,11953940565911384195142),(956,131957435777167),(957,9445872497403912011936),(958,454900949786730537),(959,2150098844208105591415719610859524),(960,72544367720448565267652758),(961,67959316887795806112162140191086559278),(962,59928753053766),(964,8560320698774942154901),(966,68726859505751),(968,563012082942648386),(970,1220745),(971,1085491220020134033),(972,2150098844208105591415721020260358),(973,801732001526374431),(976,616566985794377865346520776836),(980,1117012568181407864),(987,463926289976598566),(992,1842008535035191302),(999,1139543212379906212),(1004,1044962122311188649),(1006,65894242622850078675615876),(1008,1035926876180766772),(1010,9335137968324374446239),(1012,596756620472157318132227538985),(1014,12818817134),(1015,77380144799411771899838671),(1016,2150158270771006118243477641109550),(1018,60480052510807),(1020,8302007727800624390277),(1022,16712081637),(1028,2150173131189928875084353894891550),(1036,129757943210147),(1043,77380144848956863211241594),(1049,82470956228702),(1054,55531042127925),(1059,1783483733065318466),(1061,508967235126427693),(1063,6308732987),(1067,56631157776466),(1068,12752167062),(1069,8389378110),(1070,1139543212245418147),(1071,563012082002993229),(1072,8892375604550803497156),(1073,46733271146546),(1074,2150170653798176453410861072367660),(1075,1071984270166614182),(1076,67077793439806),(1077,1153024869572804753),(1078,15436669071),(1079,696337),(1080,1121514519011033236),(1081,4026966066),(1082,14631198875),(1083,8744567407048492089396),(1084,141303955292256),(1085,9298172415982827339806),(1086,60480052568134),(1087,1116981226327769118),(1088,14647178704324095262724),(1089,55531041751060),(1090,9335137996365948010692),(1091,8389509214),(1093,11342700679),(1094,11275468820),(1095,8389509182),(1096,972895731105652807),(1097,56630687858729),(1098,130299040931925),(1099,56629412298759),(1100,9445872508951536042172),(1101,1153060608666992819),(1102,262470492037476332793191841836),(1103,1044962122311188615),(1104,117110606307475),(1105,563000534983155732),(1106,12751913107),(1107,1753251),(1108,62127776047141),(1109,62129319952446),(1110,6107619359),(1111,1071984270166769833),(1112,104465350074518),(1113,1044962119895031944),(1114,16712081577),(1115,6510305342),(1116,77380587593335931865440464),(1117,14161330326),(1118,6308741171),(1119,105014300221527),(1121,1335446),(1122,8389402677),(1123,8389361724),(1124,8389492796),(1125,121508719468666),(1126,131957436063918),(1127,11275468885),(1128,1017933926738911410),(1129,53332153090118),(1130,127558718431395),(1131,32039670540121858879045636),(1132,2150190453584585897409895756611588),(1133,76171182117838041390874820),(1134,68727060734029),(1135,1139514621721690274),(1136,8389361723),(1138,53332018872340),(1139,623994323909329235074650570885),(1140,11946786966),(1142,12148048020),(1144,990910679573217301),(1145,463926291520200745),(1146,7584096287),(1147,1121514519010779269),(1148,10847149439983603220503),(1149,8389492828),(1150,1153060609002799277),(1151,103364830945329),(1152,53332018872373),(1153,18777495630925193877956351306271932460),(1154,7584096348),(1155,7584096350),(1156,5838725128),(1157,8389402718),(1158,5369282601),(1160,68727060881502),(1161,2150170652891555898194179481714692),(1162,7584096343),(1163,55531511914516),(1164,279807395833728110513388732462),(1165,6778749013),(1166,414377898519330836),(1167,91811972677640),(1168,7181320242),(1169,55531042029576),(1171,2751643665),(1172,117658348167263),(1173,12617949348),(1174,4698177577),(1175,1026919676791791668),(1176,8892402627796626964589),(1178,563017029805252677),(1179,1824004582758588422),(1180,8707908163813708038348),(1182,252559716803036370987714134020),(1183,7584096323),(1184,1076479072627450006),(1185,136904768676053),(1186,62128917102633),(1187,103915996954786),(1188,7674606730970861240456),(1189,696328),(1190,696361),(1191,125906699329709),(1192,563009333223923732),(1193,563009333827764284),(1194,815220258809544789),(1195,55531042111558),(1196,16912310364),(1197,1122324),(1198,382843355278901268),(1200,103366241173637),(1201,99517749108884),(1202,55528894308390),(1203,11275468809),(1204,16980582632),(1205,262470492037476332792856092678),(1206,6510329941),(1207,8523409190731657134287),(1208,5704687657),(1209,104465417109565),(1210,1044962118283829335),(1211,77379554476576516559511712),(1212,1220630),(1213,53332488658964),(1214,117661570228358),(1215,434184),(1216,8302003224201265709204),(1217,999917878962200726),(1218,8560320698775009263749),(1219,335894),(1220,77380144799408472895103136),(1221,8301845569618749849641),(1222,335892),(1223,434217),(1224,8855482117502896029894),(1225,963862685744357416),(1226,137454121820307),(1227,109408789782566),(1228,968372886065020958),(1229,1139534415213011140),(1230,563017031214342189),(1231,11953940565911451246596),(1232,1013430327178879126),(1233,549501283859177503),(1234,68725987065936),(1236,99517480583316),(1237,62129789599789),(1238,29140346839060),(1239,972895731307806868),(1240,6308716575),(1242,14831853662),(1244,3221561382),(1245,6510313559),(1246,6912925727),(1247,495452589698629654),(1248,954860989081362564),(1249,140754200305879),(1250,1080990361252012126),(1251,7583875089),(1252,68725181661204),(1253,67077793439838),(1254,140754200305877),(1256,1044962122512515238),(1257,1121523316177813670),(1259,6778691666),(1260,16711950551),(1261,8892344073304956895284),(1262,12617949317),(1263,1013428127954141332),(1264,1013430327178879174),(1265,118761685827731),(1266,1117010915222388856),(1268,15053097165180512075842),(1269,68725181653069),(1270,103915996954748),(1271,1031448570488528965),(1272,60480052568102),(1273,1026924081684324520),(1274,13356122247),(1275,77380587593332631518183569),(1276,131957435981998),(1277,33551491928950896100589612),(1279,463922444504711231),(1281,9335137996365679403184),(1282,62129320009766),(1283,16106971203),(1284,62129655570480),(1285,9445746397716005126289),(1286,67627549253702),(1288,77379554463065167451390111),(1289,77380144799408473029337248),(1290,563017031214735420),(1291,8523413666835372630078),(1292,1135024764445753439),(1293,70428452361209934345814166),(1294,32989308690452),(1295,801697365299544151),(1296,136904701681880),(1297,7583858705),(1298,62126970707985),(1300,1153024869572796561),(1302,139104395477152),(1303,127006345150639),(1304,56631157776406),(1307,1013431976379195542),(1308,1121518367436087446),(1309,103366240837765),(1310,103366240018453),(1311,9445872513900143747260),(1312,495452589295714313),(1313,1080990368634101844),(1314,9445872495206566863053),(1317,5839167519),(1318,7674732831760427630725),(1320,1085494519158849702),(1321,1139543209023971490),(1322,1153054007906025632),(1323,127005539614855),(1325,1031423832416747653),(1326,16040476847),(1327,12148138134),(1328,68727664902229),(1329,262474119626695511910847709250),(1332,11140841523),(1333,56631627399206),(1334,56631627538470),(1335,1153060608666992763),(1337,12684599381),(1338,16711950549),(1342,1153060603700699281),(1344,9335065929974743187604),(1345,139100905914530),(1347,11141374102),(1348,1130533264211607716),(1350,1135032458745126981),(1351,68725315715103),(1354,563012082606710825),(1356,62128917086216),(1357,6510256196),(1359,180229),(1360,9335169515514951745656),(1361,140754200223957),(1362,77380587534779238151790760),(1363,12617949332),(1366,68727060791341),(1367,2150175606465544500002193808932908),(1369,138553766846531),(1371,7584178224),(1372,1117009263874285661),(1373,7932901679850289528979),(1375,5838807071),(1376,8389533793),(1377,68727060865084),(1378,307042076661112988414421516332),(1379,50583642480660),(1380,633901773564598933446817456290),(1381,11946680470),(1382,14429864095),(1383,14429888671),(1385,53332421550148),(1386,794715),(1387,1085494517078237334),(1388,5704507411),(1389,16912310332),(1391,117110136447109),(1392,3221561380),(1394,6510215199),(1396,62129320009798),(1397,8187682863),(1399,55531042111529),(1401,119688268305299409180672066),(1402,2080440327),(1403,1787975785739788319),(1404,15053034108739421585474),(1405,1237033),(1406,6510256159),(1407,851249057237966949),(1408,9298185950420471021628),(1409,6308634671),(1410,1220616),(1411,563017030409003053),(1412,13355319304),(1413,108312969494662),(1414,33853833920188962826453008),(1415,548905),(1416,6510116881),(1418,11252991316006586122306),(1419,1135025313731870844),(1420,6510313503),(1423,1026907583170748508),(1424,56631426277455),(1425,16980025492),(1427,59380540940356),(1428,55528558764037),(1429,794701),(1430,16980025508),(1432,68726255476821),(1433,262470492037476332790708486148),(1434,76170185763930494244798588),(1436,633898146602645627224366383278),(1437,88255311515560969450618884),(1438,139104932995241),(1439,7382483003),(1440,2271899778577775274351287710793772),(1441,2271899778577775274351287710793789),(1442,277332120402588641210264829996),(1443,1085495069049110703),(1445,6107619398),(1446,140750106263727),(1449,307042076661112988413951754284),(1451,9445818437715709124753),(1452,999917878961684551),(1453,1135043453593067613),(1455,77380587570810235804811452),(1456,9445872508951535780027),(1460,13221019656),(1461,9445872497398072647721),(1462,14942340134597927993410),(1463,14610298741271156064322),(1464,1121517267924459668),(1465,1556643),(1466,117110136406149),(1467,68725987065941),(1469,132503634845858),(1471,138000857333908),(1474,68727060832341),(1475,62129320009815),(1477,7859209291242790887558),(1480,127005539819679),(1481,68726255534157),(1482,14646949005897947717636),(1485,12027736550504988786756),(1487,56631426162767),(1488,13355319364),(1489,10847149425138585632807),(1490,7674638256168252850309),(1491,121510263562405),(1492,14647174208971610841094),(1493,75566202636138020875944087),(1494,6510329873),(1496,62129655570529),(1499,1044961022799544429),(1500,9445872513900143747292),(1501,69521536635570077949935753),(1502,860279894314836008),(1503,16980582616),(1504,139104932995288),(1505,508966138030718993),(1506,69521204589670402033369222),(1509,8412530547011919970436),(1510,9335178527112722612397),(1511,6912958551),(1512,8892375604550803300525),(1513,9187550532977523703905),(1514,1085497268072390820),(1516,1121526065091354820),(1517,756692158707171368),(1518,972895731307823254),(1519,105011749773343),(1520,7859128219301800099880),(1521,1121523316177813639),(1522,12752167047),(1523,139104932995301),(1524,1035932380047982760),(1525,855766395324235784),(1526,7010564481112278597672),(1527,140754200355045),(1528,139104932782293),(1529,62128715882575),(1530,262471701406067351385574752260),(1531,10810269458237556883522),(1534,7010609527005029589137),(1535,815243898041131048),(1537,8389435477),(1538,972895731307823239),(1540,52232909922324),(1541,5839044627),(1542,696387),(1543,1126026915805282482),(1544,8389156914),(1545,990910679573217413),(1546,696342),(1547,434198),(1548,5839020053),(1549,9335183037310225391812),(1550,7248584771),(1553,5839020054),(1557,8892344075504718577824),(1558,5704802357),(1559,77380587593326032837787810),(1561,972895731106570390),(1562,6912925715),(1564,972894631594926228),(1566,1121518367436087431),(1567,72846340682231216505757705),(1569,9335137996365948010660),(1570,70126147164364328817426564),(1571,972895731106242695),(1572,12080816263),(1573,180241),(1577,68727060881470),(1579,1008905279020638229),(1582,139103723774005),(1583,60480052543575),(1585,1135039063399170237),(1587,8389304373),(1591,53332488675359),(1592,9187514498681872752846),(1593,999919528296767638),(1594,8389361717),(1597,9335137994716412084412),(1598,1040422779696635926),(1600,1008928926910234782),(1603,127005539770518),(1607,131957436039345),(1609,54432000286740),(1612,76473450461726243993059496),(1613,10847149439983603220486),(1614,127008962560169),(1615,1085497268072390852),(1616,136904567357609),(1617,792726454291046533),(1618,563017029805056045),(1619,5839142943),(1620,11732521078685365026839),(1621,53332153114646),(1622,139104932864213),(1623,127006345150633),(1627,563017029335531597),(1629,8389402641),(1630,131951059804241),(1632,55531914371117),(1633,76471790025011701868167220),(1634,2515298598550835422096582739853378),(1636,7382720599),(1637,7382687775),(1638,846776247426293908),(1639,262472003526792244406432153644),(1640,46733271195701),(1642,6510329933),(1644,17946728128607861300258957993254961196),(1645,1071984270166507670),(1646,130857387729065),(1647,8412679160296561352741),(1648,72240992499850645983035528),(1649,53332488593477),(1650,1319590975911280644),(1651,2028404386586195586886435954900998),(1652,32038674249289998237229062),(1654,62129789739056),(1656,262470492037476332790507159556),(1658,1044931881915957381),(1659,1153060608667254963),(1660,549710667369995814319500083332),(1661,62129319952471),(1662,67077793480783),(1664,5838725140),(1666,1085491217402445984),(1668,6778789973),(1669,55528894365737),(1670,6376087637),(1671,56631157776446),(1672,309519165997544756919495245870),(1674,1237045),(1675,163857),(1676,77380144848943670346776751),(1677,981897982156111924),(1678,52231030431764),(1681,4026966052),(1683,6510272592),(1685,77380587593332633129156776),(1686,104464746012807),(1687,8388993063),(1688,9335178533710396661980),(1689,68726725238869),(1691,307046308233595102631970586668),(1692,55531042127892),(1695,98410317651988),(1699,8389402704),(1701,9335137994716478775460),(1703,6510190600),(1705,1085493419445690537),(1706,43985162919943),(1707,5369266217),(1708,1153045212417196191),(1709,2535563670948496279326199803920428),(1710,4612109407376003186714),(1711,981897982156013608),(1712,1765445692438200350),(1714,563012082606833700),(1716,5838905375),(1717,127006345150599),(1718,125906699329705),(1719,8560320698774942154884),(1723,623994323909329235074583462020),(1724,1008905832266432608),(1725,140754200338601),(1729,17614319690375608294463698737041571844),(1730,14647268793909097332742),(1731,896314193254432900),(1732,1134994527406293116),(1734,2535563671855448907461402672087084),(1735,277331515939669825596911108140),(1736,72544072604061986840633494),(1738,127555161366691),(1739,9150666052578913362087),(1741,9150661540731674001528),(1743,596757225156261413453569450134),(1744,1153024870512427170),(1746,53331011706888),(1752,138001461330070),(1753,97867676164243),(1754,2751643668),(1755,1013402285939949598),(1758,238718270792957957),(1759,97868078956706),(1763,1139536062601142440),(1768,75566055071195379099197599),(1769,1031444175731146949),(1770,5192893616968946859784893688610984),(1773,5838807047),(1774,5132024103121443089840328007811204),(1775,12818694238),(1776,8560329705974331154569),(1778,1080990919531421865),(1779,1010193228270035550899649757250),(1780,29139474219027),(1781,77380587588826833874542796),(1782,9335047913926496157736),(1790,88859811116179601865359365),(1791,68009715161141307633746065),(1793,1117024657037074519),(1796,70126220694607953212260484),(1797,8560081976655523119124),(1798,1819512527668027438),(1800,6308945987),(1801,109414159007879),(1802,77380144848951916751347888),(1805,1153054008510218409),(1806,846776247694762153),(1816,16980025507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696131 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f441f48ae5091d 0x1a7c423408b8116 0x9405484d5091f 0x5344c689870eae) (w 0x1f4439d82690146 0x25141b483d907d6 0x22c3d2807106d6 0xd0401e87cd0f7e)) (q (w 0x462028c05100ae 0x14d419583651666 0x1a2c309859b10ee 0x1a043ea86190b96) (w 0x1f343df885b0cfe 0x1a9a02bc7d107b2 0x46408b80a9019e 0x69409a408b86ea))) (q (q (w 0x22c02f80710f4a 0x15c171889d03f6 0x1c3e887cd0f7e 0x135424b89b1007a) (w 0xfa43e883db04d2 0x2eb439d8cd509f6 0xa9202bcae509aa 0x1f0a09ac27d0202)) (q (w 0x72c58584a30846 0x4d439880751946 0x1a2c29c41fb8922 0x1ddc25487d509e3) (w 0x1a540fb450f8922 0x18d40cd41f784d2 0x144e2608c708337 0x30f451c80b30635)))) (q (q (q (w 0x130c4da426b84d6 0x16de25b8d1a8a43 0x121429087c709d2 0x3fe08280fe890b) (w 0x121620a8485087d 0x1f5428083e90741 0x1441ae43a18922 0x1d5c07f894108ca)) (q (w 0x18442e5888709aa 0x1463e382670af2 0x168c26382230861 0xe6c4888ced18a6) (w 0x166c10480510fa2 0x1cec1d088c711f6 0x30c588845f0f4a 0x1efc05b83370f96))) (q (q (w 0x7c424883210f9a 0x5343ab40518f8e 0x29205bc4fb09aa 0xbc01980b704d2) (w 0xc84588833d0e76 0x1f24322855d0fa2 0x23c0a68a4c816f 0x1d2427d84d50eae)) (q (w 0xcf439d80b70faa 0x12440f880511622 0x10fc19084850f8e 0x14620a8441082a) (w 0xcdc51180ff0109 0x1f2416f89810642 0x1a543e8855d18a6 0x1f2c32281511422))))) (q (q (q (q (w 0x105454087d512de 0xcdc0e48a36810b 0x105424287771302 0x2274180867c816f) (w 0x1f2429285a913f6 0x19143e687bf016e 0x2de20a8a810faa 0x184c13282f916f5)) (q (w 0x172c1cd86950a36 0x1d5c05b84db110e 0xb3447d859b010a 0x1f543bb88c7058a) (w 0x25bc3e583b11502 0x7c42588d1b082a 0x105421f80510922 0x2662028c4151872))) (q (q (w 0x13ec26184611632 0x105424884b70f8e 0x8ac42782e4810b 0x1b84322867f110e) (w 0x256c0a040b78dea 0x10d448387d104ce 0x263467c87a50986 0x2c4439d80e3001e)) (q (w 0x304c190839d074e 0x10543bb87c7087a 0x2141bb8051018a 0x1cec0a989488187) (w 0x17c03887a500da 0x3141ce83a70232 0x30c0428051087a 0x3ac4bc4085882a)))) (q (q (q (w 0x260a042c051010a 0x144062811301d6 0x3b4034848e8187 0x130c1d487570283) (w 0x44c08c803f0186 0x14406287cd0f7e 0x13a468d40c3810a 0x3ac51b42f989ca)) (q (w 0x144062839d8226 0x21406187c705f2 0xd9c1a0816680a3 0x1f1c5728757082a) (w 0x365a042c05108d2 0x534543806b04a6 0x15cc0d381ce80d7 0x38c01a806a8187))) (q (q (w 0xcbc053852d0846 0x1ba434f873b0faa 0x1b403484910952 0x1e94075803f16de) (w 0x2cac08c850109fe 0x1f343df898d0226 0x2b943ab84210eee 0x14423487c708d6)) (q (w 0x30a035c0850642 0x23c398835d0062 0x99c05280a30112 0x15cc12c8d9e8063) (w 0x5340184085834e 0x1a434f80a702ce 0x1be43d2803f00be 0x2b544c681130232)))))) (q (q (q (q (q (w 0xf6420a87cd0f7e 0xfa43e883db07c2 0x1f1c03583eb0e76 0x502018c05108d2) (w 0x13540898119007e 0x1f343df80310eae 0xc602884690f8e 0x9ec13e814b06b9)) (q (w 0xbb44458acb034e 0x684287406b950e 0x1cec3d2826703f6 0x241c5d689870fa2) (w 0x3ac26a80571632 0x31c56a866480af 0x1f343df83e107b6 0x7045b740c38036))) (q (q (w 0x30c0638b2b09fe 0x3ac20a87cd0f7e 0xc402b875701fe 0x15e02884690f8e) (w 0x1a7c061cb6f108d 0x45c03180c71656 0xc43e687bf153e 0x38e02884690f8e)) (q (w 0x3fe13e81211575 0x23ec3ea87490845 0x2143d281bd0a66 0xd4c68d80ff0e62) (w 0x267c3e88a6b0f96 0x59c1f484f70642 0x114023836b06d2 0x1d5c374869f007a)))) (q (q (q (w 0x1f343df84d516de 0x31420a84210eee 0x4346a780a900ae 0x11a43e3803101c6) (w 0x2da4211404580a2 0x211c248869f008e 0x1f1c3e687bf09f6 0x369202bc05108d2)) (q (w 0x11434f873b008e 0x1efc067805716de 0x353c05480c50f9a 0x1f1c01880e3021a) (w 0x14ba022c05108d2 0x191447088fb04e6 0x1f5425e8422810b 0x13dc190832f010a))) (q (q (w 0x11c5b6836b06d2 0x1a7c031811700ae 0x2b5406186e90dee 0x1efc06280c7019e) (w 0x1f1c21084470f9a 0x1141c5805108d2 0xbac28740318062 0x3c456a808a808b)) (q (w 0x22c43d28071130e 0x12443bb868b0a72 0x1f443df87cd008a 0x2c6466a83db120e) (w 0x242c3ea405795ca 0x130c22c8057010b 0x14423487c70062 0x19b411c8db080af))))) (q (q (q (q (w 0x1a2c2dc85390c26 0x12441348045010a 0x11645d6873b0eee 0x15c3ab83a90986) (w 0xfa43e883d90062 0x13ec02884690f8e 0x130c02884690f8e 0xc426184ff0062)) (q (w 0xc602884690f8e 0x11ac609826b16e1 0xf6c2694045882a 0x3c434f86f900a3) (w 0x68c37c405781da 0x22e25885b6810b 0xcea054c23d0bcd 0x1642019c033074e))) (q (q (w 0x83411740c38766 0x56c3ff40cf856a 0x15a4294858681c7 0xd040df81970ace) (w 0x6d46ab83690be2 0x34dc33d40ff80e2 0x259c08a4121910e 0x23242818d5a8283)) (q (w 0x163c375899e8297 0x70601382070a66 0x114c226861f11f1 0x3b4078869e839f) (w 0x1fec03787d683f7 0x14a40c58d6e841b 0x55c11e82a8845f 0xad41484239835a)))) (q (q (q (w 0x2fc42c425384ea 0x25f205cc0b904a6 0x2cc42c40bf8202 0x18cc15c82bb154e) (w 0x2e613a85290172 0x86414a80df045d 0x6b40fc818b0a8a 0x5400482750a52)) (q (w 0x9d46d9422f8172 0x86414a4253845e 0x8e212cc18b0a8a 0x94c12c81f9017e) (w 0x8bc2b28563079e 0x14a400780150172 0x1e2452d400f84ea 0x1f3c3ce40b9831e))) (q (q (w 0x200205fc161024a 0x2fc3d1422f800a 0x62c3c48258817f 0x1592129c2750a52) (w 0x9d429481b113ea 0x1c54002872684b3 0x14a405c800f04b2 0x218400940b984ea)) (q (w 0xaec31984171ba6 0x157c4be805b0552 0x2d1c5e881f904ea 0x177405c84090a52) (w 0x63c34d871084b3 0x6c40cb826b82d2 0x151c4c2831884e7 0xae464e82728573))))))) (q (q (q (q (q (q (w 0x3c12c85650362 0x96605c84090a52 0x6c418d818f0571 0x3c29485630ac2) (w 0x1c82139c0b90812 0xae40c782bb8092 0x16c11c89f885f3 0x14a417c81b10aca)) (q (w 0x2e4204800f04ea 0x2e6139825904e6 0xc6c52881970d35 0x5a40c3818f0e22) (w 0x14a400782b905f2 0x24b40e687108473 0x158c2fe83410642 0x1e7440c86a90a8e))) (q (q (w 0x2c0b08163024a 0x8e6294800f0472 0x171a12cc359113d 0x151400682d30bba) (w 0xdc5858335052a 0x151a139c5290632 0x7e4468827304d6 0x1aa40cb81ad04a6)) (q (w 0x9d42b28c9d0ac2 0x2e412c8239001e 0x199c2e3426b8a52 0x7e431981ad0bbe) (w 0xa5400688d10836 0x151c2a28789066a 0x9d4129831b031e 0x14a412c8239001e)))) (q (q (q (w 0x3e05c826b06a6 0x2c0b088d51889 0x2e412c8239001e 0x4943ce400f8a52) (w 0x1704041821c8173 0x4d46c389470316 0x9d417580b505ea 0xdc63185488107)) (q (w 0x361c0c78a5b12c2 0x2e413a8529026a 0x20c007855b0ad6 0xc6c0c78b2d0542) (w 0x2e413a8359026a 0xde007855b0ad6 0x27d415282ed0215 0x258a041c2750542))) (q (q (w 0xa8415280b50166 0x15ac05c82750106 0xde01b800f0ab6 0xcbc00080270ed1) (w 0x1b6436b86bb0dce 0x49652e829a8107 0x2a9c4b182cf128e 0x3c2b580b904ea)) (q (w 0xe042f34161806e 0x251c4a7421d8caa 0x2e411e8239816a 0x14a40d885690ad6) (w 0x9d4150800f006e 0x297c11c42538362 0x3c2b580b910b2 0x251c16a812484d7))))) (q (q (q (q (w 0x2cc15d8961059e 0x9d40b0825304d6 0xdc007856b0172 0xde0848a56801f) (w 0x1eb2092c1070ea9 0x94e3d58161800a 0x9ae20584991ab9 0x9ce25884b71abd)) (q (w 0x171203dc15300f5 0x376c34f429b8b86 0x2e9c3e742b980ce 0x34e2167c5b3193e) (w 0x1adc34c8937081a 0xb4e03180690d62 0x54c3e48aff0605 0x1e9439d8cdd04c6))) (q (q (w 0x2bca17ac07100da 0xc4432e83691752 0x3c409c826b1a22 0xb7c17a811701da) (w 0x172c2e985d50736 0x1914443885b1222 0x142f587bf0f9a 0x2dc32f41399362)) (q (w 0xda41b583230bda 0x32dc36c42f58ba6 0x119c1a884070de2 0x9ac17a8341008e) (w 0x54427581450236 0xa43ea81390eae 0x1f3416f86790cee 0x108405680050f7e)))) (q (q (q (w 0x46e2e9854d01d6 0x1e9469985ef1371 0x15a437e8809032e 0x18b417d8cb7027e) (w 0x41c0b38631080e 0x17ac3df87cd0eae 0x4e626185cb09ea 0x1bcc36c8af310bd)) (q (w 0x136c57a83510de2 0x1efc3e683410272 0x18d421080ad000a 0x17ac1cd85cd0ba6) (w 0x2632056c85b0c8a 0x337432e87a5084a 0xda41b587c90bda 0x172c32280ad1246))) (q (q (w 0x2b611b85eb0736 0xe6c056811b022d 0xe3c1ba40ad8bd6 0x7cc23d86050682) (w 0x19ec213842b027e 0x2cec30c861f0a46 0x337449787c905a6 0x1c403480630f4a)) (q (w 0x10ba08dc7bf0f9a 0xd8c08c4139890e 0x32c06b869e827f 0xd7c09c813f15e6) (w 0xd2c3df87cd07c6 0xcac1b3413f868a 0x1bd41e183b70b5a 0xe443c2426b8b1a)))))) (q (q (q (q (q (w 0x1a7a169c38f11f6 0x227413583b71aaa 0x114c226840f0822 0x1b24667871f110e) (w 0x221a135c6cd0d9e 0xbe642d82f58456 0x12d217dc85d0171 0x13ac15b43358972)) (q (w 0xe3e17588b0856f 0x37fa1d0c2d51c39 0x38c452943a7829e 0xaf607082bc8753) (w 0x8e208fc2e9023d 0xa443d423985d6 0x10162c5840485d3 0x2b22212c58d1689))) (q (q (w 0x1a2c69544318d16 0x113634a86848883 0x13b207bce1101ed 0x26c05b445980e2) (w 0x2741188098816f 0x2d46574099814a 0x8c613281cc813b 0x1892242c00d0575)) (q (w 0x16b2243c92114c6 0x50a247c8fb194a 0x27a4395837509ae 0xdd432287828963) (w 0x12e62508660896b 0x12f6323847b0cc1 0x21ca09dc3e10275 0x1bc40244d38596)))) (q (q (q (w 0x8f42f244ed800a 0x4141aa814907ae 0xedc1da8886820b 0x9ec6a981f8876f) (w 0x1bc3d543d78c5e 0x8ac2ac45038f7a 0x267c1b4450f844e 0x14407451b86d6)) (q (w 0x21e431e4521903e 0x11be27a852108de 0x11bc27a88791385 0x14be4be899088df) (w 0x22ca29cc1a70c15 0x13bc0b345599bca 0x27b4495455d8836 0x13344ff8d0e8acf))) (q (q (w 0x1034188458f868e 0x10a621784290816 0x203a2c8c2750549 0x330446445b78946) (w 0x133417c45b98b56 0x170e25487d48b83 0x23241f882451681 0x2dc0e7836b051a)) (q (w 0x3d435e81a30d3e 0x175c51886f901e6 0x1f543df87cd05a6 0x103c30d84470e6a) (w 0x187c1a385530822 0xc457787c2816f 0x1cd401487c707d2 0x73e3ea823b0fa6))))) (q (q (q (q (w 0x8ee3ea80310e69 0x1e422e2c0d30db9 0x73e0e787bf0f9a 0x50c4fd85510f6d) (w 0x1c2457b84e3110e 0x1b6c37c86450e52 0x2cc457783b30dea 0x1f340028923065a)) (q (w 0x13d403881cf0f7e 0xa342dc88d88aa3 0x1f842928c3514da 0x173e3df87cd0f96) (w 0x12c42efc597022d 0x17963df87cd05a6 0x12c41b784191b05 0x10641b6436f8d4e))) (q (q (w 0x31c08a4419864a 0xcac1b7c36f0b2e 0x12c44868d570692 0x17922f7c0710832) (w 0x12c2195c35f0656 0x1efc3e6841906de 0x2bac58386ce86bf 0xcac032835f1652)) (q (w 0x173c2a684b10bde 0x10643df87cd0c8a 0x15443e180310f8a 0xdaa032c071039e) (w 0x1f140328343076e 0x1c42a887c30062 0xcae199844480cb 0x1c7c1ba85ad1a65)))) (q (q (q (w 0x5b60b687308667 0x133427d80910b85 0xdbe48687a486bf 0x15cc0d388670551) (w 0x172c22980eb06de 0x221c2ca83b705be 0x137404887d510b6 0x332c31c87568553)) (q (w 0x69c2b988670b96 0x18e43cd875686df 0x2443ea81a706de 0x11e44ed436f8fa2) (w 0x166c1cc86130e46 0xab423f8b7b118e 0x172c37182e50556 0x50c17c88870e56))) (q (q (w 0x19143df87cd0eee 0x2f20a1c7d10d2a 0x355c20b87c90642 0x1f341ec89db0bde) (w 0x143e1854d0f7e 0x2443ea87c70fa2 0x50c42d40bd8f4a 0x242405e851d0986)) (q (w 0x153434a898b00e2 0x1f543e387a50fa2 0x1f44154836f0122 0x15ac6ea40bd8f8e) (w 0x23ec3e4859b0a52 0x198416280650d2a 0x2443ea86450f4a 0x337434a85c880cb)))))))) (q (q (q (q (q (q (q (w 0x22c2ee80650ae6 0x2f424881f1096e 0x143e180910fa2 0x37842ac40658f8e) (w 0x1f22045c5290ade 0x1efc3e6808b0f22 0x2443ea85eb088e 0x1b1a045c35f00ca)) (q (w 0x121c08a82b30156 0x127c224844b0df2 0x172c4438cc90cfa 0x1efc3e683410ad2) (w 0x2443ea86450a9a 0x20a055c7c90a52 0x1c449682d31696 0x9c67286fa8107))) (q (q (w 0xebc44385cb01fe 0x6f40e785eb0f7e 0x66c04887d500e2 0x2f42258116817b) (w 0x20c1a480ab032e 0x22c3d28071039e 0x15343df87cd0786 0x19400280910faa)) (q (w 0x80c5ca406586be 0x359406b8cfd15e6 0x6ec2ce8663142a 0xc9c3df87cd0c8a) (w 0x20e47a87c7046e 0x6a4014813502d9 0x20c3e485290ade 0x69c0da88f50f8e)))) (q (q (q (w 0x1f1401887c30fa2 0x944398408380ca 0x6a46c8823304fa 0x14a466e86fd0ade) (w 0x28a045c107034e 0xfa402f87c7029e 0x248c647823f07b2 0xd041a989f912ae)) (q (w 0x2ae3e880310f86 0x1f1c23b83cd120d 0x275a05ec19b0062 0x2ac05e84eb0796) (w 0xc43e18a230e76 0x2ae3e880650f8a 0x3fe2b4862d02cd 0x248c08d85ed0b89))) (q (q (w 0x13ac07f834112ae 0xc43e187c9034e 0x2e8207fc19b0fa2 0x3fc3e380bd07d2) (w 0x22c3e4892f0156 0x1f0c3e880830eae 0x20e03287c50062 0x1cc4084835915ad)) (q (w 0x69c132813519ea 0x1943e280830ae6 0x22e09e81168107 0x1d5c08383611b3d) (w 0xc8466187d50116 0x27441a0807106d2 0x17ac3d2854d0eee 0x2f52055c7c90ad6))))) (q (q (q (q (w 0x16d43988383031a 0x15740b38d1b083a 0x14a42b582590872 0x1d5c0698d1c817b) (w 0x1f0c44384c3017a 0x11dc4f140bd8062 0x32641678b0b18f6 0x15340cd8cc30f9e)) (q (w 0x14a42b582590bd6 0x2f444740ff8f92 0x2ac2af80ff0faa 0x2ae2e587c90062) (w 0x48205ecaf70df1 0xc8c1218247079a 0x2a6467685f50682 0x1f1c23b83e9128a))) (q (q (w 0x66c01887c30f9a 0x41c3c040ff80e2 0x22c16f84c30eae 0x1c0c3ea888f110e) (w 0x1f4403880ff0052 0xc43e185cb0156 0x20c3d280650f8a 0x202423c88748157)) (q (w 0x7641a0890d07ba 0x14a43df87cd0ad2 0x1d5c27a87c50f4a 0x17cc69988088237) (w 0x27bc2fa412187ba 0x6f40b481211aae 0x51408d81971372 0xb7c2618757020e)))) (q (q (q (w 0x221c04584f50e06 0x1efc3e680ff111e 0x23743d280710a52 0x1f1401887c30f92) (w 0x22c03880ac8117 0x1f0c05587d10f4a 0x1f4c03287c50062 0xf32045c19b0106)) (q (w 0x12844a284fb0682 0x1e9404587c708ee 0x1943e280310f86 0x22e3e8819b0106) (w 0x13e437d86b90925 0xca42b483cd032e 0x251454c85d30682 0x1f1c23b80ff07d2))) (q (q (w 0x1f4404587d50052 0x1c429487bf0f9a 0x1f0c3e480ab0f4a 0x20c03287c50062) (w 0xedc199408b8336 0x1f3c0be87d50d72 0x5a40fe83230652 0x6f40df890d06d2)) (q (w 0x158c2b081970682 0x1c404585eb0ad6 0x1f343e485290156 0x1f1401887c30f7e) (w 0x22e04187a500ca 0x1be4379845706a1 0x2cc449683b30157 0xcb4193807115de)))))) (q (q (q (q (q (w 0x1f0c2a687bf0f9a 0x2aa056c7c50062 0x2ae07483b315a6 0x24b405580290f8d) (w 0x1f5449786a100e2 0x1e94045852d015a 0x1f1401887c30106 0x15343df87cd00ca)) (q (w 0x45c078860480cb 0xdd437c81a30232 0x4ec028808395b2 0x2dc42b408b8992) (w 0x13e41c8865c8157 0x12a463740ad894a 0x1f4c22387350faa 0x1f3404540b78336))) (q (q (w 0x1f1401887c30f7e 0x128c3e140b7816e 0xfac23985010062 0x66c3e9814d0e76) (w 0x1f0a07fc0b70eae 0x1f4c25184a90476 0x11dc232411b8336 0x23c044835d0243)) (q (w 0x1f1401881070292 0x130c1f5873b099a 0x19408d84fb0a02 0x1d5c176819b09ea) (w 0x52a044c0ff016e 0x16e42eb82e104d6 0x317c1148b93151e 0x1f843e48a6d0a4a)))) (q (q (q (w 0x1f2c3df87cd0af2 0x1d5c01487d500ca 0x14c04487c70c72 0x14e04487c700ca) (w 0xc240e0824115c1 0x25c24882bf0cba 0x2aa05bc6450a3a 0x224c48680b70986)) (q (w 0x1fa400285eb068e 0x1f543e5898b05da 0x1a5402987a50052 0x1f4c03280890f8e) (w 0x1943e580950336 0x12ac24c808280a7 0x223204ac7bf0f9a 0x166c069877103ee))) (q (q (w 0x254330865d057e 0x1ddc44385cb0bae 0x1943e586450d2a 0x1f0c3e380290faa) (w 0x22402987c50062 0x27ac1918d568157 0x1e942c1852d1682 0x197415f82090ee2)) (q (w 0x138426d80950cc2 0x1efc3e687770156 0x19432286950bd6 0x66c3e380290faa) (w 0x14c3e280310f86 0x65c17340958112 0x2ae1208b7b037e 0x1c40558a730611))))) (q (q (q (q (w 0xbb431c81070f4a 0x1a543bb80950eae 0x1f0c3e380290faa 0x22402987c50062) (w 0x34c68b873a812b 0x1f1c04a80ab82a6 0x1f1401887c30112 0x166c413409580a6)) (q (w 0x12b4330865d057e 0x1a54032805504ca 0x1f1c01487d50c8a 0x1f1401887c30112) (w 0x1d5a029c09500a6 0x332c3f089bf0a96 0x14c018839b0f8a 0x114a018c0650f96))) (q (q (w 0x2ac3e3405581e6 0x25601887c30112 0x2ab4470840b073d 0x34c25689c91926) (w 0xe6a055c8dd0f7e 0x1f5205bc06500a6 0x2243e380290156 0xc43e180530fa2)) (q (w 0x2022055c0650f96 0x231c48884990106 0x1efc3e68303057e 0xd1404a88dd000a) (w 0x2ac09f85f90482 0x2243e380290faa 0x2dc3e580310f86 0x1fb403280530fa2)))) (q (q (q (w 0x2243e380290faa 0x138405e4031816e 0x326444c405389b6 0x17e4100819c80cb) (w 0x235c21540838bea 0x2564b688108113 0x22e2055c8991549 0x251c01840b78d12)) (q (w 0x3fe16b8030817b 0x2cd208dc3931269 0x1e8c4a386691142 0x362450c8a30827f) (w 0xe8405a82a701d6 0x1e8c223827515be 0x2720a1c06f1086 0x1bc3d182750742))) (q (q (w 0x6840d2813e828b 0x4fe03781450286 0x159c0b4869b0f79 0x36243654143832e) (w 0x3140a18d010ede 0x1e8c4a38aa712c2 0x2bec153414384ea 0x247c03887bc828b)) (q (w 0x2cd20a4c7bd02d2 0x524149414b81be 0x51413a81ab0296 0x50e3de814305d6) (w 0x1ff40a2c91510a5 0xe44ef882c8293 0x52c21982930086 0x207c13a8109162e))))))) (q (q (q (q (q (q (w 0x311c234882c82db 0x1ad411c814b0086 0x10540b68859054a 0x1e8c13a8143103e) (w 0x11a44bb41438f7a 0x5b625485b68297 0xefc44e86591681 0x134a0bec85b0cfa)) (q (w 0x123415d418d84da 0x67650689ca8337 0x13ea0d4c4b70655 0x12a408481031252) (w 0x202a081c0e10576 0x6ae414881b1956 0x3ac0798acb0ed5 0x73e002880a837b))) (q (q (w 0x319c40541f180de 0x8de0f8885283fb 0xaea11dc62309a5 0x232211fc1090202) (w 0x34401842438596 0x94652a8030848f 0x13e027804d054d 0x2054154c0051009)) (q (w 0xb9e2cd88c88557 0x185430985b50b05 0x16cc1e386168657 0x1aa196c68b0ad6) (w 0xb5c055406b820e 0xa2a055c68b0752 0xb5e16488c9040e 0x207c290813f0285)))) (q (q (q (w 0x184c2e5867c827f 0xd4627688148667 0x35821afc53d1021 0x1a442f343618d8a) (w 0x151419885c686df 0x6442b685290916 0x36541eb85388737 0x15b45a38d7b0bfe)) (q (w 0x384c5f1439f8a52 0x32467343a98362 0x155412d43af850e 0x14a410e899484b7) (w 0x3c1cd81eb03ce 0xe0e2e383828737 0x15b4294877917a5 0xf261e484008797))) (q (q (w 0x2f4c1e483cb013d 0x27e27a856d0a52 0x328464e850904b5 0xf262b68529034e) (w 0x2c2c13e841d181d 0xf2e2b6852904b2 0xdfa1cfc39f1941 0xddc5f188e70736)) (q (w 0x15b4294836f13f2 0xe6e5f786870172 0x8f44e983a912f9 0x11ac1cd81ad0bc6) (w 0x14244be439b9442 0x178c11e89d30752 0x14a45e98a21035a 0x13d423841ad8ada))))) (q (q (q (q (w 0x289439f43a99442 0x91c21587ab1016 0xbc203820f013e 0x35dc01986330a8a) (w 0x8741d4829d0796 0xe0c46d81eb0642 0x27e41bb83d30aca 0x3c1cd81ad06de)) (q (w 0x1ff42b6852917a6 0x14ba019cbef0d0e 0x8540c88377000e 0x14a45ec848b11b6) (w 0xf24019409f8ada 0x319c40040338ffa 0x3c0188879035b 0x265210ecbef0d26))) (q (q (w 0xaec1c081eb0caa 0xcdc0d8897d0706 0x27c2b185610662 0x15b4294821d0736) (w 0x2fbc34387fd001e 0x27c4a181ac813f 0x3c01888790ada 0x20b204fcbef0d26)) (q (w 0xcc04f41ad88de 0x33741cf83c88067 0x116c12d40338066 0xa84153862f0fb2) (w 0x27e2ba863f034e 0x18ec0d380b902b9 0xbf4050415d8aea 0xad466641eb8426)))) (q (q (q (w 0x2cc0f581f9032a 0x74c02680771c12 0x2e40ae8cf5039a 0xf54466863b034e) (w 0x1f643178c870152 0xcc04f823d13f2 0x7ac04e404d8aea 0x2e40ae81cd0252)) (q (w 0xf1404f863b034e 0x18fc22d897d07a2 0x336c433805b0aea 0x15d40d3804d115e) (w 0x42c5c88946809b 0x2f2c00480070d6a 0x2e44ec87510522 0x1e0198275009a))) (q (q (w 0x1ec453a8c030f55 0x1e0268033000e 0x2654a8c671005 0x243d881bb0f55) (w 0x1de63387aa8013 0xc453a82470011 0x1e0268033000e 0x1c004c02908dd)) (q (w 0x202c4a687b8800f 0x1e026800714ea 0x20a204ec2eb145d 0x295a04fc7b90086) (w 0x38442982bb0206 0x6ac4d4812f01be 0x20a405c81bd013a 0x27e04f844704ea)))))) (q (q (q (q (q (w 0x2a6002812f1015 0x214c003845d1051 0x2a6019804d0152 0x286a059c23f0335) (w 0x40e11f80b304fa 0x42e51c84c31215 0x42c0838b190ed5 0x214c0818c130922)) (q (w 0x11ac4a1841517e2 0x2a440d80071052 0x2a413b880a8153 0x20d4003809f0062) (w 0x27e02687b90066 0x1c427f889106d5 0x42e13b88388153 0x130c26a81251471))) (q (q (w 0xfa4609849109f2 0x11ac20a89430206 0x4963de8b850f56 0x2fc4094cd090f55) (w 0x118a092c7b1024a 0x57615386310532 0x27c02680330249 0x1240d888ba824b)) (q (w 0xdcc08140b38166 0x10544a18a391866 0x2b34176815c832b 0x2594401415d820e) (w 0xc4153819712e2 0x66e2358acf05da 0x11ac0d5c8f50eb9 0x27c0928d090336)))) (q (q (q (w 0x23d43b141bd8066 0x27c0cd81bd03d7 0x2dda0cdc1250066 0x5743b1883909aa) (w 0x9843b741bd977e 0x2efc0ae81bd15fa 0xfa426a89a4837b 0x6540de875d101e)) (q (w 0x1c0cd815d177e 0xc20aec033013e 0x105405441958086 0x23dc5ba40a988d6) (w 0x277404e89468337 0x2a440741bd84ea 0x2a641c83e904ee 0x3ac5f883710355))) (q (q (w 0x2a540544213820e 0xcc04f81250426 0x57411f81bd0062 0x57408381eb0172) (w 0x34b2054c09f0066 0x2443d6412585da 0xfa44c989a482bb 0x2a4140815d0f7a)) (q (w 0x576026898f013e 0x2fb417684cf0ea9 0x2e43d681bd1796 0x11740a141eb84ea) (w 0x50e0f58043025e 0x50c021800502b5 0x2a40ae803103d6 0x10e04f804d0066))))) (q (q (q (q (w 0x12406f8a6102b5 0x1d82054c8210b3a 0x2f9409282df151e 0x6f432280a90362) (w 0x2e413a809d1352 0x4bc40040a99022 0x2044054882d000a 0x250c0cd81028153)) (q (w 0x6f2081c46b082a 0x10d423341438172 0x2b3c31d8b5f0ab6 0x24ac10a841d0d0e) (w 0x295c46f81f90092 0x50c11f82a514be 0x40c13a80b91b8e 0x300c41040b98152))) (q (q (w 0x40c40080b9035a 0x9dc41040a98152 0x1ebc05480310173 0xc454a87ae8207) (w 0x208404f804d0152 0x50e00380330086 0x24440888791545 0x40c4008143105a)) (q (w 0x10c019809f0152 0x1e0ac804d000e 0x1092019c4a11235 0x125427c40438776) (w 0x2464ce8696809b 0x27e2ce832712a5 0x1212054c00d0fb9 0x2022081c0170026)))) (q (q (q (w 0xafc51e41438c96 0xc9c04f81bb1aca 0x5662e98d10813f 0x56e39c89671b49) (w 0x57620d84ef1ba1 0x1eaa0cdc3f70861 0x264c27d41b18066 0x1ff43d841bb8952)) (q (w 0x1a4455181ba837b 0x1ff40d887b08377 0x1eb20d8c7af0376 0x14b43de812f17e2) (w 0x6c40de87af0252 0x233a0d8ca750253 0x270c0b041bb82a6 0x6c43d581290d22))) (q (q (w 0x1453a87aa8253 0x6f66e9843c8363 0x6c60d889d90f59 0x1ef20f5c37b1bd5) (w 0x2bac2fc42138052 0x6c448287ae843b 0x1eac25181290f72 0x1ebc48a87ad08d6)) (q (w 0x8f609487b90362 0x91e0c582d5051d 0x128409489050f71 0x112094c1b10f5e) (w 0x13ec26189930a26 0x1ebc32b87730952 0x6c409487ab000e 0x1145df87bc808b))))))))) (q (q (q (q (q (q (q (q (w 0x25840184045847a 0x1a406a81148253 0x128c67182d08363 0x8f63da80d31536) (w 0x96e3dc8c530f65 0x22dc0ba891919b1 0xa459687af0062 0x174c2ea87b50f4e)) (q (w 0xe4c44e426182d2 0x16742dc847b0a6a 0x1e9c13087bd0cc6 0x19e42e985d50f6a) (w 0x175458185f884c3 0x14cc13085f48533 0x1c2c14482c10a62 0x3441b3877504e2))) (q (q (w 0x181c01883410346 0x2dbc3748acf02ce 0x10843da87a70b3e 0x130c47a875507d2) (w 0x9864c98415099a 0x28e0518ba500f1 0x184c30a85b30b05 0x135448587bd0d16)) (q (w 0xf14051814d0eaa 0x21b431a8355079e 0x384c1ae40a384d2 0xd040ad80a300ba) (w 0x134411e87aa856b 0xb460ce8261047b 0x264c002890b0a05 0x361433f42fd8f5a)))) (q (q (q (w 0xd7401e8bbd108e 0xbf415a80a305be 0x56c3d987b50f4e 0x28e02287bb0682) (w 0x1ecc05182d10f71 0x181447240a38682 0x131c268837511ae 0xc8c1948063120e)) (q (w 0x1ed41f4836706d6 0x2d0c47d42b58f4e 0x191425082d30972 0x1102168c4d1098e) (w 0x15ac16887bd059e 0x10843da87a70f62 0x13dc09c42cf8f72 0x248c1b3806307c2))) (q (q (w 0x1ed426882cf064e 0x235c5998d388273 0xd9c03183db07c2 0xc9c146892315a6) (w 0x23ec2e58930859f 0xf6419687bd110e 0x1ec42b584a309f2 0x1ee41348139059e)) (q (w 0x1dcc3da87a7056a 0x28e1a080a302b6 0x305a09ccbff0061 0x13fa0adc6f903f6) (w 0x140a130c3e904c2 0x34c4bd42b5800a 0x216401842cf8946 0x9e613c803085a3))))) (q (q (q (q (w 0x28546f382c307f5 0xdd217ec645133a 0xbe42ea84d7093e 0xbf40bd871b0d9a) (w 0x3bc2cb86a50d6e 0xbf6322899d01ea 0x112c1b480270b61 0x333a196c06905f2)) (q (w 0xb9442d844b05a6 0x7820f2c1e50dbe 0x794161847f04de 0xf0c4ce82fd065a) (w 0x3d407780f30c8a 0x1d5417688590062 0x1ed43d380eb01e6 0x114c605891281eb))) (q (q (w 0x175410e41e185a6 0x9bc56183ae83cb 0x876322899d0586 0x1b2434f827109a5) (w 0x7841b181e5043a 0x308c0318645133a 0x1bc40341e18786 0x1a2c47e42fd909a)) (q (w 0x81e1038a08865b 0xd5608d83e306d9 0xc20bfc17f0061 0xa4c018428f851e) (w 0xa4614880308527 0xc216ac2d50061 0xa5c0184295852a 0x37e06f8030852f)))) (q (q (q (w 0xc2070c0e10061 0x9d40184185830a 0x61e0c3803084eb 0xc20c5c18b0061) (w 0xa040c8418f831e 0xb6e16d80308323 0xc21aec92b0061 0x28ec018436f91da)) (q (w 0xdce4b1803086e3 0xc21bdc8df0061 0x296c018438394be 0xe6e4f980308727) (w 0xc21cfcb230061 0x2a9c01843a9965a 0x39e07380308777 0xc21e4cacf0061))) (q (q (w 0x2f9401843cb97c2 0xf061e08030879b 0xc21e7c9550061 0xa0403e43d19716) (w 0xf4e5f4803080fb 0xc21eac6b50061 0xa0462b43d79af2 0xfee6b6803087d7)) (q (w 0xc2200cd050061 0xa0464c44078876 0xe861d08030882f 0xc220dc7e50061) (w 0x6cc018441d985e 0xaf615e80308367 0x1e82218c44d0061 0xa040dc44358502)))))) (q (q (q (q (q (w 0x81614082048373 0xc20e1c1c30061 0x8e4018443b9142 0x11361408c488473) (w 0xc2219c4330061 0xa04032400f801e 0x114e2c8803080cb 0xc222bcb7f0061)) (q (w 0xa046ee413f827e 0x2ae05580308503 0xc204fc09f0061 0x7c4ae4031848e) (w 0x1c402401f8042 0x16541b54021901a 0x33f40484247876e 0xa2a048c6451a66))) (q (q (w 0xffc091416b82d6 0x130c28581f68247 0x197c0a9851d0b36 0x228c30e87410922) (w 0x48c06884d30182 0xa440f82cb0d2a 0x3ac5f541239036 0xa4c62580b502d2)) (q (w 0x9d44c680c506e6 0x2d40e1437380da 0x1d041b987ad0742 0x48c13a840102a6) (w 0x48e40d86950f0e 0x70e2bb8c1b147d 0x19ba1b9c0d51b79 0x2bac3f843a1912a)))) (q (q (q (w 0x33f42fb841f055a 0x127c443888f1192 0x13840a3445b8c8a 0x143ae414789b6) (w 0x1440a446f80de 0x10540de44738042 0x1a5403d41bd88d2 0x1a7c66a86f880f7)) (q (w 0xa429e448581aa 0x1dbc15b881e8917 0x1d0a246c80f105a 0x17e43d783ed0a0e) (w 0x3043a144939372 0x124c414868b16ae 0x1d84541810705a2 0x1234014878b1022))) (q (q (w 0x12664dc85028927 0xafc657826d10e5 0x1d3c5c385071086 0x17e41c883ed158a) (w 0x111c09f8cc90bee 0x1dbc10684990786 0x1262255c4930916 0x122c41684ab05d2)) (q (w 0x1ac14e42e98926 0x13ac0838a87159a 0x1ac4dc87bc80d7 0x1084290882d0ede) (w 0xa44dc87ae80d7 0x141c43787428917 0xa43c587611506 0x8ac174806b0916))))) (q (q (q (q (w 0x75c1718223044e 0xd72035c2df043e 0x235c41e41d786f6 0x8ae0a884308447) (w 0x2152174c497155d 0x8fc168443188ba 0x1d545ed82d08917 0x8e43d98433137a)) (q (w 0x124e3b98275001e 0x36dc12844978f62 0x1ce44b380c11212 0xc2a24cc6950ee6) (w 0xb7c24c826902a6 0x242c3d7869510b6 0x23c408944ab856a 0x9cc0758469082a))) (q (q (w 0x312c03d87388993 0x1ee26480eb08d2 0x28da0a7c14f0a31 0x1e5c4b344c980f6) (w 0xd0423144cf86d2 0x9cc21e8321099e 0x105403d84c909d2 0x34541e5407b88d2)) (q (w 0x1b321e5cc0517ba 0x1ef432282d703da 0x3b403486a50052 0xf4460b811901e2) (w 0xd040ce87b306b2 0x1dcc3da89b10796 0x1ec3dc84690f4e 0x130c1ce419d818a)))) (q (q (q (w 0x53a0cec0c5033a 0x288c1b3873907b2 0x11941a0843d0642 0x1054275897901d6) (w 0x53e13987b908d2 0x1ec0a7819d0ea9 0x11a420a8273087e 0x23c0828640829f)) (q (w 0x127c0a38755074e 0x19142e6891105be 0x1dcc3da815304b6 0x1ee422384f50f4e) (w 0x1ce41fa87b309d2 0x277c19083371446 0x10fc24886630f62 0x1ec3dc8a810f7a))) (q (q (w 0x1054234814f12de 0x53c274839c80f7 0x1ee203dc07b018a 0x1ce424c8c4b01ea) (w 0x124c1cd8bfc811f 0x1dcc176808f0596 0xafc03d87ad056a 0xd241668752820b)) (q (w 0xb8c170841100aa 0x1d545478ca709be 0xad43d387b5020a 0x1c8a082c07b0f5a) (w 0xb8402a8343096a 0x26f466584df05c6 0xb920a7ca8f115a 0x12d20cec4b10dc6))))))) (q (q (q (q (q (q (w 0x53c0ce80f5089e 0xd0c3da87a7056a 0xffc615419d868e 0x12f425a808f0f72) (w 0x36dc248819d0986 0x19143308399029e 0x1e9c15a81051192 0x1ec3d683430f6a)) (q (w 0x1a544398250833b 0x125a12dc7730f72 0xacc12d821d1586 0x19841cc814f1b6e) (w 0xad408288c90c8a 0x1eb41a487b50f4e 0xd8c05d425b80f6 0x112c56181e5092e))) (q (q (w 0xad4082864505f2 0x25a05dc07b0f5a 0x2ec3dc869507fe 0x67417c84c3011e) (w 0xe640a78db704b6 0x41446486450cc2 0x1e9c03d87ad056a 0xffc04740978f6a)) (q (w 0x1a5424884c30a3a 0x53c6db84ab011f 0x1ed43d388c90732 0xad432281050cc2) (w 0x125a05dc07b0f5a 0x3d456184510476 0x1ec3d682b5020a 0x3d405d87b881eb)))) (q (q (q (w 0xd2410e4097812e 0x175407a84970d9a 0x1bd43dc8ac30b4a 0x19f425e84dd011e) (w 0x53c6db809710b6 0x41446486610732 0x1ec3d682b50c8a 0x1eba03dc7a70f6a)) (q (w 0x11fa047c07b0506 0xbd445b409795f2 0x1c745a086a316da 0x196c2d6845f0e2e) (w 0x3d626a89b08177 0x41603d88c50f5d 0x1ec3d781391215 0x36c0fd4105820a))) (q (q (w 0x124437c80ab182e 0x23d458c80510f72 0x2b5459587a70f6a 0x169c1768b5681b7) (w 0x1ce438582bf0f72 0x1d543d380c101a2 0x1d5413083c90273 0x23c3d687b101b6)) (q (w 0x1ec3d781050f7a 0xf6468c81f881b7 0x101c6f685010316 0x2264313862b0922) (w 0x16cc1e38a3f16c2 0x1ebc3b987b90b4e 0x4143de80ff00f6 0x1ec13087ae829f))))) (q (q (q (q (w 0x23c09b8138833b 0x6740a781050f7a 0x15c3aa408f81b6 0x1a45958ad5011e) (w 0x53c06881190226 0x1e9c3da80db033a 0x1eea02bc07b0f5e 0x3fa02bc057008a)) (q (w 0x2ec42cd86731202 0x190c30d80290f5e 0x1ee02b87ab1396 0xdec0fc818b06b9) (w 0x1ec3de408f8706 0x6ec28e407b9222 0x94c3d584e907e6 0x1eaa06dc69500ae))) (q (q (w 0x502082c0571296 0xc443128605015e 0xd2c2a788d706ea 0xdb41b583290646) (w 0xffc6af896708f2 0x1e9c3da83d907f2 0x259a057c0570f56 0x1a5428e810502a6)) (q (w 0xf4c06c888c820b 0x16d419581f704aa 0x2bc08284e51abe 0xb7c2e585d701b6) (w 0x1ef4322885b110e 0x153412986950052 0x15c3d5807b0f72 0x82405d407b808a)))) (q (q (q (w 0x128447d80ad055a 0x2b6322885b0972 0x1eac03d896d0f5d 0x3634383407b80ae) (w 0x56205dccd1113a 0x2ec427865b158e 0xb5c2ea85d30122 0x84c06c888711ba)) (q (w 0x1eac3d387b5001e 0x84a05dc7b300ae 0x2ec3dc41398c8a 0x241c3d740bb80f6) (w 0x107205dc7b90176 0x280c05b80650466 0x14a42b581b70d12 0x19416787ae80cb))) (q (q (w 0x1f3c64f80390676 0x15c3d587730b66 0x19603d87b30176 0x14b43d387b50159) (w 0x1832056c0570f56 0xfe444385cb0d2a 0x1eb42728d5f0b6a 0x2de02b87ab000a)) (q (w 0x221c2e58b090ac1 0x14741ec83ff12ce 0x10e405b85290d2a 0x2b43d780050f5a) (w 0x15ac03287bd0bd6 0x1ecc02b87ab0176 0x2b43d781bb00f6 0x2ec2f580650f7a)))))) (q (q (q (q (q (w 0x3a032c0570f56 0x1ef402b87ab18ce 0x166c1c5893880f7 0x1ee41f485f5198a) (w 0x1e9c22084c709a2 0x195c02b80650a5a 0x2b6294807b0b96 0x128c21780dd001d)) (q (w 0x1eac29485430642 0x55c0fc40b780ae 0x16f46af864f02ba 0x13543aa80b70b7e) (w 0x1ec056856106a6 0x1ee29480650ee6 0xb4c22d85d50121 0x7e43298d5e8123))) (q (q (w 0x14a43b985bf0b7a 0x2b404887bc815b 0x1ed43dc800f02ae 0xd0402b87ab0f4e) (w 0x166c294856106a6 0x16cc2d787bc8123 0x15c3d5859b0122 0x3c06c895c8123)) (q (w 0x150c2a2832102d2 0x14a402b87ab0122 0x2b663387bc8123 0x31ea03bc05700ed) (w 0x5a44ae40b7882e 0x3642a185450642 0x6c0ad88088177 0x17d414083b507c6)))) (q (q (q (w 0x302405d859b0b7a 0x1ef43d387b501b2 0x2dc3dc80570f56 0x111c03280770f7a) (w 0x172c03d87af0a52 0x59a00dc00f0122 0x1eac0ec86310146 0x156c090407780ae)) (q (w 0x1ebc26a875500ee 0x1de00384c300ae 0x1eac00780290159 0x3c066807700ae) (w 0x15c3d5801b00ca 0x1de3788b9a8037 0x139c688813b1989 0x1e9c1f484c709a2))) (q (q (w 0x1ecc2e680570f56 0x1ce43468a0a80f7 0x17e4048c3d907da 0x2202051c5cd0402) (w 0xdb41b3801d081a 0xc8c1f1842f084e 0x1b24367840515f2 0x1ed468887bd0146)) (q (w 0x15c3d584c30f4e 0x17d404887bc803b 0x1e9c3da801d08b6 0x763d785cd0986) (w 0x15c3d58d0d00c9 0x19403d801d0123 0x7600d87b30a5a 0xc842918bb70be9))))) (q (q (q (q (w 0x740f98b2107ba 0x17342f580650b0a 0x76022801b0f66 0x1163d985cd167d) (w 0xacc3aa88630791 0x1eac02282e1055a 0x1204126404580ae 0x17341f4807b83ca)) (q (w 0x173403d40a38f66 0xf8c048880880f7 0x1e9c3da807b076a 0x7405187b3088e) (w 0x246032801b008a 0x1ecc2e681390cf9 0x24417180a30f5e 0x7600d8045003a))) (q (q (w 0x19f43de86431a61 0x3740ee4045911e 0x226425182bf01fe 0x1ee402b87ab0b4e) (w 0xa43d74091803a 0x32c68e40918122 0x2bc1888809008a 0xdb41dc834b0646)) (q (w 0x357c4b3847906d6 0x4141ec83f907fe 0x130c3d387b501b6 0x743dc844700ca) (w 0x15c3d5801b0f66 0x13d404887bd0c8a 0x82409d8b408037 0x134425084b911f6)))) (q (q (q (w 0x1eba022c645098e 0x2443de80450036 0x1eac3d387b5003a 0x6e032852d00ae) (w 0x7626d84e106e9 0x11657582210499 0x582032c0570479 0x6e02b87ab0036)) (q (w 0x327c6c783010f65 0x166c29687b50bd6 0x28e18089028123 0x1ee4051800f0f65) (w 0xc84191817d0122 0x2724217861f0816 0x191433082cd058a 0x14b43d387b512a2))) (q (q (w 0x1eac633801b0922 0x15c3d580d300ae 0x46401f84288123 0x1eac3da80d30226) (w 0x12cc6af83b100ae 0x124404887bd0976 0xc8c5fb403f8036 0x117c013817b0816)) (q (w 0x7741018901085e 0x1e9c3da80dd123a 0x1ebc00d84910a5a 0x24602b87ab007e) (w 0x1eac00283c90f59 0x2c643aa809100ae 0xfc3d7801b0922 0xfe032896c8037)))))))) (q (q (q (q (q (q (w 0x248a032c6d900ed 0x84a03bc36d0766 0x1eac00d87b11806 0xfc3d5401b80ae) (w 0x6e00d87af00ae 0x16fc0c58a890cdd 0xfe07f82fb05de 0xef202bc4e50f51)) (q (w 0x2461db85d709ba 0x6a051c5cd08b5 0x2cf400d40ad87f6 0xddc1c084be815f) (w 0xcb43418da0816f 0x2ee3c384f104aa 0x34459e8cdf0515 0x2f9c05d82bf01fe))) (q (q (w 0x32e4c7801a8177 0x18f42388437073d 0x2ec01486830196 0x9245e140bb967a) (w 0x28a44d1875e8197 0x166c32180cb0e82 0x20543c386750ce2 0x1a1c05d881b000e)) (q (w 0x32c4c780fe8197 0x206a065c01b1022 0x124440880bb120a 0x32e01480cb019b) (w 0x206c65689051021 0x2eaa06dc4910176 0xe841bd838304ea 0x12cc6bd88130a56)))) (q (q (q (w 0x1e1c06d87ff019a 0xf040658007102a 0x2ec434881a819b 0x190c16f8007102a) (w 0x7140eb40cd819a 0x18ec13a82a10342 0x3360658787019a 0xb4415d80fd0a19)) (q (w 0x1a1c06640db879a 0x44c075838e819b 0x3443c38a830196 0x24a46ef40dd819a) (w 0x48654382a7020b 0x173409081971409 0x28a408283048243 0x444036874104c6))) (q (q (w 0x204c068812101d6 0x173406587871af6 0x205434380dd019a 0x206c0148811000e) (w 0x75400d40bb8176 0x33611c848a8197 0x6a06ec62f0521 0x290c6764105830e)) (q (w 0x328400d41119016 0x4e60e8801a8243 0x10920a0c2ad167d 0x1ac32c414f877e) (w 0x2a4006819e82af 0x56e03481e08153 0xe220aec5791109 0xdb20b0c4e509d2))))) (q (q (q (q (w 0x145c00c83d900da 0x197424886950f2e 0xcec23488190b36 0x191418c832102c2) (w 0x1c6418c88d50576 0x2c2c18f82bb1886 0x24b41a0857082cf 0x6c190833102c2)) (q (w 0xaec18c81670af2 0x10ac20583f082c3 0xda41d980d31a2e 0x1c5419d838b1aae) (w 0x15e400d807102c2 0x1c3402482bb02ce 0x34e27a8321061e 0x130c42d82df16e5))) (q (q (w 0x11a415d86950a2e 0xcfc19e8319096e 0x1e8a069c0d30a82 0x34e18c80d30052) (w 0x1bc0978b3d0f3d 0x59445f82a082c3 0xcc40b0871902c6 0xaec18c80d30e4e)) (q (w 0x6c449872c82c3 0xc8415d85790ad6 0xd1c4e8879282cf 0xc8400d892d0682) (w 0x1c9c0b3831902c6 0x58c585823101a6 0x1c9c0b382bb0632 0x58419e80d381a6)))) (q (q (q (w 0x584069833e82c3 0x586479819481a7 0x2ce20b3c2650575 0x59c19e854106ee) (w 0x2c9c2cd81ef0576 0x1c4c19083190e5a 0xc643d182bb0d16 0xc8439681610036)) (q (w 0x59e069872f0e26 0x3fc2b9877d0035 0x9a41d189f7057e 0x2c4400c83210d16) (w 0xc8415d8167067a 0x1e8c069872f0e26 0x30fc1b441678632 0xd0400c892d0036))) (q (q (w 0xc7c15d85651622 0xc640b18b0b0642 0x2c320bec0d30e5e 0x14ec38d82af0412) (w 0x2c440b8877d15c2 0x5f42b9801b032a 0xc8438680490576 0x34c39781670e26)) (q (w 0x1b543ca8456830f 0xc6458588c5045a 0xcfc069872f082a 0x1cbc1908b110032) (w 0x1cb40b0801b01a6 0x1cbc1908167030e 0x586393871301a6 0x58422388a70631)))))) (q (q (w 0xaec2b5817c82c3 0x225c353416782c2 0xa5406480d50346 0x125415f83750df2) (w 0xe1c47d88c9094a 0x5942cd80c50c8a 0x34c39781670e5a 0xc3c1908b0b0632)) (w 0x17d8e1a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,2040039),(4,16711950460),(6,119860593524869),(7,15504023604),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1376296),(14,15053020597939398524959),(15,382835106726879237),(16,116556286443604),(20,2072801),(24,125906028175412),(25,68726255525973),(27,127008022872199),(31,77380587539269643840774196),(33,33854018585800178959499308),(34,60480052142127),(36,80273342496881),(38,563003286044237904),(39,12751806599),(40,6510207007),(41,32040039484009432142389279),(42,51682885550111),(43,74961702855361106359713912),(44,170161456337575601869779096912309474443270),(46,126457663250599),(48,981902380739707084),(50,2150187984959095424155178775380034),(51,335877),(53,558512880690389039),(55,139102516093015),(59,454910296910757896),(61,62129319837743),(62,14228299829),(63,68726255362065),(65,279807698249605407915045617680),(66,32039854985043497655091209),(67,112162870763652),(68,262468980880201815603684622340),(69,477434892520013855),(70,67707815860246259181011094),(71,9335083927877155209268),(72,563006584109260870),(73,1463717712080592900),(74,1008923970584100949),(75,1010196854494033513134938357819),(76,515045321926098099812703469702),(77,876638),(78,15503605935),(79,563012082606972980),(81,4612194984566023053378),(84,4503234738855163041584227376316550),(85,139104395952180),(86,125906698272808),(87,139104932995112),(88,227806962269875431708943237124),(89,594281042293027073022000922737),(90,12819202210),(91,123160135106767),(92,8412724156710349348905),(93,139104932773974),(94,103915527094324),(95,127008962273404),(96,434193),(97,56630687965263),(101,1044931881580167208),(102,8855468597903625322548),(103,105016045478050),(105,1013418227852689540),(109,8855401030164447002676),(110,124807187431476),(111,117107988783156),(112,117107988668468),(113,1121521665903853652),(115,1026939476591665204),(116,55531042119757),(122,6510043167),(123,1787980734951317508),(124,1153025970829410479),(127,16980090932),(129,131956026753228),(130,125905154768936),(133,9298185902040080097321),(135,62128917176382),(136,8855473099849622782000),(141,68727664648261),(143,1139513522008613011),(144,136904567357480),(145,123709420339286),(146,11141374087),(147,116557896908809),(148,103366039478324),(150,59380540940373),(151,1139536064345866327),(153,77380144848943670346965168),(154,14429765779),(156,1044926384022028328),(157,6510256205),(158,68726858965015),(159,1135024762164027444),(160,7382474811),(161,2494998853555208902241349538431006),(162,1135039055814991959),(163,20771479608896829206319986093723213855),(164,9298280535359232942167),(165,9445746396066402181280),(167,33854018585813373099032620),(171,4575342035962545569839),(172,309519166071417308204323258414),(173,309519165886850767932715352073),(174,9335137994716478996649),(175,5704589329),(176,1026929026734801028),(179,1040439825616912516),(181,270245117720600596),(182,138552692973661),(185,55531914207237),(187,62129319927895),(188,1116980128896811128),(189,10773348923201055662084),(190,71636123486931041899225109),(191,95119098552372),(193,131402243891334),(194,92919806599220),(197,125905692565556),(198,12013510709),(199,125905155432500),(200,774711505958502453),(201,1026915284316102788),(202,1026874047126208553),(205,76473450484232147501858961),(209,218257487446025),(212,8302007727800557142149),(213,954849990005235796),(214,138555176222816),(215,876630),(216,3556950021),(217,10670735368),(219,1044961022799651021),(220,83023128199221),(222,69219305198682468769243342),(224,4132561611055247695909),(225,77380587629366377950249148),(228,968382232652865668),(231,131955623329879),(237,16107004001),(239,8117526740523471757348),(241,7181492294),(242,67077793251375),(245,9445872508401713119451),(246,67077792981023),(248,1139542655241158743),(250,1335316),(251,1085498367919530129),(252,102266259734690),(253,1787965338030366724),(254,1080980467190988853),(258,9335065929424986849333),(259,508963385963290661),(262,558512880086581315),(264,77380587552798587014054061),(269,131957302001805),(270,37783101124387834624802822),(273,262473816841743702751833014276),(277,1085491216127352884),(279,123159530176599),(283,1080932088410931287),(284,125906900500532),(287,131955824976004),(289,8389492789),(290,4612235482323690332168),(291,8389255176),(296,1153054006630940724),(300,1044962122311327879),(302,102266460979345),(309,20771398479255693815495819495978942508),(314,1466420),(315,55531041890345),(316,12013690932),(326,6778568709),(327,103366039732276),(328,103366039601204),(329,97867541938228),(330,846774597487591476),(331,103365100077108),(332,62128715857967),(333,1153060607593390253),(334,999917328065257639),(340,126458065109079),(341,126458200227942),(344,74961592143371466978656376),(347,123709488275615),(348,1787976885251416082),(349,131951194325124),(350,1044961021926613044),(360,12751913012),(361,8389238854),(362,12684992564),(363,68723033874452),(364,118207835963539),(365,139100905906228),(366,8302025743299115630788),(371,15905824828),(372,262472608211071987804788867116),(375,105014904504479),(380,8389378095),(382,558512881428783188),(383,136905372770520),(384,56631426015279),(391,80273342496835),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(406,139104395952301),(407,11953940565911115702276),(409,77380144848943668265959486),(410,1139532216055480416),(412,125358554316997),(423,60480052453383),(424,1139537163924217958),(426,563017031214538760),(427,67103352950414751847989380),(429,8389402655),(430,12617809972),(431,1139533865389334624),(432,3910993502291873857566),(439,11007066164),(440,103363288014900),(441,29140413915141),(442,15053020595190753755202),(444,923326993851793540),(445,1139514621251829812),(446,56631157776391),(447,932334193106534532),(450,986377388634980484),(451,67077122302031),(457,1031422181135917108),(459,16979877940),(463,16979755060),(468,16979886132),(470,1035941177349095574),(471,247607957346947703477348139014),(475,8389271631),(477,12617678900),(481,7584014415),(483,1139543212245262498),(484,14429708340),(487,563005484933226548),(490,10067542068),(491,1008887688713732148),(495,508950742452011053),(498,1139547609956532436),(499,508967237811183693),(501,1008859098793811989),(503,62128917282833),(504,2271892347914856037619194541916176),(512,1085491216127361076),(513,14831853648),(515,4787215711312250152694669764755508),(516,127558852722851),(521,14351972260597132320786),(524,68726255362056),(525,9335137961726834892852),(527,68726725271643),(529,990910129817288852),(534,81923415244853),(536,1135043453593067607),(537,1031441424602669108),(538,616566985794377865345715175477),(541,117110606028852),(550,10000326709),(553,11141300276),(554,103365905481887),(556,463924643527933961),(557,4612194985665668923458),(558,8389402711),(567,1139497575264215070),(569,1035945576267448422),(574,53332421533776),(575,68726724984891),(578,17614238570641620622588729482119626758),(579,2474706541639984282934696663859250),(580,12818817118),(582,9297717512285738139678),(583,901258132033129809413424119861),(591,563017031214809165),(602,2535581006945192283979031268245550),(606,68725852823612),(608,138553499295951),(610,119687567288493311217205314),(613,1008893737839919200),(617,8389042226),(627,62129789829217),(632,1139543211641258146),(638,62128917282903),(647,56629546967087),(648,16712081624),(650,14832082997),(653,11953940565910712549380),(655,47831507435527),(656,138552828133500),(659,213861857525859),(670,1139533859148005463),(671,8597155632980245651604),(696,1013431976379195590),(708,123616465476733269268643844),(711,6913007703),(713,8855482117502895767718),(715,1842020080779714564),(716,68725315878991),(720,32039855025576994484535337),(728,8389042212),(732,68726255534125),(736,68725987008559),(744,13221855373),(749,972895728153313390),(751,1842020080779591684),(756,131407076245678),(768,68726255165481),(772,3557105669),(795,62129319985239),(804,10773348932546904498180),(812,67077793103919),(817,68727060865116),(846,1769950938648330244),(847,1787965337157812228),(851,1842008532686258180),(853,3252503),(854,25994340227052891329839108),(855,1153060607592718445),(857,3252517),(860,3350821),(862,3252519),(864,222655533957126),(865,3350823),(868,1783483730447679532),(870,1819512527466643500),(877,14794766178158820032578),(882,7382786110),(884,3252549),(887,3187015),(890,14942340130748496445506),(892,14610298737421724516418),(895,68727060881495),(896,463926292795170823),(898,3318111),(901,3173137251242355179540),(902,80273342496875),(903,8194355943112834937595936186089476),(905,1026900988382969956),(906,954843394345042004),(908,1134987379439861884),(909,68723436593188),(914,33853686508386851798302724),(915,963850593599782998),(918,1035908187637710950),(919,1008886589873487968),(923,127006345101462),(926,9445872508950864920789),(941,711649014467035166),(954,11953940565911384195142),(957,9445872497403912011936),(959,2150098844208105591415719610859524),(966,68726859505751),(968,563012082942648386),(972,2150098844208105591415721020260358),(980,1117012568181407864),(992,1842008535035191302),(1015,77380144799411771899838671),(1018,60480052510807),(1020,8302007727800624390277),(1022,16712081637),(1028,2150173131189928875084353894891550),(1036,129757943210147),(1049,82470956228702),(1059,1783483733065318466),(1061,508967235126427693),(1069,8389378110),(1074,2150170653798176453410861072367660),(1077,1153024869572804753),(1079,696337),(1080,1121514519011033236),(1081,4026966066),(1086,60480052568134),(1087,1116981226327769118),(1089,55531041751060),(1091,8389509214),(1095,8389509182),(1097,56630687858729),(1100,9445872508951536042172),(1101,1153060608666992819),(1102,262470492037476332793191841836),(1106,12751913107),(1108,62127776047141),(1109,62129319952446),(1110,6107619359),(1114,16712081577),(1115,6510305342),(1118,6308741171),(1121,1335446),(1122,8389402677),(1123,8389361724),(1124,8389492796),(1125,121508719468666),(1129,53332153090118),(1136,8389361723),(1140,11946786966),(1146,7584096287),(1149,8389492828),(1151,103364830945329),(1154,7584096348),(1155,7584096350),(1156,5838725128),(1157,8389402718),(1158,5369282601),(1160,68727060881502),(1162,7584096343),(1163,55531511914516),(1165,6778749013),(1167,91811972677640),(1171,2751643665),(1172,117658348167263),(1174,4698177577),(1182,252559716803036370987714134020),(1183,7584096323),(1190,696361),(1196,16912310364),(1204,16980582632),(1205,262470492037476332792856092678),(1206,6510329941),(1207,8523409190731657134287),(1208,5704687657),(1209,104465417109565),(1210,1044962118283829335),(1212,1220630),(1214,117661570228358),(1215,434184),(1220,77380144799408472895103136),(1222,335892),(1223,434217),(1227,109408789782566),(1229,1139534415213011140),(1230,563017031214342189),(1231,11953940565911451246596),(1232,1013430327178879126),(1233,549501283859177503),(1237,62129789599789),(1238,29140346839060),(1239,972895731307806868),(1240,6308716575),(1244,3221561382),(1245,6510313559),(1246,6912925727),(1248,954860989081362564),(1250,1080990361252012126),(1251,7583875089),(1253,67077793439838),(1254,140754200305877),(1260,16711950551),(1264,1013430327178879174),(1266,1117010915222388856),(1272,60480052568102),(1277,33551491928950896100589612),(1282,62129320009766),(1283,16106971203),(1289,77380144799408473029337248),(1290,563017031214735420),(1291,8523413666835372630078),(1292,1135024764445753439),(1294,32989308690452),(1295,801697365299544151),(1297,7583858705),(1302,139104395477152),(1311,9445872513900143747260),(1312,495452589295714313),(1313,1080990368634101844),(1314,9445872495206566863053),(1317,5839167519),(1328,68727664902229),(1332,11140841523),(1334,56631627538470),(1335,1153060608666992763),(1338,16711950549),(1342,1153060603700699281),(1345,139100905914530),(1350,1135032458745126981),(1351,68725315715103),(1356,62128917086216),(1360,9335169515514951745656),(1366,68727060791341),(1369,138553766846531),(1371,7584178224),(1372,1117009263874285661),(1375,5838807071),(1376,8389533793),(1377,68727060865084),(1378,307042076661112988414421516332),(1382,14429864095),(1386,794715),(1389,16912310332),(1394,6510215199),(1396,62129320009798),(1397,8187682863),(1399,55531042111529),(1401,119688268305299409180672066),(1403,1787975785739788319),(1404,15053034108739421585474),(1408,9298185950420471021628),(1410,1220616),(1413,108312969494662),(1415,548905),(1416,6510116881),(1418,11252991316006586122306),(1419,1135025313731870844),(1420,6510313503),(1423,1026907583170748508),(1427,59380540940356),(1429,794701),(1439,7382483003),(1440,2271899778577775274351287710793772),(1446,140750106263727),(1449,307042076661112988413951754284),(1452,999917878961684551),(1453,1135043453593067613),(1455,77380587570810235804811452),(1456,9445872508951535780027),(1461,9445872497398072647721),(1462,14942340134597927993410),(1463,14610298741271156064322),(1464,1121517267924459668),(1465,1556643),(1475,62129320009815),(1480,127005539819679),(1481,68726255534157),(1485,12027736550504988786756),(1487,56631426162767),(1489,10847149425138585632807),(1494,6510329873),(1500,9445872513900143747292),(1501,69521536635570077949935753),(1503,16980582616),(1504,139104932995288),(1506,69521204589670402033369222),(1510,9335178527112722612397),(1511,6912958551),(1518,972895731307823254),(1519,105011749773343),(1523,139104932995301),(1528,139104932782293),(1529,62128715882575),(1530,262471701406067351385574752260),(1534,7010609527005029589137),(1537,8389435477),(1542,696387),(1544,8389156914),(1545,990910679573217413),(1546,696342),(1547,434198),(1548,5839020053),(1550,7248584771),(1558,5704802357),(1561,972895731106570390),(1562,6912925715),(1569,9335137996365948010660),(1573,180241),(1577,68727060881470),(1582,139103723774005),(1583,60480052543575),(1587,8389304373),(1592,9187514498681872752846),(1593,999919528296767638),(1594,8389361717),(1598,1040422779696635926),(1600,1008928926910234782),(1607,131957436039345),(1613,10847149439983603220486),(1619,5839142943),(1620,11732521078685365026839),(1622,139104932864213),(1629,8389402641),(1630,131951059804241),(1637,7382687775),(1639,262472003526792244406432153644),(1640,46733271195701),(1648,72240992499850645983035528),(1652,32038674249289998237229062),(1656,262470492037476332790507159556),(1659,1153060608667254963),(1660,549710667369995814319500083332),(1661,62129319952471),(1664,5838725140),(1669,55528894365737),(1674,1237045),(1675,163857),(1678,52231030431764),(1681,4026966052),(1683,6510272592),(1686,104464746012807),(1687,8388993063),(1695,98410317651988),(1699,8389402704),(1701,9335137994716478775460),(1703,6510190600),(1707,5369266217),(1708,1153045212417196191),(1710,4612109407376003186714),(1716,5838905375),(1717,127006345150599),(1741,9150661540731674001528),(1754,2751643668),(1759,97868078956706),(1780,29139474219027),(1790,88859811116179601865359365),(1793,1117024657037074519),(1797,8560081976655523119124),(1798,1819512527668027438),(1802,77380144848951916751347888),(1805,1153054008510218409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696131 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c06984a90e5d 0x5945858295057e 0x191c24741658632 0x1a9c38f8375092a) (w 0xf840b280c901aa 0x24b46ab83450696 0x5f440c85790036 0xaec06281670e5a)) (q (w 0xc84187870d0092 0x58429680d30e5e 0x99c70541658632 0xaec4c6801b0af2) (w 0x2c4400c81631616 0x1cbc19081610632 0x17a20b2c16501a6 0x9a430985d119c2))) (q (q (w 0x355c00c83d90d16 0x16cc00d80791622 0x5943d180bf1a96 0x2c2c190831f0576) (w 0x58418c81ef03d2 0x7d203cc0d30e5e 0x2fe38c839701a2 0x13ec3ad84c30151)) (q (w 0x10b422184911632 0xe141bf831d00f2 0xf1c18240a986f2 0x2fc70d801b032a) (w 0xa439782bb0d16 0x6a069c71901fe 0x1a2c20d803f032a 0x2ac21b8356807f)))) (q (q (q (w 0x34c01f84f3073e 0xdfc03c82bb0152 0xa439780bf070a 0xfe38c806f0e4e) (w 0x1ff4054c8b5025d 0x1e415d88710e4e 0xdfc1c2803f0f52 0x34e38c80bf06f2)) (q (w 0x70c5f880a90e4d 0x1ea4069842d01fe 0xe141bf8079007e 0x1c6434580bf06f2) (w 0x3454231403f8576 0xe14030831d0636 0x11dc05f837f06f2 0x18631a84f5007e))) (q (q (w 0x1c6403080290e5d 0xaec13b80ae80c3 0x1c641c280610f52 0x1c5405f837f06f2) (w 0x57421a40a9807e 0x34c054871281a7 0xc7c15d80610f52 0xde438c838500f2)) (q (w 0x832030c0bf06fe 0x1417e40a9800a 0x34e13f811e817f 0x31c208fc35108e5) (w 0x9d46df412f800e 0x5862c58b4082bb 0x562022c2250089 0x8fc05941598baa))))) (q (q (q (q (w 0x2461a680908167 0x6a00fc0d7003d 0x95c00d40d78afa 0x59e0c0801a82cb) (w 0x6a0bec17f0035 0x98c00d417f849e 0x61e132801a8303 0x6a0cec57b0035)) (q (w 0x15bc00d419f8af2 0x70e2b9801a8377 0x6a0e2c2670035 0x1d400d41c7838e) (w 0x1ce039801a80eb 0x6a0c2c1850035 0x69c00d41a18342 0x6260c4801a834f))) (q (q (w 0x6a0d2c1a50035 0x72c00d41cd839a 0x6e0e9801a8397 0x6420c9c1b50325) (w 0x6d42c34191836a 0x6d60da858083a3 0xfc38c80e5073d 0x8e4168403f80c2)) (q (w 0x74e462803e80c3 0x6420eac1050a8d 0x75e2a18547042a 0xfa0ecc1a70ac9) (w 0x61c00d41dd98ce 0x7a607681a283c3 0x21c20eac19f03a9 0x77438a8079085a)))) (q (q (q (w 0x7ce0d382a683df 0x145422241f585da 0x1cbc2348079085a 0xfc0ee871503a6) (w 0x8060c3830a83bb 0xaec145817105da 0x90468581868407 0xaec10182bf0612)) (q (w 0x180c2a4420385da 0x61c12f81d70322 0x5a4173854883af 0x75c18482bf0516) (w 0x1e417682030e26 0xaec34a803f063e 0x35a43ad41d782a2 0x3440ee872703ae))) (q (q (w 0x1a4406b863a83af 0x75c0e9872e83bb 0x35e06b863e83a7 0xb420ebc68f1399) (w 0x130c322867f05be 0x114a101c03f03a6 0x80c233831d02c6 0x230c18d416383a6)) (q (w 0x58e08b80eb02c6 0xc3405283ab010d 0x17c34a81530a3a 0x1b400c81c507fe) (w 0x21e15d816300e2 0xb7c5b981530801 0x6404384c310b6 0x74c15d803f00da)))))) (q (q (q (q (q (w 0x74c1e4401982c6 0x641ad872e810f 0x66043875b007e 0xc7c0ec84090635) (w 0x21e15d81c30032 0xfc41ba85971895 0xdac5cf858f179e 0xd1c5c9828d08b2)) (q (w 0x1494024870d061e 0x1c9c01f80870e5a 0x3ac1ea403f8032 0x74c4c68117018a) (w 0x33c201fc03f00e2 0x1c4a024cbcf02e6 0xae437c403f807e 0xdac1c680c3179e))) (q (q (w 0x1cb41a38893186a 0x1c4386830f001e 0xc7c0e9803f03aa 0x6439382bb00f2) (w 0xb409a8018807f 0xb634588988033 0xb7202bc4e900ad 0x16c39b4079882a)) (q (w 0x16e0ec80b512fa 0x61c34a819f0c2d 0x1dd2043c3f90b6a 0x1a9c37c86ed07ba) (w 0x30e03480630346 0x12e052804b0141 0x121c5fa84490a35 0x1be4374807106e6)))) (q (q (q (w 0x28e0518122814b 0x51a0b1c4af11f5 0x28c62989110b46 0x205c40f875f1036) (w 0x1a54503868d09ea 0x188416180588147 0x116c1a7849f04d6 0x24441a38637133a)) (q (w 0x30d432280910b9a 0x26f43b787670ed6 0x1e443b14059940e 0x6ec60887670ed6) (w 0x31f42c98a1909be 0xa84075826d0c5e 0x33ec4214173854e 0x7164298a19103e))) (q (q (w 0x16444783470a1d 0x28c0eac68d0d2a 0x1a5434681c50b9a 0x3dc4ce86c88147) (w 0x216c0d882e305c2 0x1d9441d84df01e6 0x71432280a3102a 0x752051c6950d1a)) (q (w 0x206c41f80590bb2 0x1a3434a81c50146 0x3543cc821c8147 0x134a000c2c30002) (w 0xbe442d836104de 0x56a07bc645133a 0xb4c1aa844b00e2 0x2940bd415b8c8a))))) (q (q (q (q (w 0x333c137871b0002 0x1e44322899d00b2 0x56c1ba86b9000a 0xf0c2f5846f0ede) (w 0x626b87590ece 0xc2c05181a702e5 0x26e439981530302 0x79416f822707da)) (q (w 0x410f8aeb0cb2 0x17ac22389290ec2 0x3dc237876f0c8a 0x35a4237876f0ece) (w 0x3174037811e8003 0x18bc50b4059888e 0x3ac15382a505be 0x732051c1a718fa))) (q (q (w 0x59c0e540a58312 0x127c0d7814681ef 0x19142e68c531222 0x69408482a6823f) (w 0x2f7461983ac828f 0x3246f4415b882a 0x104023811482cf 0x67409688208083)) (q (w 0x5ce5e28bdc825b 0xa420c4cc130371 0x5ca0e2c43f1196 0x4141b74173882a) (w 0x69c0e1801a83ab 0x8361618a1c8407 0x84e15080cf0399 0x21f4443830110c9)))) (q (q (q (w 0x191429289fb0cfa 0x16ac0ba8536843b 0x886266837c82eb 0x119a099c3c50265) (w 0x4ce09983f71c2a 0x89619685bb066a 0xb5405e81a102b9 0x8b607f866e844f)) (q (w 0x642118c4e90fdd 0x1bb44cf41918072 0x42e085880e8467 0x5c009800d007d) (w 0x32009c3f3001b 0x11a4509814b1312 0xd740be80b4802f 0x52e0c38227060a))) (q (q (w 0x32e10782150195 0x72a107c17d06b9 0x114a11dc1a500e6 0x83a11ec1a50212) (w 0x7fc1ef420f85b6 0x92618b8c9a8483 0xae2126c1db0115 0x82432e424f818e)) (q (w 0x1d415d42098cc2 0x4401f425380e6 0xda2005c0150016 0x17c0e540118346) (w 0x8fc45281d2802b 0x9565b6890683a7 0x1b0c5748ba313e1 0x26ac2538af9158a))))))) (q (q (q (q (q (q (w 0x2014521804509ce 0x140426884a30222 0x59a088c3e9120e 0x88c35981a30c92) (w 0x18c00f84d116de 0xf6c1b28088803f 0x31cc081408989fe 0x11ec088846506a6)) (q (w 0x241448384a90986 0x34408980eb127e 0x25b400f870a8207 0x202c3f9824d0276) (w 0x76c06881190206 0x13d4223863508ee 0x51e17681468207 0x38342ea81a70bb5))) (q (q (w 0x131c254870b0222 0x241c48288f516da 0x40c1c58447127e 0x3ac27a863508ee) (w 0x40e0ed80d10226 0x1fcc04584a30161 0x18c0ed81031016 0x344089811900d2)) (q (w 0x6bc00f408b888e 0x30b422384d50e16 0x7e06c81190276 0x4ec00f809b0111) (w 0x34408c806900c6 0x13540fd8846803f 0x1a43458a7d0eba 0x305c06081190e7e)))) (q (q (q (w 0x1f5c462880f01a2 0x2c045801f100e 0x2260d08a82803f 0x32045c62b0ce5) (w 0x183c31385e1036e 0x11340b9409b8c2e 0x11ac5b88c130372 0x67431d40b1882a)) (q (w 0x7e413d82a28207 0x2c2088c00b05de 0x4ee24880b1800e 0x189c62181910a85) (w 0x1a0c2bb85b31772 0x8420c8c0b902cf 0x208433685770c4e 0x1a0c0c882770b76))) (q (q (w 0x6de25681ac8323 0x20020c4c189087d 0x2f0424880b102da 0x42c25080b88373) (w 0x6e421082ff01ae 0x2dac40140b99782 0x1a2c23581670946 0x200206bc491065a)) (q (w 0x124405780d70322 0x2002057c0b908d6 0x2bc06bc16d036e 0x26a057c0b908d6) (w 0x3e204dcbb90b66 0x263c08140b985d6 0x6d431d40f98d0e 0x59e34380070217))))) (q (q (q (q (w 0x18ac15380890ce1 0x1a1c56682ed020e 0x1abc2fa41918016 0x6443ae41b79346) (w 0x202c52183e9036e 0x1a1c00384910042 0x4ec07c81670946 0xfac4c64021815e)) (q (w 0xec0f740f99002 0x85412983390476 0x9740fc82d90536 0x86c0aa80b90256) (w 0x19d43bd862b0ca2 0x18ec0ce81eb0ce2 0x2c03e81910d0e 0x33dc2cd812c8077))) (q (q (w 0x2a0c0d082eb0542 0x200400388230076 0x3e400586870c76 0x2bc248813b0042) (w 0xee164816a8043 0x86010813b01ad 0x1f61a2834b12d5 0x26a057c17f1699)) (q (w 0x61c5dc819f0c9e 0x26e005868b09e2 0x2f3205cc027065d 0x9ec0d081f91506) (w 0x41c56682a70c56 0x124406bc00b05da 0x4ac572876c8257 0x124404d885107d2)))) (q (q (q (w 0xbc211409b9056 0x44404580cb0056 0x69c0d0857f1506 0x2b340a382a703a6) (w 0xae00582ed020e 0x124401588f50ed9 0x20ac428898f0136 0x34fc150402f8042)) (q (w 0x2bc0d0808b857e 0x1a2c4c780d1016a 0x124401784f1065a 0x844158ab90016) (w 0x86010882b16b6 0x14944d881750439 0x26e60982b0805f 0x203423484150922))) (q (q (w 0x840148855095a 0x139427481bc815f 0x32c50a88368197 0x203416586450922) (w 0x2bc0148855095a 0x292088c8510042 0x158c1a9803f191e 0x69c0ec8259026a)) (q (w 0x69c5dd40a58a52 0x6ec052412b826a 0x6242268cf8814b 0x2c20a8c13087e) (w 0x1fdc424802e825b 0x1db424e838b0986 0x2104014885509d6 0x2bc02b8087106e)))))) (q (q (q (q (q (w 0x1e2017c1110042 0xbc0e18617074a 0x215424884ad101a 0xfe40c386950052) (w 0x8408880af00ae 0x32c3008836805f 0x8c40148855025a 0x12b4406869508d2)) (q (w 0xbc01488550922 0x844ec80210222 0x2144017c9050043 0x231442a40579056) (w 0xae06b802a80f3 0xc12043c917106d 0xbb4044c2a70112 0x222057c00b020e))) (q (q (w 0x4cc55040898016 0x22405a832d0b76 0x2c20a868b030e 0x2a84335819a8197) (w 0x72c01a80390846 0x1d40c38a830342 0xd600580cb13ca 0xc1405a829f01ed)) (q (w 0x32c4f28075006a 0xd6005868b030e 0x17a430983fd16bd 0xbdc19685bb016e) (w 0xe600580b505d6 0x1d400d819f010d 0x22454189e50342 0xd44068039060a)))) (q (q (q (w 0x61c34580af02aa 0x20ac03c800b145a 0x6e010805701a2 0xd60c3868b015d) (w 0x1cc00c403980ae 0x80c51681cd02aa 0x2c0e18187034e 0x1e402b801b0072)) (q (w 0xb24364401b9056 0x263400d40398586 0x404095401b81a2 0x15e234841504a6) (w 0x2f2039c00b03f1 0x2c12840758016 0x21e0058a8280f3 0x21aa05ec00b06f5))) (q (q (w 0x2c51640cb8016 0x3de0058bfc81af 0x100205ac00b0169 0x2c53e41118016) (w 0x4b600584f08257 0x8e2099c00b0391 0x2c1e3413b8016 0x33e00580ce82cf)) (q (w 0x8aa0aec00b02b9 0x2c047416b8016 0x1860058060811f 0x33202dc00b00b5) (w 0x2c0a540cd8016 0x5d600582268297 0x231a005c00b0425 0xa442a82cb0042))))) (q (q (q (q (w 0x60c0fb401b8036 0x85c10c804b0142 0x32c18582ed016a 0x12e34a83ff02a6) (w 0xbb405781c7054d 0x286343863b020e 0x2c7a065c1ab1015 0x2082065c0cb1236)) (q (w 0x11ac06588011236 0x284343810308da 0x203a050c01b0042 0x214a065c80b1582) (w 0xbe050802f118a 0xbc4008c671059 0x28400d846d08d6 0x286482880a805f))) (q (q (w 0x1160cc8045037d 0x286235894d0141 0x284236846b01f1 0xbe00d8021005e) (w 0x286176810702b5 0x2c42608c81025d 0x51c08381728163 0x2efc27a80070162)) (q (w 0x20d2065cbbf0196 0x32c06c8905122e 0x6c01781210042 0x2840584021931e) (w 0xbc4ec8bbf000e 0x319c0d640a18036 0x2844ec8801177e 0x8600d802f0042)))) (q (q (q (w 0x82017cbbf1071 0x6e4c7801b03ba 0x8600d8e031039 0x16c413880b90021) (w 0x12bc37c86e909a6 0x79c2f1805a8023 0x6ec0d385930ac6 0x1bfc420405b8a52)) (q (w 0x215400d881d00b6 0x2144010882b0052 0x2c60c682a08143 0x2e6014885505da) (w 0x2e43b684df0145 0x21040d3801b103a 0x20ac0508837170e 0x6c40e88510042))) (q (q (w 0xa448a882a8043 0x36d2050c01b103a 0x5bc2d840b981a2 0x12bc1ba80b90b2e) (w 0x20741e180b9893a 0x21443fb88490036 0x8442880a110aa 0x214405088548043)) (q (w 0x6c41068ca88143 0xbe442d8bf501aa 0x452065c6db0dbe 0x8433040f98896) (w 0x282010c0a10c8a 0xd82010c0210596 0x135c456885b05f2 0x61c34580888143)))))))) (q (q (q (q (q (q (q (w 0xbb407580210862 0x263c00d881d182e 0x1a544c782008207 0x84081882b10fe) (w 0x25d2010c2ed026e 0x35a43b64103834e 0x8600d881d0042 0x183c30b8a451b35)) (q (w 0x59403941218e7a 0xc2c0bf8086825f 0x4746ae4147860e 0xa442a415b89b2) (w 0x5160a2881e82df 0x5ce00d8cbd1a8e 0x1d043a589150e85 0x6c69380ba8307))) (q (q (w 0x5ce0b98cbd0042 0x1b41f6834706d5 0x5cc41488231022 0x6c01080070306) (w 0x2454680876a82e7 0x2ec0a6818981a2 0x6460b980210036 0x33ec26f814d0ec1)) (q (w 0x64441488230333 0x84003801b0176 0x2b0440d419182e6 0x6c0a2890b099a) (w 0x20420c8c191028b 0x64441488230332 0x84003801b02e6 0x4ac5d6818282e7)))) (q (q (q (w 0x2ec26686870312 0x51a0c1c0210036 0x8434382ed131a 0x33ec26f876101a2) (w 0x2ec00388231052 0x5cc0c180210036 0x208a0a2c145028f 0x20440d680070dfe)) (q (w 0x6c0a381451052 0x319c3ff41458042 0x6c05d881f14ea 0x1bfc154401b8042) (w 0x6c0048a75000e 0x29d40e740098042 0x514010801b0012 0x6e65680e28013))) (q (q (w 0x203a05dc0bb103d 0x51605d800507ca 0x263c01081dd0011 0x8659582548013) (w 0x3ea0a3c1ff1095 0x133408a836b0082 0xa1c13888bd0346 0x1aac47a83e9127e)) (q (w 0x3240d18d4e8083 0x22dc08786f50082 0x24fc36486cd06c2 0x92c2fd404191ea) (w 0x2e6c35685331896 0x1a7437886d307d2 0x1334051884281f7 0xeba087c00900b2))))) (q (q (q (q (w 0xa14011893f01f6 0x104a07dc2870192 0x1ac4293862508fa 0x11f458a417382f6) (w 0x14c42fd86250496 0x11c62583250a66 0x3ec0318a9906d6 0x3240b988f5127e)) (q (w 0x334414282870046 0xfa4020864d04de 0x174c268867a808f 0x13425280ca81f7) (w 0x11c26684fd021e 0x24fc020864d01f6 0xf9c1ba404787d2 0xa1401186a7075e))) (q (q (w 0x2d4a011c2870192 0x8c0318a990a66 0x134430e8645050a 0xa640f284e7098e) (w 0xfa449f80470baa 0x205402d8812808f 0x11c4548d22809b 0x84366404787d2)) (q (w 0x9c54c4021927e 0xb04010402780d2 0x17541f480470482 0x1ac43778b9a81f7) (w 0x5ce562817b072a 0x5cc1f3853300c9 0x134430e8289004e 0x8414c81e5098e)))) (q (q (q (w 0xfa4120893f021e 0xd82013c14109ce 0x9c322888f03ca 0x90447a80fb0282) (w 0x9e06883e9008e 0x29a456684d50ed5 0x206c439804784da 0x19641f81a7021e)) (q (w 0x46207dc10703e9 0x561448169002a 0x2c6465e81810262 0x19407d876b15ca) (w 0x2314087881b008e 0x9e013883f034e 0x9a023c0a500b5 0x18c1b5402783b6))) (q (q (w 0x131c011405b8696 0x193413789cb070e 0x17344d5807b0082 0x82011c3e900b6) (w 0x1ec4d580230282 0xaa010c3e90b9a 0x18d4572876b0806 0x212011c009003e)) (q (w 0x2b5408c870b01da 0x1b92015c0d1182e 0x38344fd85530a1e 0x1bd416082c706c6) (w 0x34456a802b0232 0x206c01183e107b6 0x84462858f10a6 0x860138a0703b6)))))) (q (q (q (q (q (w 0x604152826d0029 0x30460b874301d6 0x45a011c1a701a2 0x8a013c1a303f6) (w 0x8e01088230042 0x130c0cb89970539 0x2b340838833054e 0x20ca020c5cd05da)) (q (w 0x3ac1ca807d09b6 0x312c68b85f506d6 0x17341f6806d1446 0xf8c03d808280b7) (w 0x138468e86f9167e 0x3b441981a309b6 0x34460b811901d6 0x1043b0805b0b9a))) (q (q (w 0x243ef882506be 0x47c3b0405b9052 0x1f7c37f88110082 0x10402d882c8083) (w 0x263c01080231052 0x8e1a888428043 0x1061a183dd1219 0x4ca02dc0b918e9)) (q (w 0x12dc06284450352 0x13a4075800d0226 0x11a44f0857117ba 0x2cc3fc81ca80cb) (w 0x25bc0d38181026a 0xc844cd88430e9e 0x271c1b5836700be 0x105423480650682)))) (q (q (q (w 0x4d404080b2810b 0x69c0a980570132 0xa4421874f06b2 0x268461984eb001a) (w 0x19460b80eb08c2 0x11a404283d907da 0x82006c021082a 0x60400a40818052)) (q (w 0x345c215874f0c46 0x69c02380d9151a 0x340408843101e 0x56014881e801b) (w 0x8ca006c021001a 0x1f04486892d02e2 0x3240788341127a 0x18244c6811700ca))) (q (q (w 0x12342108071161e 0x19640f84f50842 0x340328971101d 0x1c2a006c0810042) (w 0x30a032c0d10596 0x127450a8bdd0682 0x187413880eb095e 0x134c60b8119118e)) (q (w 0x20621080d10596 0x46408981e90d91 0x11a40404085841a 0x2660238ab28103) (w 0x20632b80810fce 0x69c0c080570395 0x1f6c3c8804c80af 0x9c01c404d8102))))) (q (q (q (q (w 0x32440280471602 0x7b404280d901aa 0x84026865700ca 0x9e0068645133a) (w 0x1340138c2d0fad 0x9e4c78021001a 0x9c01cc58b0485 0x29c102400d801a)) (q (w 0x18c034848d0d5a 0x13d40688c170232 0x50c45540278842 0x1ac0ab83dd07c6) (w 0xa4407404780f6 0x20c6748a40809b 0x1c2c68b85cd0582 0x1c2c0a3811900c6))) (q (q (w 0x11c013804d01b2 0x9e2e6800909ea 0x3c403486c10e1d 0x34460b811901da) (w 0x26b4103828a808f 0x17340a380d100cb 0xd8c03e811880d7 0xf8c30c864b0aa6)) (q (w 0x11c2e6807b03da 0x8400a802700d6 0x192013c00d140e 0xd8c2874047828e) (w 0x83408c836100f6 0x196322899d18a6 0x1f41db80c306d5 0x191424f89111012)))) (q (q (q (w 0x3642e6845b0b3a 0x1ab408b406b8192 0x1ec287834b06c6 0x1ac25e82c306c2) (w 0x314c03280d50192 0x47c322899d1222 0x8427a8027140e 0x1734023400d801a)) (q (w 0x6bc4c7800c804f 0xafc07b874e801b 0x9ec08a828700da 0x7cc15080eb04da) (w 0x111c01181a705da 0x2400680590002 0x1af46fe869e808f 0x11e4c6804680cb))) (q (q (w 0x55c33e814106c1 0x9c3108619050e 0x11c2e689bd0c6e 0x3401084f5017e) (w 0x68c07c40278012 0x9c437c80cb0022 0x232456182870b46 0xb2c1e18005118e)) (q (w 0x1f9c008c2d70142 0x5fc0974047841a 0xbb4150830304f6 0x264106801080d7) (w 0x22008c657008e 0xafc03540018002 0x20ec56d81a702a2 0x632b80010022))))))) (q (q (q (q (q (q (w 0xe40208b0f00b5 0x143c1b040018002 0x78c1068c5305ae 0x44de8001068e) (w 0x3440068021004e 0x36049851a8003 0x32008c0c10e8d 0xa4429400d821a)) (q (w 0x15a013c0010042 0x16c4405874b02d2 0x9c41f8c670182 0x9e4c780010042) (w 0x544176808b00d5 0x69c05184df0ed6 0x9c40d80d1107e 0x1be2023c0210002))) (q (q (w 0xbe426e844b05a6 0x3bc03286c90142 0x147c106803b022a 0x240f8885300e2) (w 0x11c06887f3108a 0x9e00080271036 0xa442982b703f9 0x1dfc2ec813c8077)) (q (w 0x18c03482cb182e 0xb5c01d876b0232 0xa442988450fe6 0x4010881b01a2) (w 0x143c4474021804e 0xb4c16b89fb113a 0x8341a38091179e 0x214c023c0d10077)))) (q (q (q (w 0x21143f9802103e2 0x600480270002 0x24400801f0ffd 0xac16382e8803f) (w 0xf84248812d043e 0x2b940288b1901ea 0x61c34580af0eca 0x8641188430fce)) (q (w 0x6412c862f006d 0x70c0c381e1039a 0x40108019834e 0x78402f897e8043) (w 0x8c0d380010386 0x210a010c0090042 0x6400040278052 0x8400a8021004e))) (q (q (w 0x40c0114021835e 0x1d3a015c009088e 0x1460c3804b0182 0x70c02c802b105a) (w 0x8400084470046 0x1c92010c98f0012 0x6440840238362 0x8400088c51046)) (q (w 0x2bac69781be8057 0x263c01540578c8a 0x42f581228057 0x64025801080b3) (w 0xac0008059030e 0x137c0114019931e 0x53c42d402381e6 0xb5c1068361111e))))) (q (q (q (q (w 0x1d9426680a28057 0x69c05840598ec2 0x16e17685c11046 0x17e2c6878d1049) (w 0x16c015c0d10055 0x16602f85eb00b2 0x8e65383150045 0x6401180590041)) (q (w 0x16c202cc0010bd6 0x70c0d381cd02d2 0x1640c3804b0022 0xaa008c0010042) (w 0xe403880570046 0x17ac00c80210022 0x25cc38540118002 0x1fec3a782ed029a))) (q (q (w 0x3440c38d17006a 0x30409587408033 0x6600c881f0d16 0x2d433e85bb14dd) (w 0xb0404489fb05be 0x1c2c07582bf058e 0x34460b8b2b15aa 0x643b787590d16)) (q (w 0x660088001030e 0x1a2c3b08187015d 0x400c882d1022 0x860d188468033) (w 0x3ac011c0b50111 0x1a2c0c380d10226 0x458c8491065a 0x34401081188057)))) (q (q (q (w 0x1fec26a8c1701da 0x8a010c1af0056 0x305c0aa80eb044a 0x105406b8187026e) (w 0xa9402e808c8057 0x16ec196889b016e 0x3ac044802305ee 0x11dc00f80d90226)) (q (w 0x1a2c0c380d70056 0x4dc010882d1022 0x153400086350032 0x14200cc0090022) (w 0x6600c80010052 0x634566401f918a 0x1764171888e8043 0x8c16b80848047))) (q (q (w 0x843b080d10057 0x6bc00f88110fbe 0x4a00fc0190022 0x107c2cd833307f2) (w 0x1c142eb84e308f2 0xd84366888f10b6 0x4e0d784f50c8a 0x223c180862109a5)) (q (w 0x83434a80130bb2 0xc4c124401385ae 0x1b2403186bd0056 0xb5c00980230232) (w 0x3440d78187041a 0x640088001003e 0x187c22c81188027 0x20b200cc34711a6)))))) (q (q (q (q (q (w 0x1bc028401f8a7a 0x64010c01f009a 0xd1c0f180050076 0x175c24240198012) (w 0x30d426682210fea 0x8e5e7834703c6 0x8c02380210011 0xd1c0f180050032)) (q (w 0x8a416b8ce88033 0x306462f8557041a 0x6400183170152 0x4009834703c6) (w 0x3444c680090022 0x40413e88e88003 0x2601488388007 0x2002008c0151021))) (q (q (w 0x1bc0264013809a 0x461af8011000a 0x2c9a00cc1231021 0x1662010c11b0b52) (w 0x32011c4dd17e6 0x26341a38117004a 0x2c5a006c0711126 0x9613a80610866)) (q (w 0x4fa015c001103e 0xae0158001088e 0x75421980df007d 0xd60008275047a) (w 0xac01cc1050751 0x2d34039403b8002 0x19d431384070316 0x3fc5b08a3f1136)))) (q (q (q (w 0x42d9868b02ce 0x2634062839e808f 0xae01d802b0002 0x332012c0010049) (w 0x11c00083a9031e 0x401c4025804a 0x2634062853e8073 0x4843138629080e)) (q (w 0x59c016822d1136 0x407f85b30d16 0x20ac23a80391c06 0xac42a881d0052) (w 0x5240d6402b804a 0xb6012802b0176 0x36c05e82350015 0x41413a80ad03aa))) (q (q (w 0x2f9c15e8001033a 0xb40158025033a 0x6cc3b5400b8002 0x13340388cfb157e) (w 0x1c26689c50002 0xb44178808e8073 0x1d8413a84330996 0x20a44118cfb09be)) (q (w 0x1c0058be70072 0xac65680250176 0x56a005c001005a 0xa4a012c40f093a) (w 0xae000827901be 0x5841c8811b1aad 0xb632288fb0412 0xb201cc5a302c5))))) (q (q (q (q (w 0x1c412384fb098e 0x12744708360805b 0x47c22d88090b4a 0x191462985cd1396) (w 0x93c4c6403b8072 0xe402085a0808f 0x4e4067804e8083 0x34b2027c1a5039a)) (q (w 0x47c629875f05be 0x205440d8ac10fb6 0x2b4027819f001e 0x414015803f034a) (w 0x2c01a82750866 0x4943b540358002 0x4943b240519a02 0xd40288d010dfe))) (q (q (w 0x3c0d281d5018a 0xfc027819f0016 0x2b413a84330056 0xfa015c001020a) (w 0xb201ac4330212 0xb6587852d0952 0xc4001803511d1 0x25a01ac00104ea)) (q (w 0x1a9c4d888e1058a 0x3c406382450d92 0x45c033874103f6 0x5ac0a9875f131a) (w 0x11432282470222 0xb401a88151022 0x1c4007800b0bd6 0xb2027c001161e)))) (q (q (q (w 0x11401d402d9582 0xd440a881b048e 0x1c4587804f005a 0xac007800b035e) (w 0xb8425a402d8002 0x1914547802503da 0x256426240258072 0x12a448580471656)) (q (w 0xac0168b0f0cae 0x3441140358016 0x14b4210800f161e 0x343b2403b8002) (w 0x24240008b0f02d6 0x1c42968421001e 0x20fa01dc0010076 0x1084296803b001a))) (q (q (w 0x360008b0f001e 0x12744708aad0141 0x2c3c37f883b0082 0xb40078035001a) (w 0x2e000800b0056 0xa4a006c001051d 0x416a402b8002 0xd60008296805b)) (q (w 0x38201dc00101bd 0x413a40418002 0x11e00080fe808b 0x1d2027c00105a1) (w 0x41b840518002 0x166000807880af 0xe7a02dc0010725 0x41d4405d8002))))))))) (q (q (q (q (q (q (q (w 0x18600083ba80bf 0x652031c00101cd 0x409440658002 0x1ae00083ce80d3) (w 0xf5a037c00107a9 0x408840738002 0x1e6000843a80eb 0x3a03dc0010275)) (q (w 0x40ae400f8002 0x206000845280fb 0x2aa041c001027d 0x401840858002) (w 0x22600083c88063 0x5aa045c001013d 0x406e408d8002 0x24e0008184811f))) (q (q (w 0x2b204bc00102f9 0x410740998002 0x28600081c4813f 0x8f2051c0010295) (w 0x40ba40a58002 0x29e0d688548003 0x126c205811d0905 0x2032054c64b09b6)) (q (w 0x276442040ab93b2 0x244424f8052815b 0x262029c5cd0c8a 0x2be4a680998002) (w 0x42401f897900b5 0xc4001804f01d6 0x11400587ff00f6 0x26f43ae4031815e)))) (q (q (q (w 0x111c00782ab000a 0x200202dc0310016 0x16c405808d0b1e 0xc4007800b100a) (w 0x191424f85a080b7 0x5dc26684dd0026 0x201402d85cd19f6 0x26400788070fae)) (q (w 0xc400280310016 0x1e4034803e8017 0xec020803e801f 0x104049802a8063) (w 0x59404b81ca8057 0x61c34583048077 0x24c01a405b808e 0x294000800e80f7))) (q (q (w 0x10403d4099808a 0x1a44e0407b807e 0x11c022805d013e 0x2c604c880f015f) (w 0x25c0498003007d 0x2243ae4003814a 0x24e058809906b6 0x200203cc07900f5)) (q (w 0x1ba03dc0930132 0x45c049c0c501d6 0x1ec04bc071131a 0x1d8c019876e80f7) (w 0x10840b68b190016 0x1ec0448421015e 0x17c601882c8067 0x1ec01988210006))))) (q (q (q (q (w 0x2c03240338016 0x91c57b8af2814b 0x20b4035c07100d6 0x2c41088250fbe) (w 0x5a40628882815f 0x1d84057805f00ba 0xcc05288210112 0x1152019c00b00f6)) (q (w 0x1d0449482bf029a 0x61c65d890b118e 0x2c25480651036 0x205c40987db0f22) (w 0x23d43af405f8016 0x69402d81251036 0x11c04f8079016a 0x2c032805f103e))) (q (q (w 0x1ec02f852080f7 0x1d0202fc0331022 0x24a406983ef01ee 0x206c04a80e50946) (w 0x27c03480b500b6 0x1ffc02f804700ba 0x2044032804500f6 0xc2019c00b0066)) (q (w 0x64a023c2a5034a 0x6d44b4405b8416 0x68417982a680bf 0x1ee0d28d2c80cb) (w 0x6840d2808700f1 0x20e0418854810f 0x26ea04ac23710a1 0x25404180850922)))) (q (q (q (w 0xcc22e8033088e 0x21c04f807c814b 0x172043c1dd10a6 0xbc02ec085086e) (w 0x210a017c00b1072 0x17402284cd143e 0xbe01780070a22 0x21c017805f10a5)) (q (w 0x111c0a2800b000e 0xcc22e8033014a 0xbc48a8032805f 0x1760628060805f) (w 0x1cc28884370109 0x7c415882d1052 0x149431b802f0066 0x7c41580071046))) (q (q (w 0x2c01780331042 0x114023806e803f 0x26f463e8822808f 0x4943b084df01e6) (w 0xcc015803f034a 0x12202fc045005e 0x1f7c3808525186a 0xbc4108033104a)) (q (w 0x14400740498016 0x208c030cb911ad6 0x10643b082ed0092 0x17c03882471212) (w 0x111c022847500c6 0xbc410801f0066 0xbb4150401f8016 0x26f45368761032e)))))) (q (q (q (q (q (w 0x114019802f1042 0x7c00388230016 0xbc019822f005e 0x312c0498118803f) (w 0x1d40a9874500da 0xbe005801f106a 0x13d400980970131 0x2c1401a4013803e)) (q (w 0xc0258001024e 0xe00f81870132 0xc842828b591259 0x31407589af087e) (w 0x11a400b898d022e 0x122200bc071082a 0x1fc353804f003a 0x19c06380f101d6))) (q (q (w 0x1d744c681170e7e 0x5c03a808902a6 0xc58780710d2a 0xbc0d7801f0026) (w 0x12c437874e8007 0xfc2009c1870052 0x3a40af891b0936 0xc9c0388aef00ee)) (q (w 0x7c27a8013181a 0x300c001802f035e 0x13d400c8003005e 0x300c4054003803e) (w 0xa4429802f0132 0x11a40504013803e 0x46440580c5082a 0x1dac009807100d6)))) (q (q (q (w 0x214c32280450112 0x206c3f988450052 0xe017801f0006 0x111c27a80110105) (w 0xa342ef83748023 0xc22c8347179e 0x1d62009c02f0a4a 0x1d9a00bc315194e)) (q (w 0x4a00cc58d1996 0x5c32280210122 0x4e001802f0032 0x1544d882f90085) (w 0x5e00184df1996 0x16e200ec6950145 0x5e65380170c3e 0x7a00ec01d003d))) (q (q (w 0x8600180118022 0x872019c5a902c5 0xba021c5250b72 0x263200bc003002e) (w 0x1d9404e805100ba 0x2340228013002e 0x4e00e8021003e 0x1640a989270e99)) (q (w 0x7c3b680f30d2a 0x234009801d0006 0x140014013803e 0x7c00981d701c6) (w 0x4e0058003088e 0x124401e803103bd 0x23842c486a70382 0x10c1ba82c508fe))))) (q (q (q (q (w 0x30d4146836906d6 0xd1c22c8091179e 0xc01984210a4a 0x26f400b401d805e) (w 0x18441f40178006 0x1dac02282ed003a 0x254002880b002e 0x4c42287f30006)) (q (w 0x7653a801e802f 0xc00981cf002e 0x4e601875c8007 0xea004c00b0011) (w 0x8fc000807d00ae 0x5e00185eb0102 0x9c010ca050005 0x2400b8197034e))) (q (q (w 0x13200bc01f002a 0x424016800f182a 0x65c040807d01d6 0x2400a80450042) (w 0x25340264009803e 0x27401b8051001e 0x5c00480291086 0x2600f8015008a)) (q (w 0x5600589d9106d 0x4f200bcc030155 0x238460a88fb02b2 0x26440184ad0152) (w 0x2243b180030fc6 0x10405940218016 0x11a403180a1105e 0x13d4401811f082a)))) (q (q (q (w 0x17ac3f180450c8a 0x7c04487630006 0x164a013c00b0012 0xd40478169123e) (w 0x7440388119018a 0x14c417809d00a2 0x2243b18021004e 0x11400185eb0fc6)) (q (w 0x2c0048635035e 0x167460e87908043 0x6bc00180090042 0x1054234809a8043) (w 0x9c04580aa804f 0x244426186630922 0x244ec80150006 0x5a013c021003e))) (q (q (w 0x27401b8051001e 0x8400a8027015a 0x56004801f008a 0x204c40b87db0f21) (w 0x2c0048003002a 0x2431a80108013 0x19f40a888fe8023 0x7c2c68019156e)) (q (w 0x2400886450006 0x5646482bf0f22 0xfc02880fd00c9 0x1d8c176807b00f2) (w 0x200c0158023004a 0x1400187e31062 0x2c02280110012 0x167460e8014802f))))))) (q (q (q (q (w 0x440018017002b 0x3402d8454802f 0x36005804500d2 0xafc463849d0b41) (w 0x943b18151001a 0x7c41880230072 0x4432b80091566 0x540058003002e)) (q (w 0x2032008c0110006 0x2984402401594c2 0x440b7801e802f 0x20dc5c380088033) (w 0x8600580110006 0x5e416f8a8f0ed9 0x21040d380470542 0x114004802b0042))) (q (q (w 0x62011c0190022 0x203441b80030116 0x8e00580110046 0x1440078bdf1ad5) (w 0x2400c8045013a 0x3e00880211082 0x21fc04e80510019 0x8c022801f09ea)) (q (w 0x3c3b680211082 0x19142ce80150022 0x4400188370032 0x6c053400d8016) (w 0x111c00f84f5000a 0x2c00680110012 0x200c5258762800b 0x32007c00b0012)))) (q (q (w 0x26f40044011803a 0x44009800e8013 0x2400b4013800a 0x44007859d0026) (w 0x14322800d000e 0xbb46ac40058006 0x3400f86930002 0x1a4c0854001800a)) (q (w 0x1c00185eb003e 0x58001001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u127 := (R u63 Z3211 63)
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
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R Z2058 u100 100),Z2897⟩,⟨Z286,Z1288,(R u37 Z2287 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u91 Z554 91),(R u96 Z1647 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3689⟩,⟨Z921,(R u101 Z1895 101),(R Z2696 u100 100),Z3995⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),Z2117,(R u57 Z2927 57)⟩,⟨Z403,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2341,Z3322⟩,⟨Z657,Z1712,Z2487,Z3818⟩,⟨(R u91 Z967 91),(R u101 Z1934 101),Z2766,Z4013⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R Z2167 u122 122),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u65 Z449 65),(R u14 Z1506 14),(R Z2379 u78 78),Z3505⟩,⟨Z759,Z1765,Z2586,Z3908⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z2798,Z4037⟩⟩,⟨⟨(R u12 Z149 12),Z1224,(R Z2219 u123 123),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z505,(R u63 Z1569 63),(R u63 Z2402 63),Z3611⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),(R Z2641 u123 123),Z3972⟩,⟨(R u21 Z1052 21),(R u36 Z2022 36),Z2842,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u57 Z2067 57),Z2903⟩,⟨Z331,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3304⟩,⟨(R u91 Z558 91),(R u96 Z1656 96),Z2468,Z3754⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),Z2700,Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4137,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),(R (R u91 Z1393 91) u123 123),(R u14 Z2345 14),Z3328⟩,⟨(R (R Z666 u69 69) u78 78),(R u36 Z1727 36),(R u121 Z2516 121),Z3824⟩,⟨Z972,(R u101 Z1939 101),Z2770,Z4021⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,Z2181,(R u57 Z3112 57)⟩,⟨(R u12 Z462 12),Z1518,Z2386,Z3521⟩,⟨Z775,(R u36 Z1774 36),(R Z2592 u122 122),Z3913⟩,⟨Z1028,(R u101 Z1987 101),Z2804,Z4042⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u96 Z1228 96),Z2250,Z3194⟩,⟨(R (R Z511 u76 76) u78 78),(R u96 Z1582 96),Z2413,Z3635⟩,⟨Z883,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2646 u123 123),Z3976⟩,⟨(R u85 Z1061 85),(R u36 Z2028 36),(R Z2858 u127 127),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z2908⟩,⟨Z343,(R (R Z1337 u92 92) u122 122),Z2329,(R u96 Z3308 96)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2474,Z3765⟩,⟨Z930,(R u37 Z1908 37),(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),Z2144,(R u121 Z2944 121)⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),Z2356,Z3488⟩,⟨(R u14 Z690 14),Z1755,Z2551,Z3868⟩,⟨(R u91 Z982 91),Z1958,Z2778,Z4026⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4162,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u96 Z1530 96),(R u63 Z2390 63),Z3545⟩,⟨(R u96 Z813 96),Z1791,Z2613,Z3961⟩,⟨(R Z1039 u92 92),(R u101 Z1997 101),Z2813,Z4046⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u57 Z1245 57),(R (R Z2271 u76 76) u100 100),(R Z3207 u122 122)⟩,⟨(R u12 Z517 12),(R u91 Z1591 91),Z2426,Z3644⟩,⟨Z898,(R u37 Z1880 37),Z2678,Z3981⟩,⟨(R u85 Z1066 85),Z2035,Z2869,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4128,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨(R Z352 u69 69),(R u91 Z1378 91),Z2335,Z3317⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2483,Z3811⟩,⟨Z943,(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2158,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z441 65),(R u85 Z1482 85),Z2367,Z3496⟩,⟨Z736,(R Z1759 u100 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3900⟩,⟨Z1001,(R u37 Z1969 37),Z2793,Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z1220,Z2203,Z3166⟩,⟨(R u12 Z475 12),(R u96 Z1541 96),Z2395,Z3559⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3967⟩,⟨(R u21 Z1045 21),Z2011,(R u63 Z2824 63),Z4082⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1271 121),Z2276,(R u63 Z3231 63)⟩,⟨Z530,(R u96 Z1640 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z904,(R u101 Z1890 101),Z2686,Z3989⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2051,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1081 21),(R Z2059 u100 100),Z2898⟩,⟨Z292,Z1293,(R Z2299 u173 173),Z3301⟩,⟨(R u91 Z555 91),(R u96 (R Z1653 u92 92) 96),Z2464,Z3697⟩,⟨Z922,(R u101 Z1896 101),(R Z2697 u100 100),Z3996⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),Z2124,(R u57 Z2928 57)⟩,⟨Z404,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u14 Z2342 14),Z3323⟩,⟨Z660,(R u36 Z1723 36),Z2488,Z3820⟩,⟨Z969,(R u101 Z1936 101),Z2767,Z4014⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4152,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1189,(R Z2168 u122 122),Z3105⟩,⟨Z455,Z1507,Z2382,Z3506⟩,⟨Z771,(R u36 Z1770 36),(R Z2588 u122 122),Z3909⟩,⟨Z1016,(R Z1983 u167 167),Z2799,Z4039⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u96 Z1225 96),(R Z2220 u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z506 u76 76) u78 78),(R u63 Z1573 63),Z2404,Z3612⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),(R Z2642 u123 123),Z3973⟩,⟨(R u21 Z1057 21),(R u36 Z2023 36),Z2851,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R u57 Z2070 57),Z2904⟩,⟨Z332,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2313 101),(R u96 Z3305 96)⟩,⟨(R Z560 u76 76),(R u96 (R Z1657 u92 92) 96),Z2470,Z3755⟩,⟨Z927,Z1905,(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R u1 Z414 1),Z1447,Z2346,Z3425⟩,⟨(R (R Z668 u69 69) u78 78),(R u36 Z1728 36),Z2537,Z3825⟩,⟨(R u91 Z979 91),(R u101 Z1940 101),Z2771,Z4023⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4157,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1203 u32 32),Z2188,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u12 Z463 12),(R u14 Z1519 14),Z2387,Z3522⟩,⟨Z776,(R u36 Z1775 36),(R Z2593 u122 122),Z3914⟩,⟨(R Z1036 u92 92),(R u101 Z1988 101),Z2806,Z4043⟩⟩,⟨⟨(R u12 Z158 12),Z1231,Z2252,Z3204⟩,⟨Z512,(R u96 (R u91 Z1584 91) 96),Z2415,Z3639⟩,⟨Z894,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2674,Z3977⟩,⟨(R u85 Z1062 85),(R u36 Z2029 36),Z2859,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),Z2086,Z2909⟩,⟨Z345,(R (R Z1338 u92 92) u122 122),Z2330,(R u96 Z3309 96)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2476,Z3773⟩,⟨Z932,(R u37 Z1910 37),(R u101 (R u85 Z2736 85) 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2152,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2358,Z3491⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1756,Z2560,Z3897⟩,⟨Z985,(R u37 Z1959 37),Z2790,Z4027⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1216 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1533,Z2391,Z3546⟩,⟨(R u96 Z823 96),Z1808,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3962⟩,⟨(R Z1040 u92 92),(R u101 Z1998 101),(R u63 Z2814 63),Z4047⟩⟩,⟨⟨Z173,(R Z1256 u27 27),(R (R Z2273 u76 76) u100 100),(R Z3209 u122 122)⟩,⟨(R u12 Z519 12),(R u91 Z1596 91),(R Z2432 u127 127),Z3645⟩,⟨Z899,(R u37 Z1885 37),Z2680,Z3982⟩,⟨(R u85 Z1068 85),Z2045,Z2875,Z4095⟩⟩⟩,⟨⟨⟨⟨Z35,Z4129,Z35,Z35⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨(R (R Z375 u16 16) u136 136),(R u91 Z1379 91),(R u14 Z2336 14),Z3318⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),Z2484,Z3813⟩,⟨Z946,(R Z1931 u166 166),Z2753,Z4009⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,(R u85 Z1169 85),Z2161,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),Z2369,Z3500⟩,⟨Z737,(R Z1760 u100 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2794,Z4031⟩⟩,⟨⟨(R u65 Z129 65),Z1221,Z2205,Z3178⟩,⟨(R u14 Z476 14),Z1544,(R u63 Z2398 63),Z3560⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),Z2630,Z3968⟩,⟨(R u21 Z1046 21),(R u36 Z2016 36),Z2829,Z4083⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u121 (R u91 Z1274 91) 121),(R u37 Z2278 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z538 u27 27),(R u96 Z1641 96),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3666⟩,⟨Z906,(R u101 Z1891 101),Z2688,Z3990⟩,⟨Z1076,Z2052,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R Z2060 u100 100),Z2900⟩,⟨(R (R Z297 u69 69) u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3302⟩,⟨Z556,(R u96 (R Z1654 u92 92) 96),Z2465,Z3701⟩,⟨Z923,(R u101 Z1898 101),(R Z2698 u100 100),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z405,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2343,Z3325⟩,⟨Z663,(R u36 Z1724 36),(R u57 Z2490 57),Z3821⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),Z2768,Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4154,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R Z2169 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z459,(R u14 Z1510 14),Z2383,Z3517⟩,⟨Z773,(R u36 Z1771 36),(R Z2589 u122 122),Z3910⟩,⟨Z1019,(R u101 Z1985 101),Z2802,Z4040⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1226 96),(R Z2221 u123 123),Z3192⟩,⟨(R (R Z507 u76 76) u78 78),(R (R Z1574 u27 27) u32 32),Z2409,Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R Z2644 u123 123),Z3974⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2024 36),(R Z2854 u127 127),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u57 Z2074 57),Z2906⟩,⟨Z334,Z1331,(R u101 Z2316 101),(R u96 Z3306 96)⟩,⟨(R u12 Z567 12),(R u96 (R Z1658 u92 92) 96),Z2471,Z3756⟩,⟨Z928,(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R (R Z2142 u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),(R u14 Z2348 14),Z3427⟩,⟨(R (R Z669 u69 69) u78 78),Z1729,Z2541,Z3854⟩,⟨(R u91 Z980 91),(R u101 Z1941 101),Z2776,Z4024⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4158,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1206 u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u14 Z465 14),(R u14 Z1520 14),(R u63 Z2388 63),Z3524⟩,⟨(R u96 Z811 96),Z1782,Z2594,Z3915⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),(R u63 Z2811 63),Z4044⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1235,Z2255,(R Z3205 u122 122)⟩,⟨(R u12 Z513 12),(R u96 (R u91 Z1585 91) 96),Z2417,Z3641⟩,⟨Z896,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2675,Z3978⟩,⟨(R u85 Z1064 85),(R u36 Z2030 36),Z2862,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z2910⟩,⟨Z346,(R Z1339 u122 122),Z2332,(R u96 Z3310 96)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2480,Z3774⟩,⟨Z934,(R u37 Z1911 37),(R u101 (R u85 Z2742 85) 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2154,Z3052⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2361,Z3493⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1757,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3898⟩,⟨Z989,(R u37 Z1960 37),Z2791,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1217 96),Z2198,(R Z3155 u127 127)⟩,⟨(R u12 Z473 12),(R u96 Z1537 96),(R u63 Z2392 63),Z3551⟩,⟨(R (R Z825 u76 76) u78 78),Z1809,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3963⟩,⟨(R Z1041 u92 92),(R u101 Z2000 101),(R u63 Z2815 63),Z4048⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1265 91) 121),(R (R Z2274 u76 76) u100 100),(R Z3210 u122 122)⟩,⟨(R u12 Z521 12),(R u96 Z1634 96),Z2435,Z3661⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z2682,Z3983⟩,⟨(R u85 Z1069 85),Z2046,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨Z401,(R u91 Z1381 91),(R u14 Z2339 14),Z3319⟩,⟨(R u14 Z622 14),(R u101 (R u65 Z1703 65) 101),Z2485,Z3816⟩,⟨(R Z957 u27 27),(R u101 Z1932 101),Z2764,Z4010⟩⟩,⟨⟨⟨Z88,Z4149,Z88,Z88⟩,(R u85 Z1170 85),(R Z2164 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u65 Z446 65),Z1496,Z2372,Z3501⟩,⟨Z743,(R Z1761 u100 100),Z2579,Z3905⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z2796,Z4032⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1222 96),Z2211,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z478 14),(R Z1551 u78 78),(R u63 Z2399 63),Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),Z2636,Z3970⟩,⟨(R u21 Z1048 21),(R u36 Z2017 36),Z2838,Z4084⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u121 (R u91 Z1277 91) 121),(R u37 Z2281 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u91 Z550 91),(R u96 Z1642 96),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3668⟩,⟨Z908,(R u101 Z1892 101),Z2691,Z3991⟩,⟨(R u21 Z1077 21),Z2053,Z2889,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2064,Z2901⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2307 101),(R u96 Z3303 96)⟩,⟨(R u91 Z557 91),(R u96 (R Z1655 u92 92) 96),Z2466,Z3752⟩,⟨Z924,(R u101 Z1901 101),(R Z2699 u100 100),Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z406,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u14 Z2344 14),Z3327⟩,⟨(R (R Z665 u69 69) u78 78),(R u36 Z1726 36),Z2511,Z3823⟩,⟨(R u91 Z971 91),(R u101 Z1938 101),Z2769,Z4020⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,Z2170,(R u57 Z3111 57)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1517 14),(R u63 Z2385 63),Z3519⟩,⟨Z774,(R u36 Z1773 36),(R Z2591 u122 122),Z3911⟩,⟨Z1022,(R u101 Z1986 101),Z2803,Z4041⟩⟩,⟨⟨(R u12 Z155 12),Z1227,(R Z2222 u123 123),Z3193⟩,⟨(R (R Z508 u76 76) u78 78),(R u96 (R u91 Z1580 91) 96),Z2412,Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2645 u123 123),Z3975⟩,⟨(R u85 Z1060 85),Z2025,(R Z2856 u127 127),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z2907⟩,⟨Z335,(R (R Z1336 u92 92) u122 122),Z2325,Z3307⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1659,Z2472,Z3757⟩,⟨Z929,(R u37 Z1907 37),(R u37 (R u21 Z2719 21) 37),Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),(R u14 Z2349 14),Z3430⟩,⟨(R u14 Z689 14),Z1737,Z2547,Z3866⟩,⟨Z981,Z1957,Z2777,Z4025⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4159,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1527 96),Z2389,Z3525⟩,⟨Z812,Z1785,Z2606,Z3916⟩,⟨Z1038,(R u101 Z1996 101),Z2812,Z4045⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1242 57),Z2261,(R Z3206 u122 122)⟩,⟨(R u12 Z516 12),(R u96 Z1587 96),Z2421,Z3642⟩,⟨Z897,(R u37 Z1875 37),Z2677,Z3979⟩,⟨(R u85 Z1065 85),Z2031,Z2863,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u121 Z2096 121),Z2911⟩,⟨(R Z349 u69 69),(R (R Z1340 u92 92) u122 122),(R u14 Z2333 14),(R Z3311 u127 127)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2482,Z3810⟩,⟨Z936,(R u37 Z1912 37),(R u101 (R u85 Z2745 85) 101),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4145,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2156,Z3095⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),Z2366,Z3495⟩,⟨Z724,Z1758,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3899⟩,⟨Z990,(R u37 Z1961 37),Z2792,Z4029⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1219 96),Z2201,Z3158⟩,⟨(R u12 Z474 12),(R u96 Z1539 96),(R u63 Z2394 63),Z3557⟩,⟨Z830,Z1810,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3964⟩,⟨(R u21 Z1044 21),Z2009,(R u63 Z2823 63),Z4081⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u121 Z1268 121),(R (R Z2275 u76 76) u100 100),(R u63 Z3226 63)⟩,⟨Z525,(R u96 Z1635 96),Z2437,Z3663⟩,⟨Z903,(R u101 Z1889 101),Z2684,Z3984⟩,⟨(R u85 Z1073 85),Z2047,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,Z2112,(R u57 Z2926 57)⟩,⟨Z402,(R u91 Z1384 91),Z2340,Z3321⟩,⟨Z656,(R u101 (R u65 Z1704 65) 101),Z2486,Z3817⟩,⟨(R Z962 u27 27),(R u101 Z1933 101),Z2765,Z4012⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4150,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R Z2166 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u65 Z447 65),Z1500,(R Z2377 u78 78),Z3503⟩,⟨Z751,(R Z1762 u100 100),Z2583,Z3907⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z2797,Z4036⟩⟩,⟨⟨Z141,(R u96 Z1223 96),(R Z2217 u123 123),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,Z1553,(R u63 Z2401 63),Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1819 36),Z2639,Z3971⟩,⟨(R u21 Z1049 21),Z2019,Z2839,Z4085⟩⟩,⟨⟨(R u14 Z262 14),(R u121 Z1280 121),(R u37 Z2284 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z551,(R u96 Z1646 96),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3670⟩,⟨Z920,(R u101 Z1894 101),(R Z2694 u100 100),Z3992⟩,⟨(R u21 Z1078 21),Z2057,Z2894,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
