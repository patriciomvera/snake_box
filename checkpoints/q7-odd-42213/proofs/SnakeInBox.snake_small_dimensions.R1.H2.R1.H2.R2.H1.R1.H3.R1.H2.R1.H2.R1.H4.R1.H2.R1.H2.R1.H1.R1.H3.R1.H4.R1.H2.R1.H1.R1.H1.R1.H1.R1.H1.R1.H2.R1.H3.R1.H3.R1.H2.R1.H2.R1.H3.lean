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
private def s2508838 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564861) (lf 132506789404901) (lf 3359103)) (node (lf 12013756563) (lf 7315497029) (lf 9445818463007429755056) (lf 14228676692)) (node (lf 417827) (lf 1531274456545771540) (lf 3277079) (lf 417827)) (node (lf 11879702695) (lf 6510338127) (lf 3473749) (lf 11879702695))) (node (node (lf 4630814725) (lf 5704884293) (lf 62129722662957) (lf 10940039198)) (node (lf 14228299922) (lf 5302181903) (lf 3080313) (lf 14227955796)) (node (lf 88255274414894044026257412) (lf 122610110881943) (lf 3408169) (lf 88255274414894044026257412)) (node (lf 16174686383) (lf 122609976598687) (lf 3440993) (lf 16174686383))) (node (node (lf 2751537159) (lf 56630687883271) (lf 130307497500845) (lf 15302156388)) (node (lf 14429708439) (lf 5436465169) (lf 1711436586065690684) (lf 131956697071716)) (node (lf 1333091880732491784) (lf 14967087323) (lf 3522869) (lf 1333091880732491784)) (node (lf 1466535) (lf 9445746397716005191840) (lf 3178861) (lf 1466535))) (node (node (lf 112161729937549) (lf 876635) (lf 1974385) (lf 16107044904)) (node (lf 1279072875734843412) (lf 1080987069898670284) (lf 17249050849) (lf 1279072875734843412)) (node (lf 7315365933) (lf 8389369941) (lf 3424585) (lf 7315365933)) (node (lf 68723570810925) (lf 1062977070778040484) (lf 3375481) (lf 68723570810925)))) (node (node (node (lf 1335429) (lf 1450145) (lf 1925227) (lf 86871082516496)) (node (lf 3556941843) (lf 15906513101) (lf 811091) (lf 15033983072)) (node (lf 1466531) (lf 990910679573217476) (lf 3473689) (lf 1466531)) (node (lf 16040452263) (lf 52232909938719) (lf 3408215) (lf 16040452263))) (node (node (lf 10000375941) (lf 6778560517) (lf 68726792429645) (lf 123155906297886)) (node (lf 5838659603) (lf 14966989007) (lf 3080313) (lf 125358687682646)) (node (lf 25841275035655) (lf 972895731106496662) (lf 3195179) (lf 25841275035655)) (node (lf 1080961229026328720) (lf 1585320401457348688) (lf 3309923) (lf 1080961229026328720))) (node (node (lf 73733) (lf 127008023044231) (lf 7584211047) (lf 983075)) (node (lf 153933104447496) (lf 5436448785) (lf 1153060609606910172) (lf 131956831289446)) (node (lf 1433773) (lf 9224371956933029675162) (lf 3326271) (lf 1433773)) (node (lf 1531963) (lf 1859683) (lf 3244399) (lf 1531963))) (node (node (lf 96217938911367) (lf 1925325) (lf 62129722499121) (lf 1597492)) (node (lf 52231030431767) (lf 6107603027) (lf 3227907) (lf 52231030431767)) (node (lf 11611185293) (lf 139103053766869) (lf 3162443) (lf 11611185293)) (node (lf 16980091053) (lf 1892455) (lf 3473785) (lf 16980091053)))) (node (node (node (lf 1597575) (lf 581699) (lf 1007723) (lf 13087408144)) (node (lf 434197) (lf 15906480269) (lf 2056419) (lf 15436636262)) (node (lf 55528357437477) (lf 990910679573102740) (lf 3490077) (lf 55528357437477)) (node (lf 1450033) (lf 6375989279) (lf 3359067) (lf 1450033))) (node (node (lf 13221798021) (lf 117111747289221) (lf 110016824868412175078228012) (lf 10604183582)) (node (lf 47830836371475) (lf 13893165199) (lf 8389615675) (lf 126458870415456)) (node (lf 10847144907794593103878) (lf 14564376788) (lf 3326251) (lf 10847144907794593103878)) (node (lf 11289668610479358230546) (lf 193520556802128) (lf 3457381) (lf 11289668610479358230546))) (node (node (lf 335881) (lf 4765294601) (lf 7449927727) (lf 1597480)) (node (lf 18790645768) (lf 7583965201) (lf 1153060608667254972) (lf 983147)) (node (lf 1532067) (lf 68725718605909) (lf 3227973) (lf 1532067)) (node (lf 12685107355) (lf 1876069) (lf 3375473) (lf 12685107355))) (node (node (lf 1187857) (lf 1794243) (lf 1657386792661942320) (lf 15301640244)) (node (lf 8191210140627843104910) (lf 14430150867) (lf 3326211) (lf 8191210140627843104910)) (node (lf 15906218125) (lf 139103053717709) (lf 3293515) (lf 15906218125)) (node (lf 4228243487) (lf 1612345298024710182) (lf 3219847) (lf 4228243487)))) (node (node (node (lf 1089541) (lf 1630403) (lf 2056427) (lf 125353990062096)) (node (lf 5704687637) (lf 6376005711) (lf 1859763) (lf 1597560)) (node (lf 29140078338053) (lf 1540282755446358086) (lf 3326245) (lf 29140078338053)) (node (lf 62125695672361) (lf 123710025162959) (lf 3318163) (lf 62125695672361))) (node (node (lf 4764917767) (lf 1630279) (lf 139104396091597) (lf 1597603)) (node (lf 118208171532435) (lf 8781650092566125265038) (lf 16980598971) (lf 15033368672)) (node (lf 26940786663461) (lf 6376104027) (lf 3391797) (lf 26940786663461)) (node (lf 1387141674136125476) (lf 123709890961617) (lf 3408231) (lf 1387141674136125476))) (node (node (lf 1140957189) (lf 180325276237832) (lf 132507191861423) (lf 15301640232)) (node (lf 120409073868947) (lf 123709085573265) (lf 210014909087806) (lf 16912449656)) (node (lf 7315267629) (lf 6510321749) (lf 3227975) (lf 7315267629)) (node (lf 4094124085) (lf 1603340847750594596) (lf 3482023) (lf 4094124085))) (node (node (lf 3422724115) (lf 5436448837) (lf 9445818464107210014928) (lf 16107044916)) (node (lf 15100813471) (lf 14430134419) (lf 3457285) (lf 15100813471)) (node (lf 7449485359) (lf 6510338139) (lf 3293521) (lf 7449485359)) (node (lf 1564847) (lf 1071984270166999206) (lf 3441021) (lf 1564847))))) (node (node (node (node (lf 9518817198302440767492) (lf 1548465) (lf 15638249700) (lf 3383707)) (node (lf 14161240211) (lf 7315628109) (lf 1007715) (lf 14362001475)) (node (lf 811043) (lf 1531270608053633044) (lf 3375385) (lf 811043)) (node (lf 11879702671) (lf 53332689936415) (lf 3490133) (lf 11879702671))) (node (node (lf 78582687194285503361908741) (lf 6778626117) (lf 68727060930637) (lf 10603528222)) (node (lf 14228299908) (lf 7449731087) (lf 3080313) (lf 15772319828)) (node (lf 125905692565637) (lf 119311441649815) (lf 3457321) (lf 125905692565637)) (node (lf 11879686289) (lf 1843297) (lf 3490145) (lf 11879686289))) (node (node (lf 73735) (lf 98531217821735768159698950) (lf 8855504637150434525356) (lf 15436374118)) (node (lf 14429642887) (lf 62128917192783) (lf 1711436586065559612) (lf 15301804132)) (node (lf 876591) (lf 14832853203) (lf 3211583) (lf 876591)) (node (lf 1466519) (lf 9445746397716005126304) (lf 3309933) (lf 1466519))) (node (node (lf 87420906365063) (lf 12175328519692063703106) (lf 62129856946257) (lf 983080)) (node (lf 1302559) (lf 1080978823360118928) (lf 17248952545) (lf 1302559)) (node (lf 11879686309) (lf 8389369933) (lf 3457353) (lf 11879686309)) (node (lf 8389107765) (lf 1044961022799544484) (lf 3408249) (lf 8389107765)))) (node (node (node (lf 1597573) (lf 2105521) (lf 893035) (lf 10939924496)) (node (lf 5704425491) (lf 14832738501) (lf 811059) (lf 15301640259)) (node (lf 1859747) (lf 990910679573217428) (lf 3490073) (lf 1859747)) (node (lf 16040583343) (lf 6376087583) (lf 3424599) (lf 16040583343))) (node (node (lf 11074117765) (lf 55531042086981) (lf 68726792429613) (lf 125354929586206)) (node (lf 2080563207) (lf 16040730831) (lf 2056315) (lf 15772336214)) (node (lf 56628003282983) (lf 999917878962077846) (lf 3244331) (lf 56628003282983)) (node (lf 1466419) (lf 193520556818524) (lf 3342691) (lf 1466419))) (node (node (lf 2751602697) (lf 963883583311200390) (lf 7584211023) (lf 1335416)) (node (lf 18790662164) (lf 62128917192781) (lf 1153060609606910140) (lf 15436021862)) (node (lf 1925293) (lf 1810525) (lf 3350935) (lf 1925293)) (node (lf 4228358203) (lf 6913040483) (lf 3285391) (lf 4228358203))) (node (node (lf 113811198828687) (lf 1695939) (lf 1657386792662171728) (lf 14227767348)) (node (lf 88521357615255) (lf 5704933395) (lf 3252619) (lf 88521357615255)) (node (lf 15906218149) (lf 123709890928845) (lf 3195211) (lf 15906218149)) (node (lf 138551150198956) (lf 61029808136231) (lf 3506553) (lf 138551150198956)))) (node (node (node (lf 1335443) (lf 680003) (lf 1941739) (lf 116557896908816)) (node (lf 696341) (lf 8707854109071898083468) (lf 2056403) (lf 1925187)) (node (lf 29139809902597) (lf 1761367) (lf 3522845) (lf 29139809902597)) (node (lf 26941189333009) (lf 105784551419033653416149022) (lf 3391835) (lf 26941189333009))) (node (node (lf 7231862348606289805445) (lf 125908377182341) (lf 139104396091621) (lf 1335336)) (node (lf 47830836371463) (lf 16040845519) (lf 1007707) (lf 15033262176)) (node (lf 15503581351) (lf 15034163414) (lf 3178801) (lf 15503581351)) (node (lf 1532083) (lf 123710025179345) (lf 3506533) (lf 1532083))) (node (node (lf 9195012228) (lf 5436399625) (lf 110620845065368920025317422) (lf 14227767336)) (node (lf 1269787) (lf 62128917192721) (lf 8255299647) (lf 1925240)) (node (lf 1053944579064430754) (lf 8389369947) (lf 3293509) (lf 1053944579064430754)) (node (lf 16845873339) (lf 55531981545509) (lf 3408241) (lf 16845873339))) (node (node (lf 7674566190327676371080) (lf 1925339) (lf 1657386792527724592) (lf 15435874356)) (node (lf 8191210140627843072142) (lf 14698586323) (lf 3350935) (lf 8191210140627843072142)) (node (lf 1433647) (lf 1008927827197329612) (lf 3342667) (lf 1433647)) (node (lf 1432179320012783646) (lf 1612349146650951718) (lf 3375485) (lf 1432179320012783646)))) (node (node (node (lf 4630585349) (lf 1728707) (lf 1941613) (lf 126453501706256)) (node (lf 3556941829) (lf 7449747535) (lf 1728691) (lf 117661971955796)) (node (lf 55528894341157) (lf 1540282755446358038) (lf 3211559) (lf 55528894341157)) (node (lf 62125695639569) (lf 123710025162911) (lf 3342687) (lf 62125695639569))) (node (node (lf 11208351879) (lf 5839118407) (lf 139104396091565) (lf 14228414548)) (node (lf 14429642899) (lf 1712209) (lf 1135045110511911098) (lf 126459138850916)) (node (lf 1333091880732508196) (lf 8255152219) (lf 3424565) (lf 1333091880732508196)) (node (lf 1387141674136125460) (lf 123709890896033) (lf 3424615) (lf 1387141674136125460))) (node (node (lf 112709673787525) (lf 180325276221448) (lf 1080995317913796782) (lf 15435874344)) (node (lf 102265185853586) (lf 132506252353741) (lf 210014908956734) (lf 102265185853586)) (node (lf 4094009381) (lf 6510321741) (lf 3342663) (lf 4094009381)) (node (lf 68723570860085) (lf 1603336999258325028) (lf 3359091) (lf 68723570860085))) (node (node (lf 10134659219) (lf 6241787981) (lf 9445818464107210014896) (lf 983092)) (node (lf 15100813457) (lf 1744981) (lf 3514795) (lf 15100813457)) (node (lf 4228243495) (lf 53332690034719) (lf 3375445) (lf 4228243495)) (node (lf 1564831) (lf 1044962122311188646) (lf 3473789) (lf 1564831))))) (node (node (node (node (lf 1106053) (lf 1548449) (lf 16108036326) (lf 3408255)) (node (lf 1220629) (lf 14027432133) (lf 1007699) (lf 14362894422)) (node (lf 1351843) (lf 1531274456545656852) (lf 3408153) (lf 1351843)) (node (lf 12819226791) (lf 6510338079) (lf 3539285) (lf 12819226791))) (node (node (lf 10000343173) (lf 6778691653) (lf 68727060930605) (lf 10603626526)) (node (lf 1237015) (lf 100949364644900102929432590) (lf 3080313) (lf 131955623329876)) (node (lf 94569074278532) (lf 999917878962176198) (lf 3522857) (lf 94569074278532)) (node (lf 16174686381) (lf 53332690051153) (lf 3514795) (lf 16174686381))) (node (node (lf 2751537159) (lf 127008023109831) (lf 9298240007368015970476) (lf 1925283)) (node (lf 1543675913) (lf 6510223437) (lf 139105067180221) (lf 15435915366)) (node (lf 876603) (lf 14698569883) (lf 3277119) (lf 876603)) (node (lf 1368215) (lf 9445746397715736690848) (lf 3342701) (lf 1368215))) (node (node (lf 96217938927759) (lf 1695949) (lf 62129856946225) (lf 16912449576)) (node (lf 34636696870935) (lf 1728595) (lf 141304157569248) (lf 34636696870935)) (node (lf 15906250925) (lf 123709890978005) (lf 3490121) (lf 15906250925)) (node (lf 8389107757) (lf 1062975421309026468) (lf 3424633) (lf 8389107757)))) (node (node (node (lf 1204359) (lf 1153025970829394080) (lf 909419) (lf 9664004112)) (node (lf 3556941843) (lf 15906480325) (lf 679987) (lf 15302418532)) (node (lf 1351717) (lf 972894631594852500) (lf 3522841) (lf 1351717)) (node (lf 16040452239) (lf 6376054863) (lf 3473751) (lf 16040452239))) (node (node (lf 11074183301) (lf 97926681115943859833552900) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 5838725143) (lf 14027448463) (lf 1024123) (lf 14362280022)) (node (lf 56627600613383) (lf 999917328870719638) (lf 3260715) (lf 56627600613383)) (node (lf 3959857203) (lf 1585320401457348688) (lf 3391845) (lf 3959857203))) (node (node (lf 139273) (lf 1035941177349128326) (lf 7584210991) (lf 426024)) (node (lf 153933104447496) (lf 7584096337) (lf 1153060609606779068) (lf 16107044971)) (node (lf 1532079) (lf 53332555817045) (lf 3547567) (lf 1532079)) (node (lf 4228341811) (lf 106993846205060452603936802) (lf 3309935) (lf 4228341811))) (node (node (lf 927837190414786694) (lf 1794255) (lf 1657386792662171696) (lf 14362001460)) (node (lf 7010483411371519295630) (lf 6107619411) (lf 3260675) (lf 7010483411371519295630)) (node (lf 12684992653) (lf 139103322218709) (lf 3244363) (lf 12684992653)) (node (lf 1564735) (lf 1612349146651181126) (lf 3539321) (lf 1564735)))) (node (node (node (lf 1597587) (lf 811075) (lf 1958123) (lf 117657408552976)) (node (lf 3556941829) (lf 1695823) (lf 2056371) (lf 1925315)) (node (lf 55528894308389) (lf 52232641470535) (lf 3227941) (lf 55528894308389)) (node (lf 62125695688745) (lf 123710025195735) (lf 3211615) (lf 62125695688745))) (node (node (lf 1543577607) (lf 954875284410613892) (lf 132507057823949) (lf 426019)) (node (lf 10256777031044682629126) (lf 14966972559) (lf 1007675) (lf 15772418144)) (node (lf 15503515783) (lf 15034163412) (lf 3227955) (lf 15503515783)) (node (lf 1466515) (lf 141302345490649) (lf 3539301) (lf 1466515))) (node (node (lf 9664798854) (lf 180325276237892) (lf 132507192058063) (lf 14362001448)) (node (lf 120407194820755) (lf 101553901350691461298487312) (lf 7449862207) (lf 16913358972)) (node (lf 3288703013) (lf 53332555767885) (lf 3342661) (lf 3288703013)) (node (lf 16845856923) (lf 59930162274341) (lf 3441009) (lf 16845856923))) (node (node (lf 7674638256168252833928) (lf 1053962173398220994) (lf 132507192107217) (lf 876596)) (node (lf 10805829777) (lf 14295916691) (lf 3416479) (lf 10805829777)) (node (lf 3288719399) (lf 1135030266232520908) (lf 3359055) (lf 3288719399)) (node (lf 1564859) (lf 131407143297191) (lf 3391869) (lf 1564859)))) (node (node (node (lf 2483200005) (lf 1859779) (lf 68727060930661) (lf 15771762704)) (node (lf 5704687637) (lf 6375989319) (lf 137454121795762) (lf 125358553464916)) (node (lf 55528894275589) (lf 1540278906820018198) (lf 3227943) (lf 55528894275589)) (node (lf 11216124826914795126800) (lf 123710025097375) (lf 3375457) (lf 11216124826914795126800))) (node (node (lf 13355835527) (lf 6912925767) (lf 139104127590605) (lf 14362632278)) (node (lf 10671546503) (lf 6510223439) (lf 2072701) (lf 15301697636)) (node (lf 1333088032240467976) (lf 6376087635) (lf 3473717) (lf 1333088032240467976)) (node (lf 1387137825643986964) (lf 9445746397716005191888) (lf 3457383) (lf 1387137825643986964))) (node (node (lf 112711552868493) (lf 745549) (lf 1080995317913600174) (lf 876584)) (node (lf 119859250946194) (lf 123709085556881) (lf 141304224686305) (lf 119859250946194)) (node (lf 3020201997) (lf 8389402717) (lf 3375433) (lf 3020201997)) (node (lf 8389107771) (lf 1603340847750348836) (lf 3391859) (lf 8389107771))) (node (node (lf 10403094675) (lf 7315529805) (lf 9445818464107209818288) (lf 16912449588)) (node (lf 303139) (lf 51132995510293) (lf 3547567) (lf 303139)) (node (lf 7449468967) (lf 6510338135) (lf 3391829) (lf 7449468967)) (node (lf 12819226783) (lf 1071984270166769830) (lf 3506557) (lf 12819226783))))) (node (node (node (node (lf 1204357) (lf 12685025441) (lf 16108036324) (lf 3441023)) (node (lf 172051) (lf 14832771277) (lf 1007667) (lf 15033172035)) (node (lf 1368227) (lf 121510599237829) (lf 3424537) (lf 1368227)) (node (lf 11745419407) (lf 6376087639) (lf 3359063) (lf 11745419407))) (node (node (lf 11074084997) (lf 5704818693) (lf 62129722466349) (lf 116558836432926)) (node (lf 2080563219) (lf 14027448519) (lf 3080313) (lf 14228062292)) (node (lf 1368103) (lf 999917878962176150) (lf 3162411) (lf 1368103)) (node (lf 16174686353) (lf 1585320401457348688) (lf 3539297) (lf 16174686353))) (node (node (lf 2751537157) (lf 118211393151111) (lf 1957999) (lf 16107462768)) (node (lf 153933104447496) (lf 7583965261) (lf 139105067049149) (lf 15772467302)) (node (lf 10994736881380318609442) (lf 16846119067) (lf 3309887) (lf 10994736881380318609442)) (node (lf 104465551376534) (lf 9445746396616225063072) (lf 3211631) (lf 104465551376534))) (node (node (lf 113810124972175) (lf 1794253) (lf 62129856716849) (lf 548916)) (node (lf 52228882915351) (lf 5839167571) (lf 3195139) (lf 52228882915351)) (node (lf 12684992677) (lf 139103322218715) (lf 3539273) (lf 12684992677)) (node (lf 16980091067) (lf 1062977070777794724) (lf 3449251) (lf 16980091067)))) (node (node (node (lf 1335431) (lf 565315) (lf 876643) (lf 9664102416)) (node (lf 172037) (lf 15906611405) (lf 1666398938913718322) (lf 15435874371)) (node (lf 29140078370853) (lf 990909030104334484) (lf 3391773) (lf 29140078370853)) (node (lf 8781505959783715618958) (lf 6376054815) (lf 3539287) (lf 8781505959783715618958))) (node (node (lf 13221666949) (lf 125908377247941) (lf 110016824881924623630434348) (lf 15771877406)) (node (lf 5838659591) (lf 16040714439) (lf 8389615707) (lf 125359358771296)) (node (lf 10846892702916925472774) (lf 123709622509781) (lf 3309867) (lf 10846892702916925472774)) (node (lf 3557187603) (lf 193520556818512) (lf 3424613) (lf 3557187603))) (node (node (lf 2751602697) (lf 5436399685) (lf 7449927759) (lf 548904)) (node (lf 18790662152) (lf 6510223377) (lf 1139548160517701820) (lf 16108052592)) (node (lf 1925295) (lf 6510321755) (lf 3178821) (lf 1925295)) (node (lf 4228341787) (lf 15504023779) (lf 3342703) (lf 4228341787))) (node (node (lf 927837191354310790) (lf 1925327) (lf 13577312605488510795824) (lf 15033172020)) (node (lf 8191210140627843104918) (lf 5839151123) (lf 3293443) (lf 8191210140627843104918)) (node (lf 15906349229) (lf 139103322218701) (lf 3260747) (lf 15906349229)) (node (lf 4228341791) (lf 1612349146651181094) (lf 3187075) (lf 4228341791)))) (node (node (node (lf 873787397950718084) (lf 1614019) (lf 1925347) (lf 123154966773776)) (node (lf 5704425477) (lf 5436465223) (lf 1859795) (lf 983107)) (node (lf 55528088969221) (lf 52232641372183) (lf 3309861) (lf 55528088969221)) (node (lf 26941055115281) (lf 123710025195679) (lf 3277151) (lf 26941055115281))) (node (node (lf 2617434119) (lf 1026932878448541828) (lf 132507057823917) (lf 1335348)) (node (lf 10671546515) (lf 16040714383) (lf 16980599003) (lf 131956428636256)) (node (lf 1035923583015338118) (lf 1794139) (lf 3375413) (lf 1035923583015338118)) (node (lf 33538661834789) (lf 123710025113761) (lf 3359079) (lf 33538661834789))) (node (node (lf 9664798852) (lf 180324605132808) (lf 132507192058031) (lf 15033172008)) (node (lf 120409073901723) (lf 132506252353743) (lf 210014909087838) (lf 16107110512)) (node (lf 4094042157) (lf 68725987057749) (lf 3211591) (lf 4094042157)) (node (lf 1548349) (lf 1603340847750594628) (lf 3457393) (lf 1548349))) (node (node (lf 1543675923) (lf 1679437) (lf 132507057856721) (lf 1925172)) (node (lf 123705863954577) (lf 14698602707) (lf 3449251) (lf 123705863954577)) (node (lf 4228259887) (lf 1826911) (lf 3178833) (lf 4228259887)) (node (lf 12819325087) (lf 1071984270166999238) (lf 3416479) (lf 12819325087)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 62129722662989) (lf 9664659472)) (node (lf 10000416900) (lf 7449731143) (lf 3080313) (lf 126458065109076)) (node (lf 88255274378863047984037892) (lf 1540282755446259734) (lf 3309863) (lf 88255274378863047984037892)) (node (lf 11879702673) (lf 122610245099679) (lf 3408225) (lf 11879702673))) (node (node (lf 13355901063) (lf 5839052807) (lf 139104127590573) (lf 15033720928)) (node (lf 118208171532423) (lf 7583965263) (lf 1711436586065690716) (lf 15772450916)) (node (lf 1333091880732508168) (lf 104576584825608357357961242) (lf 3506485) (lf 1333091880732508168)) (node (lf 1387141674136010772) (lf 8302034753247350751392) (lf 3539303) (lf 1387141674136010772))) (node (node (lf 94567664820356) (lf 876623) (lf 1076488969238724782) (lf 1925160)) (node (lf 1279055281267048460) (lf 132506252353681) (lf 17249050865) (lf 1279055281267048460)) (node (lf 7315234853) (lf 68725718556749) (lf 3408201) (lf 7315234853)) (node (lf 4094074925) (lf 1062977070778040516) (lf 3252619) (lf 4094074925))) (node (node (lf 10403111059) (lf 6241755205) (lf 9445818464106941382832) (lf 14227767363)) (node (lf 319523) (lf 1531274456545771588) (lf 3383707) (lf 319523)) (node (lf 7449600047) (lf 53332690001951) (lf 3424597) (lf 7449600047)) (node (lf 12819226783) (lf 1071983720075411622) (lf 3539325) (lf 12819226783))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168236dc23d0631 0xeac283c5070bce 0x1b7e25684da8dbb 0xbfa370c2e70635) (w 0x136a371c4bf090a 0x17dc2d646e5890a 0x13fc2c3831e8dcf 0x1bae06786e98a06)) (q (w 0x2640dd46ed86fe 0x1bc630185868ddf 0x167c379c5f70be9 0x1bde0c6806c8deb) (w 0x8da37cc49907f1 0xc241858433005e 0x1bee17984b70992 0x140a37ec07d01b5))) (q (q (w 0xe5c13a46ff8de2 0x123418d4701873a 0x1c1617383008e07 0x174a383c6030c01) (w 0x2440dd45d38de6 0x6d40d980dc8e13 0x19f421986708e17 0x7f40a9470d8cf2)) (q (w 0x17dc28741f783ee 0x180430185e083fb 0x1794252450f8946 0x15ea387c5a109ee) (w 0x18c22c3c5870c06 0x15aa388c6b901f2 0x180c2ce47138be2 0x123a38ac3af0c02)))) (q (q (q (w 0x163227fc4ff0bb6 0x15f22c6c5bd0bb2 0x167e2cf85bd8bee 0x135a2d1c5a50b45) (w 0x179c2bf45db895a 0x13ec29f81bc8e2f 0x121426b47198b06 0x129238ec3190e37)) (q (w 0x1c8627a871f8bc6 0x14e21d6c37d0759 0x1742390c1bd0e42 0x10cc26845d18c06) (w 0x144627d85108e47 0x15c2392c70f075d 0x51c131852f0b32 0xa84151871c8e4f))) (q (q (w 0x51c27985308543 0x14e42fb85e28547 0x1c7624583da8a63 0x14e2394c4b902a5) (w 0x1a6400b472b8bee 0x169429f46998c96 0x1c64181472d8b06 0x16c42ec85808e33)) (q (w 0x160a2c0c3db0606 0x106c268472f8b4a 0x1cce2f385e48e63 0x136a2dbc6030b6d) (w 0x121c26d47358966 0x1ce625b83488e6f 0x51a39dc48d0605 0x1744300452f8a5e))))) (q (q (q (q (w 0x18062f385f88ba3 0x130239ec35d0985 0x17dc290473f895a 0xdf418c47418a72) (w 0x1d1624681ba8e87 0x114c13187130b8d 0x181c2f3858a8b8f 0x179c2b0458b8632)) (q (w 0x1d262ef84e88e8f 0x15b23a5c0030a56 0x1d2613180030e92 0x157a37ac6f50985) (w 0xf6a3a6c57d0bee 0x13cc278474f822a 0x13ce24483d689e3 0x13d42be85ad05fe))) (q (q (w 0x1d4608a813a8b5b 0x12723a9c4ad097d 0x2741804755896e 0x4541ee475786b2) (w 0x1d662cf83aa87bb 0xeaa3adc2cd0761 0x2b437646f58dea 0x1d761ae83aa8ddb)) (q (w 0x14323afc5a50ac9 0x1d86068850d89fa 0x33a3b1c05104b1 0xb342394765814a) (w 0x24c11283048ecf 0x1dae38b85f88ed3 0x160c26184850601 0x14fc27b84fb0bf2)))) (q (q (q (w 0x13a400144fb8a76 0x78c26144e989d6 0x13dc2bf830089d7 0x130c0dd85f9091a) (w 0x141406844f789f6 0x6f4246830089f7 0x15fe093813c8a77 0x6060c281810419)) (q (w 0x95a0c2c6dd01a1 0x14427d4583844a 0x1db615d847e8dbb 0x95a3b7c04b019d) (w 0x894338477180a2 0x1dd614084be8ee7 0x962292c4fd0a49 0x15023bbc051059a))) (q (q (w 0x1d2c0a344fd89fa 0x1d2e04980d08a83 0x98a295c52b028d 0x17642eb456d8ada) (w 0x14e42fb85048baf 0x15f439d81bc8ef3 0x9522bec4f50a72 0x15f42af477b8ebe)) (q (w 0x1df604c81bc8afb 0x14242b1c5d90ac5 0x18323c0c0d10eff 0xec23c1c051009a) (w 0xf823c2c0d10a0e 0xd641d54787887e 0x1e2e2de85048f13 0x3423c6c3590609)))))) (q (q (q (q (q (w 0x1764291478f8132 0x32a3c8c5090a47 0x8641254793810a 0x1e5604880d08497) (w 0x1e5e06887790379 0x33a3ccc2f1064d 0xd7425f479b80a2 0x1e7e04a80d08f3b)) (q (w 0x130a3d0c1150279 0x17d43d1c1bb090e 0x141227ac4f50a72 0x3420fec0e103fa) (w 0x17d6048853980a2 0x1e823d2c0a501e5 0xdf432a47a780a2 0xbd40da849c8f53))) (q (q (w 0xbd63b085a6836b 0x17f62fe853f0f45 0x12b41ae81e30de9 0x10940f084c08deb) (w 0x98c38985948ec3 0x1e8e0c3806c8e27 0x65426b85d108d9 0x87c18845d1889a)) (q (w 0x1eae178830c8623 0x13de0f1836109ed 0x6f43d6c48b07b1 0x1c143b584c28f5f) (w 0x1dae0f1809d06c2 0x1ec623f828908f5 0x14409f879101a1 0x1ed6028813e8f67)))) (q (q (q (w 0x1ede11e838f063d 0x1ee618e848907d9 0x9623ddc6ff0191 0x112426b47bd85a2) (w 0x1f061b083008f7f 0x96a3e1c3cf07f5 0xe64192474d8e9a 0x1eae19787aa8f8b)) (q (w 0x1f1e05d82f90651 0x3223e4c0bb0d31 0x120c25f40c9814a 0x161c18047cb87ae) (w 0x87c1f245878dc2 0x113c22887268f9b 0x1f3e1a583bc88a3 0xfb22eac5e70ba9))) (q (q (w 0x112423647d18892 0x16be2f385ae8fa7 0x18922d9c5a50b65 0x1c0633486770e02) (w 0xf123eac39b0789 0x13023ebc2d70732 0x8e41ff47d9883a 0x16c62ec85b08fb7)) (q (w 0x63a2b0c5d50ac1 0x18042f2418f80ca 0x179624f84c30bab 0x1bc42f04601895a) (w 0x1f7611e849f063e 0x1b7a3efc3610c01 0xcbc3cc47e18a1e 0x1f8e21984ca8f33))))) (q (q (q (q (w 0x1f9635284490d3d 0x16943f3c5eb093d 0x1fa612c85658aca 0x96a3f5c3ff0809) (w 0xb4412d47ed843e 0x1fc614483c68fdf 0x96a278c4f10005 0x175424f47f3809e)) (q (w 0x11c42b082588bab 0x11f23fac2d10892 0xf2c1f747f78836 0x1fee1e583f08ff3) (w 0x75c3ef47fd847a 0x16ce2d9850a8fbf 0xc2a2ddc5e70b75 0x79c0a945e786da))) (q (q (w 0x5340f547ff83d2 0xf3c1fb41498292 0x7ae1738586829b 0x161e264849107c9) (w 0x1bda400c38f0dbd 0xec3d146f7856e 0x12ee20c84ba8f47 0x116a22fc41508bd)) (q (w 0x864126445b882a 0x8d610b8234849b 0x4da11bc217046d 0x105422e4137820e) (w 0x110e209844288bb 0x492222c4130889 0x102c2184125820a 0x10be205842e8863)))) (q (q (q (w 0x4ba216c40b0859 0x3fc098412f81fe 0x4c608081b081ff 0x90a0d8c20f0459) (w 0x1034229422d8422 0xf3620783cc8487 0x48208fc0fd023d 0x2b43db412181fa)) (q (w 0x13de04e84f688a7 0xa82138c2710df5 0x103422842a1871a 0x13be277800288a3) (w 0xa273c4e70005 0x13e4011400389da 0x13b629381468047 0x51a27cc529028d))) (q (q (w 0x14d409841478a5a 0x149e2b482628263 0x98a294c56b04c5 0x15c4131452d8ade) (w 0x98e2b982628a6b 0xcfa152c5750549 0x164c19f45698b22 0x15ae2d583cc867f)) (q (w 0x123a1e6c5a90799 0x180c152448f8bba 0x15a63018568854b 0x123a19fc5f7067d) (w 0x1764011448f8bee 0x142e2d2850a8047 0x13b2289c54d0a25 0x17bc29344ed8bde))))))) (q (q (q (q (q (q (w 0x139e2f884e68a4f 0x14a227cc5f109f1 0x177c28a45298be2 0x14762ef851c8a2b) (w 0x15622a6c5df0aa1 0x177c09845518bbe 0xe2e580028263 0x14b20a3c5cb028d)) (q (w 0x16642a9452d8b96 0x15662cc85788aa7 0x14d2277c59909dd 0x152c2a445358b32) (w 0x14662a585188a93 0x5a2a5c695002d 0x86c00b426b84d6 0x85e10b80168437))) (q (q (w 0x5a10cc219002d 0x194400b421d843a 0x15c634680168adf 0x5a2b9c681002d) (w 0x1a4400b45758d0a 0x164634480168af3 0x5a2c9c669002d 0x5413a40178c22)) (q (w 0x166631c8274802b 0x9d2005c00b04e9 0x19142cc40118022 0x152e322854a84eb) (w 0x15aa085c10b0439 0x40c1e6421d8206 0xf36319856e8207 0x15ca2b5c6410ae1)))) (q (q (q (w 0x18f42ba456f8c76 0x15ce32185788ae3 0x164a2bac63f0b21 0x182c00b45798c6e) (w 0x9c61338270802f 0x6e22c8c1150f5d 0x15022c9c1150e3a 0x44c2ccc1af035a)) (q (w 0x164a2d2c1bf0376 0x1a622c9c72b0dce 0x1b4c0058011002a 0x16ae3d681b88b53) (w 0x17fc2fc84fd0b5e 0x16be08a841d0982 0x172e221816f0999 0x14c625085310375))) (q (q (w 0x13a22ecc23d0ce5 0xc6c18f82ef047e 0x19e422486728bbb 0x172e2e584c88bbf) (w 0xf622f7c2d70779 0x6e4241853d0b62 0x17c620e81150b5e 0xc3a2fbc34b0755)) (q (w 0x121c2f84603843e 0x175c3b345af8b5e 0xbac17487488be3 0x1846166825a8c17) (w 0xc1231cc78104b5 0x6ea31fc0d10f16 0x191639585bd0e76 0x134426681650e51))))) (q (q (q (q (w 0x4ac09685408ca3 0x68c0cf81528a83 0x19a61bc87348347 0x1a0616182cb04c5) (w 0xeaa342c08f01a1 0x68c30f437b86f6 0x1862344c64b0da6 0x1402346c62b01ea)) (q (w 0x10c2001c0b50006 0x17a205ac5350b86 0x12a625485018a46 0xeaa348c34d05fd) (w 0xd341bd469586f2 0x22c05380ca86f7 0x1a561a786948df7 0x1f42394c0510281))) (q (q (w 0x89412d47358796 0x106c235473b80a2 0x1d9e0f784da8e93 0x1e0602080ab019d) (w 0xeba3c5c4ad0fb1 0x21418547ad870a 0x1ede0f6820c8f5f 0x1f460ee84b10985)) (q (w 0x1f22401c41d0ea5 0x5e426c47c98186 0x1704217480582ee 0x14ca403c40b0a4e) (w 0x15da0cec19d09da 0x56421745338a4e 0x63e0ff818e8aef 0x16b2404c40f07b1)))) (q (q (q (w 0x1f2a115c4290456 0xfc23e5c42904f2 0x25c068480b8072 0x16c42f4480d808e) (w 0xf2c25283d9101f 0x202e01b880a9023 0x33c409c50d0bd9 0xf2c1eb4815894a)) (q (w 0x206615e856c902f 0x206e2b6808709d1 0x171240ec4950999 0x15de20585770546) (w 0x207e208840d09ad 0xc3a410c813094d 0xa6c26b482385e2 0x2022412c381075e))) (q (q (w 0x55c26048098816 0x85a414c42b104f 0x4cc0e3482b8062 0x20be1c283aa905b) (w 0x2c00a80110ad5 0x45c02381408ad7 0x20ce28580ca9063 0x4fa410c8210195)) (q (w 0x29440a44a98952 0x129c2808140906b 0x3443c88140906f 0x20ee3af85ea9073) (w 0x20aa41ec4a704b6 0x9f42d64105820a 0x172412145ad84f2 0x20ae25a84d88b93)))))) (q (q (q (q (q (w 0x20fe13c827d0dc5 0x210629a85c30859 0x5400580110ae1 0x1f2419345718d56) (w 0x210e1ac86a68f93 0x1d2a422c2e905fd 0x8a412b474b8a1a 0x15fe086857e908f)) (q (w 0x69c424c0f50419 0x21361ae86d89097 0xdd2427c4550b51 0x12e4265437584da) (w 0x16ce2d980d090a3 0x1e0437d880d09d1 0x203610f82568f03 0x8da429c129027d))) (q (q (w 0xde429a48558016 0xde42b648578702 0xba434848598702 0x4fc3c880ce8d23) (w 0x6940d081528f23 0x29411c832c90b7 0x34428383ae90bb 0x217e42c84d68a0f)) (q (w 0x864084875504e9 0x167c18047558216 0x1fe409c846c8b3f 0xbe410d47f987b2) (w 0x16fe28685be90c3 0x1fe61e584490ff1 0x10a6111842907ad 0xeba2a9c5530b85)))) (q (q (q (w 0x12142f243838706 0x218e38783aa8b87 0xeba432c5a30bd5 0x13742644867859e) (w 0x21ae21984c890d3 0x218a3fac23d0fe9 0xb34392486d86ba 0x21be1e783e08e4b)) (q (w 0x13c2438c2f10651 0x98c2ee80a9015e 0xa8415248738ada 0x1c1c378844b0476) (w 0xa962c683ec8543 0x1fba2c6c04d0fe9 0x16dc3dc47f5809a 0x157412c47b98de2))) (q (q (w 0x21de1b684d090eb 0xf62438c0c310e1 0x143c26c48798796 0xcf4180450f895a) (w 0x203c24f433d8672 0x20ce419853e901f 0xbe184802f0615 0x95a43dc0910195)) (q (w 0x1e3243ec20f0422 0xdf43c4478d8126 0x1cb639681ba90ff 0x220626e82df0785) (w 0x20ee251883b04ad 0x220e1e282ad01e5 0x221610a820f0e9d 0xf0a0b5c16b0249))))) (q (q (q (q (w 0x159443e488789c6 0x244298456580a2 0x222616c83c490fb 0x6ea2dac4fd0b69) (w 0xc9a445c4ff0a6e 0x27a01fc325007e 0x33a446c005001a 0x8443a1488f809a)) (q (w 0xd1c06e48918426 0x6ac24e43478972 0x22560e884cc9127 0x36a44bc1e90999) (w 0x1fc42684895912a 0x2266224850e8fe3 0x214244dc04d1029 0x5c4222489d8866))) (q (q (w 0x1ce61ca873882e3 0x862396c72d0605 0x124c2644219807e 0xa141448309113f) (w 0xfe17b803e850b 0xeaa27bc4ad09ed 0xbdc19348a186fe 0xf8c0b583de9147)) (q (w 0xf0a452c49702d7 0x137439148a78576 0x22ae0d581c69153 0x15ba456c36d0611) (w 0x1a8c008800b002a 0xc9c12488608adf 0x1d643ab48618656 0xce4131475986b2)))) (q (q (q (w 0xc409248af8506 0x22ce1ef81671163 0xfb41f8817d025d 0xd9c17b8738825f) (w 0x16662cc81ba82fb 0x1ce625681e30e79 0x1bb6028823d0dd9 0x208239ec34b0c01)) (q (w 0x16f43b448b58126 0x3423b4c49f0bc6 0x2082409c4a31026 0x106c1ec48b7814a) (w 0x1c6e38d831a9173 0x117245dc04b01a1 0xade079818d056e 0x1cc222ec28104a9))) (q (q (w 0x404390473183ae 0xc3a07ec63501fa 0x21418841018926 0x1c8615483c68623) (w 0x1d0a07ec09101f9 0x20964128297090a 0x8d245ec2bb075d 0xdbc3f840318062)) (q (w 0xa3e14784448fe3 0x3f631a80fd0c91 0x872081c2150205 0xa440b84215842a) (w 0x876143828482e3 0x9c2142c40b115d 0xd7c115427186d2 0x2d620580b48457)))))))) (q (q (q (q (q (q (q (w 0xa82148c26506e9 0x1402b42a1871a 0x1c051400580aa 0x9ec2d640078142) (w 0x15e13d87ca80ab 0xa82050c35f107d 0xd5413140a3857e 0xf2c3a742a1869a)) (q (w 0x178a1bac80f069b 0x6f2222c4a50c8a 0x1d3417f45ad823a 0xa3614684d08c6b) (w 0xc2324c4470ed9 0x2a418e474d8516 0xf6a3a7c23d05de 0xf022dac1bd0b6a))) (q (q (w 0x1bfc370476d8662 0x8f41f647cb8196 0x15aa41fc3cb101f 0x2a418d456b8d7e) (w 0x127c43283b0915f 0x22fe11e831c90cb 0x16f41af877505fd 0x55409042ff8de6)) (q (w 0xd7416788648eeb 0xc1c14783de9183 0x2c00a8016851f 0xf0200bc61d0022) (w 0x1b9c2c843078e42 0x17b42f184fd0e43 0x1efa461c099094a 0x108439347158e2a)))) (q (q (q (w 0x3f41ed83d90502 0x12cc1c384d6918b 0x2b41c7871a918f 0x2b41c4831a9193) (w 0xe1c1c687268713 0x6b437748cb81fa 0x172c21f84c88ddf 0x233e24b830e919b)) (q (w 0x23461d7827b0755 0x1692228c0fd08a1 0x3f42a045a581fa 0x139e07e84e68a83) (w 0x13c2305c0fd0c15 0x3f427444f181fa 0x13be07e84ee89d3 0xa8a297c0fd0a5d))) (q (q (w 0x3f429542a381fa 0x13b607e84ec8a57 0x51a27cc0fd09f1 0x3f42ee414781fa) (w 0xe07e80028bbb 0x672393c0fd0e4d 0x3f43c0419d81fa 0x206e07e881a8f03)) (q (w 0x21ca2bbc0fd0aed 0x3f42cc487381fa 0x1c9c11183d681fb 0x234e27785168b33) (w 0xb3423848d5823e 0x2c008857491af 0x98a2bac6b5002a 0x2ec19348d989e2))))) (q (q (q (q (w 0xa2c14648db85f2 0xa3608a81bc8517 0x37246ec4950991 0xcaa041c083068a) (w 0x235206ec861049a 0xd160dc81bb003a 0x5960b781650419 0x112c26b829908d5)) (q (w 0x17a42eb85e10e0e 0xe3411d831882df 0x1f2e05687ca90c3 0x1f6a46ac22111b1) (w 0x16f429d47db824e 0x14ee2f685e309fa 0x132e20984190995 0x9a41ef803107c1))) (q (q (w 0x1ed2018c4170826 0x105c20a87630fb6 0x20de02788368fb7 0x1f3246fc44911ad) (w 0x50412d88e1821a 0x17b42f585250ebe 0x238e20b8413094a 0x2396369804f059e)) (q (w 0x182c18180990ced 0x14942de813f025a 0xb0416485ed0bc6 0x13c00c88e3094a) (w 0x1a4c204821f046a 0x9cc13780170cbe 0x20da11ac6a304d2 0x8d4160c3e5021a)))) (q (q (q (w 0x5c32f84170826 0x8d6134827304de 0x105c20981910581 0x9cc13781a7002e) (w 0x152a160c6d304d2 0x15c419788710f8e 0x1d7c12b8239047a 0x9bc13484a50bd6)) (q (w 0x8cc35a804f04e6 0x8d4160821f11ca 0x69c00b865f0322 0x1b4c134827304de) (w 0x8d604c80cc802f 0xc2160c0510cbd 0x5c35f83e9080a 0x10141f040318d7e))) (q (q (w 0x217a164c4170826 0x23424382cb09d2 0x6fc0dc8471025a 0x13f438385d70276) (w 0x17b42f085e90a4a 0xdb400c85750942 0x13240eb8677024a 0x9a420c814b0996)) (q (w 0x104c204827304de 0x1124086865f0d26 0x17a42eb88de8a97 0xf0c202828e8ae3) (w 0x11c41bb82bb078a 0x17a438385d709ae 0x52c07d84a10bc2 0x12b436986cf082e)))))) (q (q (q (q (q (w 0x15c4250428f8daa 0x11242a5828f0aea 0x64436980310592 0xfa4139826f04d2) (w 0x1b3c0a7814b0352 0x5e10586bf002e 0x19da018c4250e4d 0x14940a7c141022a)) (q (w 0x64416084a10bda 0x5e36980170cbe 0x105c20c82f10939 0x82e07d83c68353) (w 0xa3e08a8091037d 0xb0632f80510951 0x197c3da812707f1 0x64425285ed0a4a))) (q (q (w 0x105400b86c7082e 0x3e407942c98da6 0x152e02887ec8953 0x1440a088e104ad) (w 0x1444714571880e 0x64409382c08fdb 0x6442b842c18da6 0xb041ff82390826)) (q (w 0x12942f5875f082e 0x1b4c20a80170d8e 0x1440a742c18cbe 0x197c16084010ad6) (w 0x9cc00b86c70322 0x1404164826904de 0xf7a00bc6d3094a 0x1a8a0a7c3e11162)))) (q (q (q (w 0xbc4017426f8602 0x5841ec42c186da 0x6bc2a0415b82b6 0x13c42ad42c9835a) (w 0x12bc1a884be8a03 0x15ae3b2832a8ab7 0x203a2b8c7390ced 0x1c542ce84830b6e)) (q (w 0xdf422482cd075e 0x1c5637888be8b3b 0xfba3b2c10d037d 0x1d7c39d48378272) (w 0x1cd611e873490bf 0x1c9a1d6c2cd0759 0x140a438c421083e 0x162c3df48b18f72))) (q (q (w 0x12242dd880e8b17 0x11243df858b0c0e 0x4540dc458b847a 0xbd617a875a8b77) (w 0x21f2303c03d0499 0x19da3adc6d303ae 0x8e41ff81270f42 0x17ac292875f0ec6)) (q (w 0x197c02884a50bda 0x1b4c20b84010d7e 0x105423e82bb08f6 0x21f600b84130d9e) (w 0x6a246fc7390da9 0x21ac3ad83730356 0x9cc13484190996 0x1aac33b88df0cee))))) (q (q (q (q (w 0x197c2018763047a 0x178c2f586f30ebe 0x11ec36986b5093e 0x1b3c20a847d0576) (w 0x6a636380170826 0xc34134c02d0249 0x52c19782f107ca 0x1a8a0a5c4170826)) (q (w 0x1aac201814b0f1e 0x96412d823d043e 0x17b42f5850d0ebe 0x18740268677094a) (w 0x21f436381a905be 0x105423d847d0576 0x1b4c36780170826 0x6a611c87e88297))) (q (q (w 0x127c2f186f30ae1 0x1ad426f86d50da6 0x6e2139c6cf09c6 0x15441164373835a) (w 0x52e139814a8ae3 0x9ce27885550361 0x21122aac2390ec5 0xc62367c22506a2)) (q (w 0x8f43c7c2ed070e 0x21f627685c0908b 0xfc2001c1af0005 0x14cc16a43f18a82) (w 0x4b412087fa8a67 0x237e1c682628483 0x144253874b0bd9 0x96c13f83b08e97)))) (q (q (q (w 0x26422248e1858a 0xd2c1b6826e888b 0x1d6c24680910992 0x106427086770996) (w 0x1fb4369426f8826 0x1fb614e87628997 0x1ed2471c23d0ec5 0x112c23848e582f6)) (q (w 0x132c35f48e78532 0x132e0a5841d08c6 0x1a4c20483530e4d 0x11cc0e5827b03ca) (w 0x112c26584bf0982 0x1bcc3f084d7089a 0x17a42eb85e10e0e 0x16f413786d5095a))) (q (q (w 0x52c36984a70bc6 0x24409048e98cbe 0x1440688141003a 0x7634982850a32) (w 0xe2c142c54303e5 0x1024475c72709f2 0x18040e588e50d26 0x108c265850f003a)) (q (w 0x1494286841d084a 0x178c2de826f0daa 0x1ad447488e70bda 0x197c25385e90bae) (w 0x1c9a00ec14b0da6 0x113413d81dd03ca 0x130423684730672 0x23a4473801d097e))))))) (q (q (q (q (q (q (w 0x175c37986930812 0x9bc36a84ad0bd2 0x1ad425385e30b7a 0x1d8a00ec14b0da6) (w 0x238c08184ff062a 0x16540e681ef0726 0xce429a85290e4e 0x1d7c34984090c02)) (q (w 0x11a40cc81950bd6 0x135c287841d0846 0x1b54256801d08ca 0x1ad42f185bd04de) (w 0x197c25385e10e0e 0x23aa2cac6d30296 0x1a4c20485950396 0x135c2118199032a))) (q (q (w 0x143c2f08707095a 0x9bc36a801d08ca 0x1ad425385e30b7a 0x1fb4369865f0296) (w 0x1c1c232846909ae 0x12b42f5875f0bc2 0x178c2de826f0daa 0x52c36986b5094e)) (q (w 0x12fa2cac65f003a 0x1b5425686f306a6 0x129c2f185bd04de 0x14412d47ed8da6) (w 0x1fb41b1853491c7 0x10243f081cb0a5e 0x5bc0cc81950d26 0x12b437984c1097e)))) (q (q (q (w 0x178c2de826f0daa 0x197c0a586d3094e 0x10240ee87268fdb 0x9ec47148e58d26) (w 0x1fb419c88e504fe 0x16540b784bf0982 0x12b400e81950332 0x1bcc3af826f0daa)) (q (w 0x129c2f185eb0b7a 0x1ad4369814b0cbe 0x52c16683a6803b 0x121c3ad867684df) (w 0xd2c23184cf09ae 0x104c20c83ab075e 0x1b1a2cac6d50296 0x149423884490fb6))) (q (q (w 0x175c2f5875f0bda 0x1b4c0a584a70bd2 0x1d6a35ac14b059a 0x1c9c4158677039a) (w 0xec41a58283099e 0x6540cc846508d2 0x16541bc83810d6a 0x1a4c20984090832)) (q (w 0x17ac2d185e10e0e 0x52c32f801d094e 0x19da2cac6d50da6 0x17c42f446b59186) (w 0x17c6369814b094e 0x135c25984b50e4d 0x102416582c308ce 0x178438383af0d26))))) (q (q (q (q (w 0x1b4c25385eb0b46 0x52c2f88199032a 0x1ad635a86d28587 0x87c1ff857f07c9) (w 0x1443b188e30472 0x105423584490d8e 0x17b429284170826 0x17a42eb85eb0ebe)) (q (w 0x1056369814b094e 0x20ac0e586ef0ced 0x105416584670e4e 0xde41c086b50d7e) (w 0x17c40ca81990586 0x17b427e86930812 0x52c25385e10e0e 0x43c15142c38da6))) (q (q (w 0x6b434081bf0ba2 0x1d6c34a8091090e 0xd2c26781d70cee 0x102420c83ab075e) (w 0x17b427e86930826 0x52c25385eb0b46 0x1d6a1bcc6d50da6 0xd2c26786771126)) (q (w 0x105c20984190762 0x1b4c25385eb0b46 0xdf435582f1059a 0x165416186a306f2) (w 0x52c32f801d0daa 0xde643286d28587 0x187428780f50f6d 0x5c1bc82d308c6)))) (q (q (q (w 0x11841d184bd09ca 0xe14317860103ae 0x17ac2d1835704de 0x5e369814b094e) (w 0x1c1c26b84650995 0x1b4c0a584a70bc2 0x132c46b426f895a 0x52c25385e90bae)) (q (w 0x155419642d38da6 0xbc416984690182 0xdf41c286ab0c5e 0x5c351826f06ee) (w 0x52c25385eb0ebe 0xb0c256879d0da6 0x7425385e30de6 0x12fa00bc6d30cbe))) (q (q (w 0x13c200ec4af0672 0x13020a5c0a9015e 0x76c260426f8396 0x14aa161c7270962) (w 0x12b43df42d3889a 0xd561aa83b086f3 0x108c25f827b08d5 0x17a42eb85e30de6)) (q (w 0x6fc08785a48813 0x105616f847c8827 0xfba20bc48307dd 0x6e21f7c17b02fe) (w 0x2bc06641398272 0x2b441041b98082 0xa7414f85da8833 0x5040ba80fe853b)))))) (q (q (q (q (q (w 0x12c0a040ff827a 0x12c625884c08997 0x4fa267c1910419 0x342272c13d0eea) (w 0x944066455584a2 0xb9c1818251863a 0x17b428685548aff 0x17b428685388aab)) (q (w 0x15541814595894a 0x178c2de864d0132 0x178437882e70632 0x71a2aac74b094a) (w 0x138410686510302 0x6c3cf4181802e 0x15fc46f864f0296 0x17b42868555067a))) (q (q (w 0x197432785e10de2 0x264180830304fe 0x16f4173874b0c9a 0x236219ec4a50bc6) (w 0xfea2aac2270476 0x103c27f43fb826a 0x146c07f44ff8822 0x43c0ab81be8aff)) (q (w 0x17c625a87668ba3 0x10ba259c4b304c5 0x4542c881bf02c2 0x60640e8180885f) (w 0x187625a81cb09b5 0x14aa081c5350205 0x15b2295c199032a 0xdca317c35f06a2)))) (q (q (q (w 0x156416a437383b6 0xee01d813685ab 0x75c2acc7650b0d 0x10cc45484dd0cbf) (w 0x10cc32f87228cef 0x43c0ef81be8cbf 0x1a4e0d784f08d03 0x11611f804504ad)) (q (w 0xf7a351c15f0281 0x10fc09246ab8802 0x1aae1e786aa8d6b 0x19c4339870d0cf2) (w 0x54e00b81528d7f 0x1ffa0fbc01703ed 0x5c00546c7802e 0x194600b86508017))) (q (q (w 0x420d1c0170345 0x5c00a4011802e 0x1b4e00b8854802b 0xec200bc01710b5) (w 0x2c2bc46d584f2 0x5400885728ddf 0x4437745738016 0x541e646ef802a)) (q (w 0x202c09743cd8016 0x1d6e056887a825f 0xcfa0b3c16709a1 0x441e6433f895e) (w 0x7e40fa8152879b 0x1d9e00c84f08ecb 0x13c23bac22711a9 0x13623cec08b012e))))) (q (q (q (q (w 0xb5c1e1479f889a 0x113423647b789ba 0x1fb613d82548fb7 0x167a3ffc0170419) (w 0x167e173887f06b2 0x202e1be835703d5 0x16a222bc45707f1 0x16a240ec2d905ba)) (q (w 0xe743db482b873a 0x216e22c847c90ab 0x21fe051823b10e9 0x1f6a461c4dd10d5) (w 0x108c01847db900a 0x23560c8858c8063 0x96246fc56304b1 0xdbc37748e5809a))) (q (q (w 0x10c06648e786ce 0x8fc46c48e9815e 0x27604e859e91d7 0x112411e87b910e9) (w 0x1b6c24182a48b3f 0x21f2152c58b047a 0x71a218c431096a 0xb6c1e344b583fe)) (q (w 0x15862b0846a8f73 0x21d6270837d0d71 0x21f61b3836f0b51 0xffa476c3670b51) (w 0xe3c3e5424b8496 0x6cc22b81528f97 0x23be0fb81c70932 0xa92478c2cf0751)))) (q (q (q (w 0x13c410a42a58892 0x1cb44458227044a 0x222e02787ee842b 0x10ba479c2cf0fe5) (w 0x1b82217c72b0dce 0x147429547bb8f76 0x11ba47ac0ff0282 0xe3c3dd48f7888e)) (q (w 0x83c3ba48f9815a 0x1b9c20d8590841f 0x163c2c484d109fa 0xb9c0f5831b0696) (w 0x6fc39885908b13 0x1cc63bc80cc8b23 0xf8a3bac0f90c45 0x83235ac3df0d6a))) (q (q (w 0x143445d48fb8d8e 0x3d43ab861f0b0a 0xb9c3e586310e22 0xd2c3b647578132) (w 0xe5c38547cb86ee 0x19ea47ec0f301da 0x1ae443a82e70eb2 0x27433d475989c2)) (q (w 0x1d94344820c813b 0x1344266843f0972 0x7ac361804b0696 0x26432585890f76) (w 0x22ec30f41eb8cf6 0xe7428680f300ce 0xdbc18085a90b0a 0x7ec0c0834b06ce))))))))) (q (q (q (q (q (q (q (q (w 0x7ac05280ad0c62 0x192c173809d0d72 0x7ae33d87570132 0x6fa2c4c1f70ffd) (w 0x5cc20946898ef2 0x220a47fc4fd0fff 0x23b40c04883873a 0x15523f8c64b0fe2)) (q (w 0xc6438282210676 0x1bc4397872d042a 0x71c29b853f0356 0x1b1c0b981330826) (w 0x1a5c36882e703ae 0x1fc210ac6cb0c96 0x85404e86b91106 0x1eec05280af0152))) (q (q (w 0x1d5c18982fb0662 0x14447c863103f6 0x94204ec67b0132 0x220c28686f1014a) (w 0x16a431a85850af6 0xd9c1b782bb0e0a 0x1ae41e083c50696 0xcc4173837706fa)) (q (w 0x23e4318831305f6 0x1b1c47f858e842b 0x8f40f5831903ae 0x8543dd809d015e) (w 0x1d5c47c863103f6 0x1a5c36882e700a2 0x198c33d80990c96 0x27619e8759067a)))) (q (q (q (w 0x54a0f5c89d002d 0x16c443c42158876 0xf840b1848084a3 0x58c1f0433b829e) (w 0x6b41f84163829e 0x100443743c5835e 0xfc628288ba87c3 0x14de2648491029d)) (q (w 0x172a283c0510a0d 0x1cac209453f8512 0x14fc26445558a0a 0x141e16685068a7f) (w 0x1e1a25ac1330969 0x1c9a0b3c43f02ce 0x634125457b918e 0xb02035c06b00d2))) (q (q (w 0x84c305418d865e 0xb060ac85768497 0x1afa1c4c2ed0711 0x102c0184577897a) (w 0x102e20588708063 0x1062035c18700d5 0xafc43f44198122 0x163e40488c48b0b)) (q (w 0x133426884b90429 0x946128853c842b 0x20aa24ac495038d 0x14e433145b1872e) (w 0x172e08981bc8a73 0x182e1e788b307c1 0x133231ac3770f9d 0x4543cb46bf8922))))) (q (q (q (q (w 0x1b9c2c8472d80a2 0x14e22c8c1150e56 0x6f2397c5910a0a 0x1d5e0d780a91066) (w 0x1c82374c6e90195 0x182c45447218e56 0xb023acc4010866 0x1e8447081ad02ea)) (q (w 0x148c2b185a7037a 0x1424286872b0e42 0x14406888390a0a 0x213a160c4bd022a) (w 0x58c23d8271045e 0x1004219833307be 0xb0436143df879e 0x1a9c18986d707be))) (q (q (w 0xe8c331867b013a 0xdf428386628583 0x21d428342c18582 0xb0426f86d70cc6) (w 0xf7e39786c28583 0xdb4331867b0eb2 0x1cbe270809d0d4e 0x19423acc5910d85)) (q (w 0x16920cfc20d033e 0x43c223871b015e 0x6fc0b98133031e 0x67c0eb86c70406) (w 0x1bc4282872b09c2 0x63e0fd85030e0e 0x87c086841b0b0d 0xb44445883908e6)))) (q (q (q (w 0x12723c3c0510336 0x2dc0e183470106 0xddc03280f301e2 0x67c0c781e70d8e) (w 0x1b44388863103f6 0x1a9c1b684e10d2e 0x20e32586b9013a 0x6ec0f681d7033d)) (q (w 0x2b4381831b0dca 0x187c04180fb071e 0x1bc4395864b0f0e 0x175c2b185030e0e) (w 0x14143ac83cf0a12 0x1a9c35c836d09c2 0x1cbc36b8539013a 0xb0435c86630cf6))) (q (q (w 0x2de03286c68107 0x1d0a078c5950105 0xaf4129887305da 0x23441d7818f8092) (w 0x143437885a301a2 0x128c2f685e10bd6 0x3c4327865d0f52 0x1b1a078c0830626)) (q (w 0x19820e1c1d70ffe 0x6f2160c7a90e4a 0x22aa1a3c8f5035a 0x1b1c0dd87650266) (w 0x54a24ec1d703d2 0x165432645398266 0x13f429283468e5f 0xe7403380f2868f)))))) (q (q (q (q (q (w 0xd9c1b7856e8e87 0x2742ca86528eb3 0x1e5e2ca86568f0f 0x133432881330929) (w 0x3c43cb4651841a 0x14406640f18106 0x194408384948f2f 0x41c0e34651899a)) (q (w 0x426328849d0212 0x106c21f87210c55 0x1884363815310ee 0x4240fd81f903ea) (w 0x13841b680a5015a 0x1ac47e449d8f2e 0x194436384b50932 0x294056862503f6))) (q (q (w 0x18dc270836d0626 0x127624e879700d7 0x2b408481fb0c45 0x127432680cb014a) (w 0x17b427e850d0bc6 0x426270836d0946 0x2b4311804b0c11 0x3e407d80d10196)) (q (w 0x14343c380f10212 0x20e04184a30bda 0x3c61b483710b51 0x1422084c2c708d5) (w 0xd2c431449d91be 0x19461be87248c13 0xf6c1ec82811195 0x122c0db87370f3e)))) (q (q (q (w 0x6fc0de81ad090e 0x98c20f8108836f 0x77c2974109918e 0x8a438e43d983b2) (w 0x19e208ec11d0b5a 0x6cc0e345ad8e4a 0x59e0b385368e3b 0x1be22d5c1150b55)) (q (w 0x85a37cc8dd08ee 0x8bc13a8011002a 0x86c18747378466 0x4400586d3002a) (w 0x88c47546d384ea 0xc623c3c25b04b2 0x1722108c2110426 0xc7c38d85dd053e))) (q (q (w 0xc3c163854a8427 0x177417282ed0ada 0x139c2bf429f8636 0x15fe04880828a97) (w 0x189407c806b019d 0x14404e866b071e 0x1ac07c86248b93 0x172414f806b815a)) (q (w 0x19ac1b680510b0a 0x19e404e86670cea 0x1944337429f8c9a 0x1434378875f053e) (w 0x128c2f685e10bd6 0x19ec0418085011e 0x1b9214fc57f0cf2 0x84c38d831b02fe))))) (q (q (q (q (w 0x23c2e4806b0427 0x193423086670cd6 0x1c1c37885ed0a1a 0x2741f484a30bc2) (w 0x2bc15e881a80d7 0xebc34a879b0b93 0x199c33a808f11a2 0x1ac337837d0c9a)) (q (w 0x17b42f5850d0b46 0x15fc33d829f0946 0x1c1c109406b8106 0xdc437740838de2) (w 0xbb418d421386d2 0xb4a18dc387053f 0xb1c2398471084e 0x1772169c56d0a56))) (q (q (w 0x2062059c4e90166 0x109e46883af0d2a 0x1324357841b0b55 0x214301457f90d6) (w 0x1c6e2c885930c07 0xc462c98311037d 0x134425c843b0b11 0x8dc4564589899a)) (q (w 0x1e5e20d87cc846f 0x6ea3ddc1151021 0x140c39586f10e06 0x2443e6c87b0a0a) (w 0x155406847cf815a 0x1f34057809100a2 0x75c36886970122 0x198c32586c702e6)))) (q (q (q (w 0x14342d388f08aab 0x2441a586631176 0xfc62c883f08f9b 0x182e21984010c15) (w 0x8a411d834f0f0d 0xb3c47982590752 0x2bc209434f809e 0x13f404888210122)) (q (w 0xf721d4c4a50bda 0x1f341f846038c06 0x198c0fd884b0c3e 0x187a1f8c09106fa) (w 0x27c18747cd809a 0x5400580110436 0x1fc621e873704ea 0x67224ec49d01a1))) (q (q (w 0x4f41a781ad02ea 0x158c2d3828d0ba2 0x1424286872b0a46 0x1a24068419d8a0a) (w 0x20e43ab819c869f 0x14408a809101a2 0x1abc3dd86b0833b 0x174633786b90cae)) (q (w 0x104a344c015013d 0x124c2bf47578372 0x1b9c2f684fd0e36 0x87c1ee457f8bc6) (w 0xf76249841b061e 0x15fc0eb84cd09a2 0x178c3738591010a 0x46c47480fc8aff))))))) (q (q (q (q (q (q (w 0x75c36381bf02e6 0x188c08e80f90b12 0x18cc32784190122 0x22e4434411d8cba) (w 0x1c6c2dd84930916 0x162608a86e706da 0x75c43b83dd0999 0xdb42c880850b12)) (q (w 0x2443ab43dd8dce 0x1af40eb86c702e6 0x17d22c4c68b0c82 0x17d625285ed0a1a) (w 0xb6c369800b0d11 0x8141e3830704e2 0x19243b1430786da 0x19cc2ec8641907e))) (q (q (w 0x1926338864d0806 0x1fa2344c38f0f9d 0x17d432b468b809e 0x11f235ec66f0d72) (w 0xace16b87b70566 0x9a61f28269061d 0x1b1c310c4190c41 0xacc23e80f908b2)) (q (w 0x2154310445985ae 0x79c22c8207002e 0x1b1c00b885a840f 0x1cac1ee445983ce) (w 0x45c11483da87bb 0x8563638214822f 0xda61b483710ae9 0x8da1b8c4750785)))) (q (q (q (w 0x164211bc36d005e 0x188636085758122 0x1e521d4c1730751 0x19e425285ed0a1a) (w 0x27a360c66100a2 0x124c11b46d380f6 0xc1c43b84cd0872 0x8141e3430786da)) (q (w 0x14fe266853f0e37 0xc2410e871b0515 0xc1c29f8493046e 0x227c456421d86da) (w 0x8de1b687370fe2 0x2044111815b100d 0xf2c08a834d0b76 0xc1e16b84588517))) (q (q (w 0xa2a29fc06b0d61 0x20fc24682ed089e 0xb14294471b8db6 0xbb4227851b075e) (w 0x1f7436d883f025e 0x193c32e87a9047a 0x17842db86f10626 0xf2c25185eb0b46)) (q (w 0x12f41be871a8eaf 0x1bc42f684fd08c2 0x1b9c44285e10b6e 0x1d5e3ab84a30bc6) (w 0x6723ddc06b0cb5 0x454404888508c2 0x128c2f186e70f76 0xa2a0cec75706fa))))) (q (q (q (q (w 0x8a41c382630d26 0xdd4120871b0502 0x1ac14a86b10ba2 0x1acc32b857f06d2) (w 0x118425e819d0d0e 0x178c37385ed09fa 0x128c2f085b70de2 0x18ac4258618833b)) (q (w 0x7b43ad858910ce 0x13f428686db0dca 0x178438386f10bda 0xdf425185eb0b46) (w 0xa2c03586ba8517 0x6760ce86af0cb2 0x1722145c08f0195 0xebc4688695011e))) (q (q (w 0x143402880d1019e 0x22442f585a30bda 0x1784383881f0de2 0x6741be864d093e) (w 0x15fe042859486eb 0x6760ce83750cdd 0xb141bac35b0761 0x8f415d877a8b93)) (q (w 0x1cdc25184590bd6 0x182c134865b043e 0x124424984b703d2 0x18cc219886b0e46) (w 0x22f4101847c8ba3 0x1c8c21985eb0b46 0x21ac25584d7088e 0xdf425385e10e0e)))) (q (q (q (w 0x18dc22c86ee8c33 0x168c2fb86188c57 0x17de1be84a70bd6 0x1c8c24881e9029d) (w 0x67230cc43310d6 0x1dc20cec6bd0bee 0x122c09c45f7847a 0x4e611e880f07e6)) (q (w 0x16dc2f186e70ff1 0x1a4e2f485d70bc2 0x180e37386030b21 0xb020b2c1650885) (w 0xea436342c18626 0x22440eb881f0c8e 0x1784378870706fa 0x16b41be87250946))) (q (q (w 0xea60ce82c106fa 0xa962c584850549 0x124c19987af0b29 0x168c1d5834b099a) (w 0xdf418984a30bd6 0xb060ce83a90582 0x1f4c20d84050a6d 0x112409c83a987d2)) (q (w 0x175c2db806b0d62 0x178414786af0bd2 0x19bc25085ed09fa 0x67435b81d703d2) (w 0x13c2221c2c10cae 0x4ec046809b025a 0x98c05a810f0d02 0x1f4c463847104fa)))))) (q (q (q (q (q (w 0x17b427e85250892 0x17a42eb85e10e0e 0x112409c808d8942 0xda414a806b0d62) (w 0x13f42db828f0886 0x19bc25085ed0bc2 0x195c3598687097a 0x75c0ce82c10d6e)) (q (w 0x124c301866e8137 0x195c26884cd0836 0x1abc25085e30136 0x150429f40b58582) (w 0x10840d681af003e 0x16ac2dd8593037e 0x1b9c27e86b30d0e 0x17b429287510bc6))) (q (q (w 0x163a00fc1150942 0x11241e5812b118e 0x1d4400f81d90a7e 0x1b9c2f685250d0e) (w 0x12842f087070bc6 0x15ea00fc115052a 0x16ec20f8465035a 0x4e60cc81950b56)) (q (w 0x106404881f3036d 0x4e40ec84f90a86 0x45400f81950332 0x17b427e86b30d0e) (w 0x178438385e30dce 0xda433782950942 0x1adc32b86af016a 0x18a200fc2c1033a)))) (q (q (q (w 0xe3c0f686171092 0x1efc26c81910336 0x1ac35884490752 0x1344266843f0956) (w 0x67416086b70cae 0x7ec42440b58136 0x66c30b84190c52 0x1ac358808d0322)) (q (w 0x175c05a8369052a 0x12842f085e90e0e 0x195c3598687097a 0x26c0ce82c10d6e) (w 0xb0400f866f07a2 0x63c3428872803f 0x1a5446883af104a 0x193c18987a90137))) (q (q (w 0x1bc42f6850d0cba 0x17ac2d185e10e0e 0x4e61658374816b 0x2ca05ac0b50945) (w 0x26a058c5dd0162 0x137c00f409b86fa 0x1b3404d401f8746 0x1bc438382110ca2)) (q (w 0x168c2f6850d0bc2 0x1a1204dc4a70bd6 0xdf404d4047808e 0x5fc121401f803e) (w 0xf3c202409b89ae 0x106c08683e507ce 0x1fcc2398141043e 0xb4a027c19b009e))))) (q (q (q (q (w 0x1982058c5f10162 0x48c1f240b389be 0x95400d81b0831f 0x11c46c419d84b2) (w 0x1b6c45f8387015e 0x15fc18682e510c2 0x1d8c12b8279043e 0x1d7c19980510e9e)) (q (w 0x17842f5850d0de2 0xc4c253823d0bda 0x7c32b86b30d0e 0x196200fc01f0d62) (w 0xdb432685d1023a 0x5c324404789ba 0xf742c4411d8c6e 0x6de26e81e7023a))) (q (q (w 0x133425c85f50239 0x16dc26e836d036e 0x11c2f5875f0bc2 0x143427e85e30dce) (w 0x11e00f84a70bda 0x1cdc16b82070c55 0x13740f48269045e 0x124c24888a90866)) (q (w 0x11c1b688c3096e 0x1cd432c4047803e 0x198424f85e10b6e 0x6de1bb82a4823b) (w 0xf2415d874902cd 0xddc40787750786 0x474152844908a6 0x17a437885b70bae)))) (q (q (q (w 0x198424f84e10bc2 0xdb402384050cb6 0x188433c411d803e 0xddc34683c2840f) (w 0xb44152873508a6 0x8f43b182bb040e 0x16dc37885e306da 0x12842f5875f0bc2)) (q (w 0x19cc2ba86ba840f 0x11c25085e3040e 0x81e08e801f06da 0x4b413187670d69) (w 0x203c1f9840f0792 0x1d8c10f82790146 0x159411e85f70e9e 0x17ac3af85b70de2))) (q (q (w 0x17843838449118e 0x2c2108c6c1094e 0x2b41c480cd012a 0x5b429b40b180a2) (w 0xecc21e829310ee 0xe5c11b87370ae6 0x104a0b6c36d073a 0x75c36381730122)) (q (w 0x13c11f861b033e 0x1a3c1e182bb0ec6 0x3e436486430d8a 0x19cc1b681fb02da) (w 0x18b41c780b0809f 0x1c1c3af85d7009e 0x143429284fd0de2 0x17842f585e90146)))))))) (q (q (q (q (q (q (q (w 0x1b2433984a70bda 0x81c108868f0d8a 0x47400f8047080a 0xf0a00fc01f09c2) (w 0x84139404781ee 0x1ed40a082c7025a 0x1d3c02885f70ec6 0x20dc0de404f847a)) (q (w 0x7cc26c84870906 0x104c0ec84f90a86 0x1c7a058c0910372 0x2f40e3411d8b22) (w 0x17b4286887a817b 0x124423416d893e 0x81e17788ae8373 0x132a00fc06b003d))) (q (q (w 0x4d405e42118336 0x1b5c43a82a4817b 0x198a121c4df0d96 0x15541f84273803e) (w 0x1bb415286310dae 0x90c00f86c306fa 0x7c35c8273003e 0x7c33d801f0d96)) (q (w 0x16e40d08640851f 0x100c1ee82150abe 0xdb400f864b0d86 0xa3c13984dd047a) (w 0x1cd42ba85b884e7 0x7c36186d706da 0x9cc121801f0cc6 0x7c365828f003e)))) (q (q (q (w 0x1602121c01f0cf6 0x45411285b5091a 0xbc4197832484e7 0x3cc05b884a851f) (w 0x11540a640b783f6 0x7cc2a4859a829b 0x50c0a2825f0726 0x3a4065414384c2)) (q (w 0x136440f8143028b 0x17b42f0850d0e0e 0x104433a80910946 0x50e36883a3081a) (w 0x1bd212fc7450601 0xa04216426186fa 0x44c11387188583 0x1fc0e880da8597))) (q (q (w 0x9c417142d381d6 0x1a9c138c26704da 0x5f407588a28667 0xef4199809d0d5a) (w 0xcce1b383c101ee 0x1d7c12c823b0f0d 0x204c2f58087011e 0x230c026869d0946)) (q (w 0x1a84309867f05c6 0xcdc136809d003e 0xaec1b384b704ce 0x3ac0d4832a86d3) (w 0x184c34d804d02fa 0xccc1b482bb04e2 0xd9c1de83c101ee 0xdd602688128353))))) (q (q (q (q (w 0x228c1d4c6150126 0x6a4199836901d6 0xd9c1de83c101ee 0x3ac0be83a881d7) (w 0x3dc0d4833306d2 0x3ae1b383bd0782 0x9320a8c15101b5 0xb4c06d832b001a)) (q (w 0xfe20d4c4cd03a2 0x134423b8475038a 0x6a445182d30d7e 0xef425b826d02fa) (w 0x6a61b383c101d6 0x1aa402682250c71 0xb7c04981a90c2a 0xef415d84b71186))) (q (q (w 0x13320d4c09d06ce 0xb8a0e2c8a305a6 0x99c13681a901f6 0x6a61b383c1077a) (w 0xd9c1e084b70389 0x2b444d41c582fa 0x9c431386130d36 0xf041de80eb01f6)) (q (w 0x7160d481c506ce 0x179c1a481d10df9 0x1a9c1b384b705e6 0xd9c25b81c5099a) (w 0x962075c1a901d6 0x14343af80cf10ba 0x19520d4c5ed0bd6 0xa0e2c81300a2)))) (q (q (q (w 0x204c29880350092 0x2440e240039042 0xd9c3b641c58cda 0x189c07c81c5003e) (w 0x71400f866b0832 0x6fc0ae80de838b 0x12427e851301fa 0x5b440985ed006a)) (q (w 0x1b1c0b98091094a 0x1a8433584cd03ae 0xcbc069867f0c76 0xd9c25b81c502fa) (w 0xcc407540df81d6 0x59207ec0df05f6 0x57621d80f903f6 0x5740b2c1e909a1))) (q (q (w 0x23320aec36704ce 0x99c0a9815d10d6 0x5f406b8367096e 0x3c3aa415d81fa) (w 0x354196815d0012 0x3f417b817d0182 0x12a207ec26704da 0x5760ff81c7030e)) (q (w 0x19b20b6c0a51169 0x11dc22b41738a62 0x5cc19682e3049a 0x3cc0e0806500d2) (w 0x126c04980f90786 0x9b40ae81ab0932 0x75c26481ff013a 0x37c07e816d099a)))))) (q (q (q (q (q (w 0x1a613384b706ce 0x193207ec04b1025 0x4c0a8417380a2 0x61e25b889482a3) (w 0x7063b2882d02a5 0x24c0e2c7831025 0x93444b81c083ff 0x1fc06c8081065a)) (q (w 0x3e40a88187001a 0x12dc0be836704da 0x9c6270839505ee 0x9340e0843b02c9) (w 0x1fc06c8081065a 0x9b41718187001a 0x93203fc2f704ce 0x3406c80810382))) (q (q (w 0x7440c0400d84da 0x23343b2800d01b6 0x220425b82670646 0x5f407583c300fe) (w 0x361ca836709c2 0x3419680bb1129 0xd9c17b817d096e 0x23ea006c4e1072a)) (q (w 0x71a032c0650346 0xb8c3d186f70df2 0xcb401e824d00ca 0x35c0fd80c101e6) (w 0x3417b826704da 0xd9c27083c302fa 0x1a40a8400d872a 0xe540be800d0c96)))) (q (q (q (w 0x19b2006c27109c2 0x189a01ec66b013a 0x27400f803d0832 0xd9c10284cc80d3) (w 0x133203fc4e1096e 0x17b402084fd0386 0x1a0c31e84a51026 0xd9c356866d0122)) (q (w 0x138432a84b70286 0x1e942cf4041801a 0xaec17180650103 0xddc1c783c30c62) (w 0x21ac02886d7054a 0x192c35386cb0486 0x1fc133826d0402 0x1ac04e84cd03ce))) (q (q (w 0x10427084b706ce 0xe5c03440658cc6 0x10404e806501be 0x1d42006c4e1001a) (w 0x8340c888310592 0x1a0434f81fb03ae 0x1ac03481bf037a 0x19fc18981150122)) (q (w 0x13f429286530d42 0x10600f84a30bda 0x196335801f0cf5 0x90c34e80410d4d) (w 0x1384020c06b00ca 0x1f8c219830680ff 0x65405840d789c2 0x16dc3838681011a))))) (q (q (q (q (w 0x17b42f0850d09fa 0x23604884a10832 0x1a94058c7e50d4e 0x12f43ac829501ae) (w 0x1a8433f807f07a2 0x1ac34f80650ca6 0x15bc14a80b081af 0x21ac26486a5087a)) (q (w 0x1ac032869f01ae 0x1fc1e8800d097a 0x138432986a10cfe 0xaec15680808163) (w 0xddc1c783c30c62 0x1b2c36b82a500a2 0x13240f487f10eca 0xdb4331886b099a))) (q (q (w 0x1fc03580b1003e 0x101203fc4e1001a 0x59c10187370566 0x340f484c504d2) (w 0x124c1b684e10922 0x83446a861e8103 0x1b2c36b8765033e 0x20426888a9087e)) (q (w 0x1384035801f06da 0x1a942c686128103 0x8340c881eb0346 0x1efc1c6808c8163) (w 0xf4425e86a50fca 0x178438386a10cfe 0x194329869f0942 0x87c263865e811b)))) (q (q (q (w 0x2440fd85f70162 0x13f43af808d00d2 0x1a9c25085ed0bd6 0x19404086530d3e) (w 0x12ac270831300d6 0x1384020807f0972 0x18ec00f864a8083 0x8f403586ca80cb)) (q (w 0x3ec30f804d0dd6 0xe8c388838f015a 0x1fe0328041003e 0x3e418980690d4d) (w 0x10603f80650082 0xcbc0c6809f0bcd 0x4c31e863b05e2 0x1384197821c80cb))) (q (q (w 0x1ab4048811c80d3 0x1a433686550d52 0x1eda034c4e106da 0x5d40a0407f8732) (w 0x13b408a80510f42 0x244230842f0b82 0xb2401b83468103 0x1443d08229019a)) (q (w 0xf6c14080810d4a 0xa34340848b035a 0x149427e86e70e42 0x12942f685e30a1a) (w 0x1a9c04881150cfe 0x1a4329869d0cd6 0x1a60208143097a 0x1a9c33585f50ca5))))))) (q (q (q (q (q (q (w 0x1f241cc82368103 0x1ab4178832f031a 0xa3c46d8218811b 0xcbc0c682370732) (w 0x204c046409f85e2 0x3404f866d0122 0x27c32a805109c2 0x1a404084e1001a)) (q (w 0x205a020c04100ca 0xabc23e4065844a 0x27404c866c80d3 0x80c42881a28103) (w 0x2042ca86ac811b 0x206020809d0caa 0x83c393819310a5 0xba40dd81d90442))) (q (q (w 0x1a04180848d05d6 0x142439585bd0a46 0xa54068863f0a0a 0x12c34b834b10fa) (w 0x111c3f5409f8132 0x1d8c23783e30472 0x49c3f782d1043e 0x106c36b819b027e)) (q (w 0x43426886bf0e46 0x12c0dd877d03ae 0x2642c886c30e56 0x175c2b1852309c2) (w 0xffc16888f68163 0x10f41e785a9048a 0xb242c386cb0836 0x4340878113024e)))) (q (q (q (w 0x1b5c0cd8211027e 0x1234181821f0cee 0x1a5c29185d70162 0x1b0c2de872b0096) (w 0x27c27080990b22 0x27c28480d0813f 0x19ec04c804b001a 0x10404e81430102)) (q (w 0x10433d809909f6 0x140204fc61f0096 0xe411682cb014e 0x12241e580cd052e) (w 0x157c12d82570916 0x164411282730a0a 0x2c60288099013a 0x14dc0c4847d0809))) (q (q (w 0x1b1c10084950382 0x237426481e703d2 0x1b0c21e84d1011a 0xc8431885a90162) (w 0xf0c1e3839b0732 0x3ec34b804109c2 0x27c33d800d103a 0x4fa046c0810c96)) (q (w 0x14d41ec8129100a 0x1214174824b0376 0x1c1c2918301091a 0x89c110872b0b7a) (w 0x18fc28285030a12 0xa54028809901a2 0x19ec046834b10fa 0x1a5c020809d0286))))) (q (q (q (q (w 0x1da432c408d8cc6 0xd2c04680410e96 0x2343a58040813f 0xc0c20d84f28163) (w 0x75c2de86e709a2 0x89425284450bc6 0x24c058864d0cb2 0x27c046804109c2)) (q (w 0x2c645b832c813f 0x14e206bc4cd0926 0x3661e783ff020e 0x43401988a50161) (w 0x13f432281bf043e 0x101425285ed0bc6 0x79c0f4806101b2 0xa9c00280d703ae))) (q (q (w 0x1fc1e182d90556 0xbec003808d09c2 0x994020809f0126 0x712002c0810732) (w 0x24c046800501f6 0x13f42ac40058082 0x129422285ed043e 0x14c2003c4d103ae)) (q (w 0x67c0eb84c51126 0x2c3b2821b0216 0x10fc13a8011002a 0x7fc07d8007087a) (w 0x23400684e1000a 0x1cbc020809f0126 0x16020808d0126 0x104049872f0119)))) (q (q (q (w 0xce0f8879e800f 0x14c428a81df023d 0x88424682e90ada 0x16f41828301044e) (w 0xa5425285e30a76 0x1c2ca83cd0c9e 0x340a183d106de 0x27c00280930696)) (q (w 0x16020808d013a 0x85a003c3991111 0xd12006c0c30176 0x92a020c425083a) (w 0xc1418080350036 0x193200dc0cb01a2 0xd6335877311c6 0xf6336801f0079))) (q (q (w 0x44443c81590275 0x178c37385ed0a4a 0x1fe21983e080c3 0x672040c27f0fd9) (w 0xe4a046c41d08d2 0x934147409f8e26 0x2ee2e183008163 0x1b8a061c3850e49)) (q (w 0xf0206bc2210846 0xd941e040d9850e 0x2c206fc39501b7 0x71a058c26d072a) (w 0xcb2075c0c103f6 0xd7c06b41078182 0x22c04b84ee8217 0x25e02882348117)))))) (q (q (q (q (w 0x1c9a08ec32f0611 0xd4c0ee81e50fb6 0xc62094c7d906c6 0x130200ec2ed003a) (w 0x4ee151803103ca 0x50e27182df0415 0x7940cb86a30981 0x1d4c0b7812882a3)) (q (w 0x178c379841d095a 0x17a42eb85e10e0e 0x566122814c8253 0xde0218037019d) (w 0x1ee20b2c2450f89 0x78c0df416786d6 0x2b43b7416f8122 0x60613c81b082fb))) (q (q (w 0xbc36983951145 0xbdc1b2832f0616 0x636251867a830f 0x1bba0c9c5a10e66) (w 0x65e1a082a9050e 0x1bba0cdc3650ddd 0x18920cfc2dd05b2 0xb6c37741a38182)) (q (w 0xf1c1ca81c185ae 0x1a2c30741c38782 0x15b420d801c83a3 0x113c15d84e908f2) (w 0x20fc3b18117088e 0x199c2ec874f0852 0x7633983cb0cea 0x3e4307817d0c49)))) (q (q (q (w 0x1b9c00e411781f6 0x1d7c37885e30de6 0x16dc33882410bd6 0x19cc32684a10bc2) (w 0x76189803d0cfa 0x19e40bec41d0d25 0x19342508671003a 0xc4c01e867d0ce6)) (q (w 0x11ac1a588a6803b 0x23402741df8ea6 0x77c33986670bb2 0xddc1c6856d0a9a) (w 0x177c2048379118e 0x12b433a86670cf2 0x1bcc2f68525067a 0x178438386f10bc6))) (w 0x17a42eb85eb0ebe 0xf433e86730942 0x1df8626 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36573179180593774890041364),(2,2072801),(3,77379554463065167384281233),(5,119860593524869),(6,968382232652865668),(8,119860593524871),(10,119860593524883),(11,132503634845858),(13,841883855432555732500256227348),(14,77379812780539735154810932),(15,139102516093015),(17,128450877253388956818538501),(23,990910679573217413),(24,309519165997544756919495245870),(25,1720442135448510495),(26,1477306036330823732),(27,18790801415),(29,126455515504783),(30,139102583201844),(31,999919528296767623),(32,419248647526212502388084480795719975976966),(34,1477228511097069575),(35,77379554490089513994674321),(39,465560782299544047831988056237438648320041),(42,1878056575655616589),(43,14021128846212858519629),(48,13909308957866978517030),(50,1603340847884836949),(52,77380144848943670346965168),(53,16980435031),(63,1139543212379906212),(64,180326148710470),(65,1022572326136232493918474911748),(69,1824004582758588422),(70,6653432572926306143529197095141425),(75,1261054628465025046),(77,945896811228035281817214500927),(78,16979255381),(79,2150173131189928875084353894891550),(80,14021056788617746849869),(81,227056735150159),(88,8486515704233505497222),(89,141304223629352),(90,66526963753000),(91,5192923329040677746770841338822801),(93,102763306898248045389381652),(94,1040435979473903751),(97,66528037576735),(100,153941761490952),(107,114860497212371976095178829),(108,77379554490087315038904480),(109,77379554490088964776173728),(110,549710667369995814319500083332),(111,77379554476576516559511712),(117,118209446723743),(120,1139532216055480440),(126,66523205107729),(127,89471357796387604540751878),(128,1130524467044843668),(129,262474119626695511910847709250),(130,108312969494662),(131,999917328870719647),(132,67798376576657329583401236832008650818),(133,14021056788619625930829),(139,10331190079710032199721),(142,8302025743299115630788),(143,10773348923201055662084),(144,10773348927599370608644),(146,11544076420),(148,13909408043659944566850),(151,108209708004949294739423255),(152,1787960941393371154),(155,126455515504774),(156,193521630584909),(157,556765093148058401712153743597970364252206),(161,1085491220020134033),(162,1261060126694170644),(163,1806001728584532012),(164,16912982191),(165,1842020080779714564),(166,8892375605650516467910),(167,1062977070778040492),(168,940923894979775973805952999432),(169,102266259734690),(172,8892375605650516533455),(173,1603336999258267693),(174,8302034730154854703254),(177,1062977070778040497),(178,8523409190731657134287),(179,77380144799408472895103136),(181,1044961022799544452),(182,10134429781),(183,169333179719716),(184,138554573168781),(185,425993),(190,13909408043659743240233),(192,11953940565911451246596),(194,436900847075622920),(195,123709756727509),(198,3080244),(199,8707894651363544899717),(201,2891828),(203,122610379268148),(205,8302030245798761562164),(206,99143871148965503710101574),(207,1013429776952729652),(209,118207633850398),(212,13909844948905871671304),(216,11953940565911115702276),(218,137454121820307),(219,122603130642519),(220,180326685523973),(224,1085491219885858868),(225,633898146196772226005132902452),(226,9664667668),(232,5313207272768425852969),(239,42540164212942610385954916737342668841),(245,77380587593330981109899426),(251,105014904504479),(254,1265562076852731924),(259,188022797295635),(263,32039855016569794759639046),(264,1333127614860394513),(265,1139532216055480372),(266,9445872508950931685538),(277,1878069770868924493),(278,12027736550504854511622),(294,126457663250566),(296,1391671665398423588),(303,102770058275970783923052564),(304,68725987008565),(305,15053020595190753755202),(309,932334193106534532),(311,14020088513050138107963),(322,1765445692438200350),(325,18790662149),(328,138553499295951),(334,210015110160455),(335,1540282755714834454),(336,123314344747336099095494722),(337,1842030525603495980),(338,62129319952471),(347,72544367720448565267652758),(352,13429734148748914237484),(353,517249969098023311461261407400700556984364),(356,2150190453584401461496005454520324),(362,122407871739043814562168848),(378,508960090380992520),(383,15385147574503101579341),(392,69292256807205571728195901653097193508),(397,188022595969046),(413,77380144848956865963114704),(414,8120885333),(415,126035128804232467466305562),(418,51177306242105847302383458256748167174),(422,13134545706772720951337),(423,270245117116448776),(426,1585320400853270605),(440,633898146713357626210938224800),(441,1387177408666705956),(442,8120336401),(444,1720443784716410974),(445,1585320401255964703),(449,1585320400517718047),(452,188022595969055),(470,1585329197751697495),(482,487301963791058876397327453678848872620036),(486,119860593524776),(492,1819512527668027438),(495,633901773084911481547483586580),(496,1085497268072390820),(503,1612345298024652847),(509,1044962122311188615),(516,13909408048608216727629),(517,279807395833728110513388732462),(522,77380144857966263972266129),(523,1612356293946564646),(531,14611406631727425896514),(534,13429734148748914294828),(536,307046308233595102631970586668),(552,33551491928950896100589612),(553,188023401275423),(556,633901773564598933446817456290),(557,131957436235950),(558,1477240606530576454),(559,131407076245678),(583,1878068121400131634),(586,138001461330070),(590,43985162895368),(600,1711436585125773371),(601,15053097165180512075842),(602,1040429382202810518),(605,138555311210682),(615,1153025970829262897),(626,732948758531360015135107252228),(627,1769950938648330244),(628,1787965337157812228),(629,1711436586065559605),(630,1751958533056086060),(631,1823994134176776196),(632,1842008532686258180),(634,15385147558008749203476),(635,8389304373),(636,1769972931565568044),(638,3547445),(639,227056332455986),(643,508960090515382292),(645,3514649),(646,3547417),(647,68727597809726),(648,3514653),(652,3350821),(654,3252519),(657,3481897),(658,3547433),(659,14352044320389790793794),(660,14499618272979467206722),(661,14610330271413866733609),(662,14794766178158820032578),(663,1819512527466643500),(665,2271892347914856037619194541916176),(666,14942340130748496445506),(672,2150190453584585897409895756611588),(676,3350847),(677,6003845802397697481859374094794756),(678,3252549),(680,3252551),(681,2990405),(685,1711436585126027349),(688,1481746407194722384),(689,3481929),(692,124826092304153396034289690),(693,10331176599156310982664),(694,14610298737421724516418),(696,14647174208971610841094),(699,9334935268403494813748),(700,80273342496820),(702,12138340443856163864596),(705,1477236208819552264),(706,62128246087688),(710,508963388580560913),(714,8120508436),(716,484580037223544979833145699940831188074540),(718,62129319977047),(721,3514721),(722,51177427936563469212387987541813526534),(724,119860593524856),(727,4612194980714644938793),(728,1013432525396369528),(729,23958028296),(731,3383655),(734,3416405),(735,2941209),(739,2271904730338006202848682145497134),(740,23623114829),(741,11363433067675876753413),(745,3121521),(746,3121273),(747,3481969),(748,126449676247092),(749,210015110414430),(751,131956831281204),(754,563017031751532604),(755,9335065929974743187604),(759,77380144799411771899838671),(760,210013029621791),(762,8120606761),(763,1477237308465381417),(766,15790975927630359339028),(768,68727597662268),(771,126457663250575),(772,121504155836510),(773,1139543212379906237),(776,1477242806694608904),(780,9445872508951737442524),(782,210013029638203),(791,119688268305299409180672066),(794,9445746394416664010845),(815,6247616059698279057990599152410644),(820,210013231210558),(836,47832782774303),(840,1531277205727518788),(842,23623114843),(844,80273342496888),(853,1085497268072390852),(867,139100905914530),(871,1531292599561445461),(873,10134659204),(874,1585320401323008069),(877,1540287703718486098),(878,27917623316),(879,210015110283326),(880,1540282755446382614),(883,3416421),(884,423386198426435604),(886,463924093771915295),(887,119860593524788),(888,3383639),(889,3416445),(893,153937332396051),(895,2810137),(896,1013432525395492894),(897,1540282755446104086),(898,1531274456680013844),(899,3383679),(900,169328817643570),(901,14631198875),(902,1067421288924741684),(903,2891897),(904,88518739886110),(906,1860043276791988246),(907,3449173),(910,104466155356310),(911,3407993),(913,9445872508951536042172),(914,66528037576798),(915,262470492037476332793191841836),(916,162730942472228),(917,3416373),(918,454892702778335252),(919,8120598548),(920,169876023050248),(923,1031444175731146949),(924,208915598680117),(925,1477236208819634217),(926,121504424468540),(927,208915598770236),(928,2531625),(929,68009715161141307633746065),(931,3449161),(934,121510263562405),(935,188023401275411),(937,208915598770268),(942,193522435891294),(943,3514697),(944,14020088513050473570349),(945,180325276237865),(946,12819202210),(949,563017029469773877),(951,153934379532305),(952,180324605132841),(953,125350030385204),(954,123705862979614),(955,1477242806694625321),(956,2531609),(959,2695449),(960,14647975849154721423391),(961,1179657),(962,436899746758688776),(963,446468079719961639672241948649216935002116),(964,193520556818517),(965,1711436585461653564),(966,186923486978116),(967,188022595969094),(968,216195324652470280),(969,18791702550),(970,18790916104),(971,1031448570488528965),(972,1013431976379195542),(973,18790817814),(974,1842018981268070406),(975,1720442135448633391),(979,1333121018595975206),(980,117654254510120),(981,1013428127954141332),(982,193520556703775),(983,990910679573217301),(984,9445818464106941358256),(985,26391030841364),(986,162730942472230),(990,1477242804882251784),(992,1531292598487629844),(993,1044962122512515238),(995,118761685827731),(996,8191327264458146873464),(997,77379554454056315707449437),(998,9664659465),(1000,208915598639163),(1001,1657386792527913008),(1002,77379554463065167451390111),(1003,77380144799408473029337248),(1004,14020088513050473963580),(1005,14094969864054763257903),(1006,544992186069606422),(1007,103912238424149),(1008,68727597678654),(1011,3506297),(1018,180327490813969),(1019,9445818464105330507885),(1021,1612345298226036774),(1022,1612345298226176038),(1024,1720443782971244575),(1025,1711436585461653596),(1026,210014908588079),(1029,4612122915425703084052),(1030,180333127974920),(1031,1612349146651181143),(1033,8120336392),(1034,8120352776),(1039,25636462686),(1040,8120352788),(1041,990910129817288852),(1043,14020088513050137993261),(1044,14020088513049668231213),(1047,193520556802079),(1048,1333121018260430853),(1050,10134429704),(1052,216195324518236168),(1053,66525151657992),(1054,66525822746632),(1056,2271899778577775274351287710793772),(1057,116556286402653),(1058,188023401308247),(1061,9445818437715709124753),(1062,138546518958173),(1067,14942340134597927993410),(1068,14610298741271156064322),(1071,1932099771184054313),(1073,66526963810396),(1074,66526963794000),(1075,193520556818449),(1077,9445872513900143747292),(1078,68727597703262),(1081,6936846556150277352341345514569732),(1085,18790916118),(1091,8892344075504718577824),(1094,1220743),(1095,18790662161),(1100,563016481458937918),(1104,1585320401323089951),(1105,999919528296767638),(1108,9335137994716412084412),(1112,10367565622014466637846),(1115,10134429716),(1119,1540287703248683030),(1120,68727597703185),(1123,210014103625815),(1124,1720563081526566943),(1125,262472003526792244406432153644),(1127,1022438075987951764),(1128,193520556818509),(1129,1319590975911280644),(1131,1657386792662081584),(1136,1585447395251560456),(1137,180325276221481),(1138,180325276237841),(1139,1139534415615606836),(1143,596757225156261413453569450134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508838,get4 s2508838 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508838 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec16f85d903a1 0xf24223880e83a3 0x16dc240847902c6 0x1c020b1c4a10bc2) (w 0x1d4c1a583c308a6 0x7440b1841b086a 0x45c00e83d103be 0x178428686f30de2)) (q (w 0x193425085ed0bc6 0xc4c01e867d0ce6 0x1cf41e1401d8cf6 0x23413781f282c7) (w 0xf442ec804f032a 0x17b4292850f067a 0x1d7c37885e30de6 0x15b42a6838f0bd6))) (q (q (w 0xde41c682630a92 0x19d42f08707118e 0x12b433984a50812 0x199c189803d0cfa) (w 0x1934252817d0ce2 0x7427186790bbe 0x19cc189803d0cfa 0x7bc09d401d8cf6)) (q (w 0x12b4131809f03e2 0x2360608798809f 0xea0efc2b10c0d 0xcb424d81c702ba) (w 0x3e406080f303be 0x143c0f6866d0c4a 0x1c1c1bc83770bbe 0x19cc33d84a50bc2)))) (q (q (q (w 0x209c3e9403b8cf2 0xe2c1c880310e4e 0xde401d81f103de 0x102437987070bae) (w 0x143c2f185e10bd2 0x19d433384ad094a 0x19e42ef8673003a 0x1433e403b8cf6)) (q (w 0x66a01dc03b02bb 0xcbc0e187d702ce 0x176c074876e8337 0x17b42f0850d0e0e) (w 0x1433e850f0942 0x189407d860f0c9a 0x70e271819b01f2 0x77e271836d0c31))) (q (q (w 0x7241b1835308a1 0x54420d8017097e 0x1494379847908fe 0x70c2f685e3088e) (w 0x77c33e84ad0942 0x61c30781c10096 0x199c31b819b01f6 0x143a0c3c4e30c9a)) (q (w 0x170422884ed07de 0x122417482c10502 0x12fc18287d103ca 0x24c1b080bb0f82) (w 0x16f425686750cce 0x17842db85e30de6 0x117a05dc4610942 0x2ea0e1c4790342))))) (q (q (q (q (w 0xec0c3866b07a2 0x19ec339801d0cda 0x11640f584808177 0x1c3430c88e705ae) (w 0x118427180bb0cfa 0xee31b83d10076 0x11ec16b814908bd 0x75c260841b0902)) (q (w 0x12842f186f3095a 0x24c07e40bb8cfa 0x19207ec0fb0c1e 0x143c223847b0836) (w 0x138c07e820d03da 0x19625085e30dce 0x7041db803f0161 0x18d42ed403f865e))) (q (q (w 0x11fc20d8447097e 0xcbc0cd803f0902 0x19c405d80650cd6 0x178c37984ad09c6) (w 0x19f425085e10e0e 0xec00e866d000a 0xfe33d86730c9a 0x71c297808b0191)) (q (w 0x49c095812d0222 0x6cc025813f0282 0x19d433386370eca 0x19ac0e486730c9a) (w 0x5c30782090336 0xfc0c881a7034a 0x12842f6850d0a4a 0x74336863709c6)))) (q (q (q (w 0x7633d803b0ce2 0x19e4250817d02b9 0x193401d8671003a 0x96a00ec67b0ce6) (w 0x70c240403b8092 0x12e05c826a807f 0x176a032c19908e5 0x1c72045c50f01d2)) (q (w 0x1b1c0f540b183ea 0x10d435540b98342 0xb418740bb8e6e 0x10dc3a981250696) (w 0x1aac1f1867d0836 0xf3c1f483d10aee 0x15aa016c40108c2 0x14343af82570472))) (q (q (w 0x87c25385ed0bd6 0x10c27440c980a2 0xaec43240e98092 0x5b433541118696) (w 0x19bc1dc836d0656 0xf415381970222 0x239c432866e8257 0x4ae1a582bb0256)) (q (w 0x4ac143829105c1 0x4b606083268257 0x183c195804d1069 0xbdc377819f054e) (w 0x65c09583b9025a 0x7ec079412d850e 0xab4307888f014a 0xeec1b286ef033e)))))) (q (q (q (q (q (w 0xcf43358287032e 0x19b424f85ed0a1a 0xeb43374141825a 0x127c2f585a30282) (w 0x19e41a5812d0cda 0x50641a832a825b 0x19b40b6c0ad1029 0xb64307804d0282)) (q (w 0x4b43128197054e 0x228a096c12b0772 0x24c19e866d116e 0x4b437783650cd6) (w 0xa1c0cb812b0772 0x17ac3af88e48257 0x19b4192849f0472 0xd941a1866b067a))) (q (q (w 0xee416f81c10c1e 0x4ae09581970576 0x19ec09581110cdd 0x4ae21b86aa8223) (w 0x4b61cf83a10ddd 0xcaa05cc4df0171 0x5061bb83850346 0x5620bec44d0a5d)) (q (w 0x26c26d41598802 0x61e01c88148137 0x65e01e88c10cf9 0x33c03b808f09e1) (w 0x8520cdc26301a2 0x18dc1ae867d09be 0x138c20a419f8696 0x182433d41a1834e)))) (q (q (q (w 0xdac37741a386ee 0xd040d1866f0732 0x19320d1c2f10616 0xc340d1867b0192) (w 0x18740f940c985e2 0x12b426d85db02fe 0x19ea0d1c5350a8e 0x32404281b38e5e)) (q (w 0x70e05287988193 0x4a425041df9042 0x13a442c84268253 0x33c02180870b92) (w 0x143433a86670516 0x129c2f585a30bda 0x19ec197866f0366 0x84c41140438192))) (q (q (w 0x4f41ea87530cfa 0x1fec33982450c9a 0x41c1d2821f0302 0xdc01c825904ae) (w 0x2164312854d09d2 0xbec33a8667070a 0x1494286808505e2 0x16dc2f186f30bda)) (q (w 0x31447080770bc2 0x17ac3af85a30086 0xcbc33781b3094e 0x208a01bc0c90cf6) (w 0xd2c2748039101a 0x19d433383ab084e 0xdc064832f0cde 0x31403b8085011e))))) (q (q (q (q (w 0x17ac3af85a30086 0xde33d81b3094e 0x2052021c1f9033d 0x1a540cd40778156) (w 0x1934028879b0156 0x199c33a85ed0a1a 0x129c3d688d1057a 0x316436867c811f)) (q (w 0xdc1bb8193011d 0x324197866f0cf6 0x13240c48494811f 0x137c21c821508fa) (w 0xd2c0d38043018a 0x64c433860f0c6e 0x4b433d83770642 0xaec01b808f0c4a))) (q (q (w 0xcbc33782cd0cf2 0xcbc33783ab0192 0xdc0c983770192 0xdc1bb8193075e) (w 0xde064832f0cde 0x15b4021c2bd0705 0x23e05380ab09d2 0xff41ff83cf080d)) (q (w 0x119c11c813f024e 0x31602888e304ae 0x3262ed843109ad 0xf5416085530301) (w 0x4ba096c02102be 0x1bc418f83190912 0x16c149412f8b6e 0x14441d405b8462)))) (q (q (q (w 0x64e12483fa8313 0x6c4000802101fd 0x14a4293851b0a9e 0x19ec19e866c8003) (w 0xd4419f419b8cd6 0xdac1e6419f85d2 0x3ec00341b386ca 0x1aac3a6807e800f)) (q (w 0x15c431741e58866 0xc410784bf04ae 0x29c05580e5033e 0x112c2268173019e) (w 0x12b42ed86df06f2 0x143419e86670cea 0x1d7c2f186f30bda 0x178438385f10bd6))) (q (q (w 0x68c2604031894a 0x95c12c822108c6 0xbfc29441738896 0xcb411682e50aae) (w 0x67c0b982390072 0x3e41cd80ef01a6 0x1433e80310c4a 0x19d40f684d509a6)) (q (w 0x178c379833d0cce 0x17ac3af85e10e0e 0x29417d819b094a 0x1ed2018c44b07d2) (w 0x49c326855b08ca 0x125c17f83ff013e 0x19d4312810705ca 0x111c37983a30cce))))))) (q (q (q (q (q (q (w 0x18bc06b403986ee 0x8b42ab85510a52 0x8e401c838b00ee 0x66c19e86670cea) (w 0x16f42f6852505f6 0x112422585e30de6 0x1b7c25684610bbe 0xe625285e10e0e)) (q (w 0x12fc32682fd0b29 0xe412b825908c6 0x1d7c2f186f3095a 0xe60ae84a50bd6) (w 0x177c01c8031019d 0x12942f6850d08c2 0x1d4c13e845c8063 0x1d7c2f186f30102))) (q (q (w 0x176a01cc49f0bd6 0x16a203bc6df02fe 0x23206bc36506d6 0x3dc3a1408d8736) (w 0x536200814c82bb 0x68a0b9c4df08b1 0x60c037417f903e 0x123a037c07500e6)) (q (w 0x26a039c4ff0206 0x12cc2e78263070e 0x98c256813a8207 0x12bc19c84c28277) (w 0x66e16283548307 0x1f520cfc1e30e11 0x116a06cc39b01b2 0x91c07982b90316)))) (q (q (q (w 0xa642ed40bf817e 0x233c1f1418b8536 0x199400f86528347 0x9640c08256803f) (w 0x36e1cb80da8303 0xb9c45f86ff012d 0x7a619e86d883cf 0x7ae17b839f020d)) (q (w 0x1cfa0c2c0510309 0x1bcc373842b02b6 0x7d61ae867c82b7 0x1cfc29981511081) (w 0x5fc09782590372 0x13a429286f30e0e 0x2b4057851d01d2 0x15b42f685e30bc2))) (q (q (w 0xe4227849f0fba 0xf433e86670cea 0xbbc17684850626 0x4be244823d07da) (w 0x129c335885f0bd5 0x1433782cd006e 0x54633e867b007a 0x5fe33e80370079)) (q (w 0x19ec33386750251 0xfac030412982a2 0xe4c2ed809b08a2 0x12b42e685970f02) (w 0xa5c29a852d0ada 0x160c11586cf0e76 0x4a43338675067a 0x17b428683a300a2))))) (q (q (q (q (w 0x178438385e30b7a 0x19ec25285eb0ebe 0x6e40ad854080c3 0x17641e5874f0ffa) (w 0x54633386750ce6 0xe4081814b019d 0x1e1a0fcc6670cea 0x13c4081825d00ae)) (q (w 0x88c02b883c83ff 0x52c04380cc80af 0x8fc114808783fe 0x17b4286876311c6) (w 0x15c08185eb0ebe 0x1442f186e70de6 0x7fe25285e10e0e 0x7e6127822903f1))) (q (q (w 0x19d402b80870205 0xa8a043c6670e0e 0x21c41888051052 0x40c0ff81f9008a) (w 0x19d4256815107d2 0x16dc37885250cce 0x17ac3af85e10e0e 0x19ac01b866d00ae)) (q (w 0x4a42f6850d00c2 0x12942f186e70de6 0x96202bc0510cf6 0x19b402b823b0316) (w 0x1d7c030866b006e 0x12942f085eb0e0e 0x156a02bc0510cf6 0x1862e28263085a)))) (q (q (q (w 0x19ec431806b03e9 0x1d8c326408786fa 0x1c1c3af829d0316 0x1ac33e85e10bd6) (w 0x19ea0a8c67b0946 0xcdc0e0416d82da 0x106c141847d0b8e 0x72c25880170c02)) (q (w 0x111c2a481f30392 0x26c03b85db0b9e 0x12b433386750c6e 0x1c1c2f186f30cf6) (w 0x26e33c84e30bc2 0xbcc338821f0059 0xaec0e081ff11c6 0x19ac1f486670cea))) (q (q (w 0x178c3798679067a 0x19bc25185eb0ebe 0x193433d806b0cfa 0xddc04d86de805b) (w 0x1440b6802d0786 0x19e41f484e3022e 0x1c1c2f6850d0c9a 0x19f433784a30bc2)) (q (w 0xb60a8867b00d6 0x106c1e784010675 0x15c27187530ce2 0x17942f181dd0de6) (w 0x19f4256864d0946 0xd2c088867b00d6 0xb63378679005a 0x3340e680790261)))))) (q (q (q (q (q (w 0xc5418b856d00e6 0x176c46384d90812 0x19d411c83ff088e 0x19f425683e90cce) (w 0x17b428685e300d6 0x19c41e785e10e0e 0xe43c7800080af 0x1392000c0510312)) (q (w 0x111c062802111a6 0x118433382070bb6 0x1d7c2f087070de2 0x14409e81290bd6) (w 0x19f424f85ed0a4a 0x33a03cc67b00d6 0x15c0938079062e 0x1440948001047e))) (q (q (w 0x149437880a30c9a 0x127c2f685e10a1a 0x19f41f486670cea 0xb433d833d00d6) (w 0x22c40a4001810e 0x30409588ee805b 0x15dc33e802d0c4a 0x1c1c3af8257043e)) (q (w 0x129402885e10bd6 0xfa431b87c30472 0x1004230864d0cf6 0x48c1f040578ce2) (w 0xbe421a8579029e 0x5640f581070dde 0x1e61e784010326 0x1e431280930289)))) (q (q (q (w 0x143438385db06ee 0x19ac25185ed0bc2 0x1f1a03cc67b006e 0x79408288a9066a) (w 0xfa42bb807f0c16 0xf3c200819308c2 0x1e428740878ce2 0x15c1fa80870cfa)) (q (w 0x111c338867b006e 0x6640a080c880af 0x11ac11c8221032a 0xb343bb861111ae) (w 0x19ac33a866f066a 0xada03cc051006e 0x7b41bb86250182 0x19f428785db005a))) (q (q (w 0x14403c800501fa 0x17a4383875f0bae 0x19e425285e10bd6 0xdc335844700ae) (w 0x193433d80010cda 0x27c19b870a80af 0x3ac11c8763057e 0xf3c333867507fe)) (q (w 0x18941d1866d0c9a 0x11a42ad809e810f 0x1e5c235408b857e 0x4f4086808b11c6) (w 0x3bc04381270f6a 0x7b41bb86250182 0x176c01683a301fa 0x199c33a80790a1e))))) (q (q (q (q (w 0x17b42928051079e 0x17ac3af85e10e0e 0x42c32685e90bae 0x12942f185bd0de6) (w 0x19b401b866b0ce2 0x144018402d8cf6 0x15c33c864d005a 0x433680370cd6)) (q (w 0x8e40a0402d8cf6 0xcd41ab877710c6 0x1d7c326802d0cde 0xdc33584a50bd6) (w 0x19e433d80010cda 0x139428c82a0805b 0xffc0a08127074e 0x18442258239044e))) (q (q (w 0xcd403c82cd0eee 0xb433e80050cde 0xf3c33386750cf2 0x17b4292864d00a2) (w 0x168c3af85e10e0e 0x12942f485d70bd6 0xdc335867100ae 0xb633d80010cda)) (q (w 0x19f428c818b00c1 0x884113807f0242 0x1d8c12b810d02aa 0x49c11c813d027e) (w 0x118420083f907ee 0x1bcc383875f005a 0x178c2f085eb0a4a 0x15c25280510bda)))) (q (q (q (w 0x199c33a8671079e 0x433680370cd6 0x8b2016c64d0cf6 0xc62b68551030e) (w 0x1cec3678771052e 0x1d7c2de822500a2 0x12942f1822b0bd6 0x19ac1f486670cea)) (q (w 0x15e33d866d006e 0xa5c2de86910061 0xc625285e300aa 0x1dc401880050cdd) (w 0x19f43b9803500a2 0x12942f5875f00ae 0x19ac326802d07a2 0x19d4000866d006e))) (q (q (w 0x633d83e90cce 0x34406780ab0f39 0x1bec131856d01d2 0xdec0cd8043005b) (w 0xd609786da8063 0xf433e835d1141 0x19ec387867b0626 0x14342d18030807b)) (q (w 0x19d40c685ed0bd6 0x19b401b866b0cce 0xd643354031807a 0xb3c0cb83b1006e) (w 0x189433d80f50c1e 0xf62f585a30062 0xd641ae817f0cd5 0xcd419540438cf6)))))))) (q (q (q (q (q (q (q (w 0x3cc0338063049a 0xdf433680370182 0xec41bb82cf0c1e 0xe8c00080430756) (w 0x168c018862503f6 0x19ec251803d0bd6 0x4b40c887288063 0xd2c0eb84bf041a)) (q (w 0xf625683c302c6 0x1d8c01e83770069 0xcf4230823d0bee 0x178c379852503a2) (w 0x1d7c2f085b70de2 0x143408b81fb0bd6 0x19f433984a10bda 0x19bc271864d000a))) (q (q (w 0xd633d80010062 0x1bc401a84530c49 0x433984a10bc2 0xd4401640358cf6) (w 0xb6333867506be 0x106c04981a10389 0x111c227802d097e 0x17b428684ad0bb6)) (q (w 0x178438385e30de6 0x19f400086730942 0x19ac33d866f000a 0xc401a866d006e) (w 0x28411088e2807b 0x193420183d11082 0xb426184bf02c2 0x19d401e83910716)))) (q (q (q (w 0x143425684610cce 0x178c37985bd0bda 0x425085eb0ebe 0x19ec33780050cfa) (w 0xd433680370cd6 0x49c058402d8062 0x5e0c88017027e 0x14400b87df0419)) (q (w 0x18940fd80c10c9a 0x14942718637005a 0x1433e84a10bda 0xdc335867b0cde) (w 0x5e01880350cda 0x3ec04983750c1d 0x19ec018866f002e 0xd433680370cd6))) (q (q (w 0x19bc000801c802f 0xc7a00bc0170062 0x101400e402d815a 0x400b80310cde) (w 0x5e21280648003 0x1e5200ec32f01bd 0x67a018c19f0ef2 0x67a01ac0910e62)) (q (w 0x5ba01bc5050e56 0x3b201ec41b04a2 0x67a021c0ef056a 0x78c3444055891a) (w 0x1cfc0af81be80af 0x13e4142406183c2 0x6ec044834480cb 0x454395831080f3))))) (q (q (q (q (w 0x21e1c2850680ff 0x12ea044c7610585 0x1cdc184408b83a6 0xd6436a801a8137) (w 0x6e32e80930f1a 0x198433188990cb5 0x46c20585988127 0x1432b80010cd2)) (q (w 0x178c373865d0c9e 0x198c25085e10e0e 0x1c9a04fc44b089a 0x56c19c83d704fe) (w 0x27c3328803083a 0x1bcc373865d0c9e 0x113433184a10bc6 0xf5423584d50896))) (q (q (w 0xc0de81d907a6 0x24412a819d035e 0x6a4000823901d2 0x4e442c854d020e) (w 0xb3417d865d0c9e 0x17b427e80c30c46 0x175c2f585a30ebe 0xddc331849f0bd2)) (q (w 0x27e3d482f106fa 0x6e1c0801b0ca5 0x5f200fc33d003d 0x1d843ec810903b6) (w 0x102413140a1895a 0x14bc03b844d070e 0x145c050811f06e6 0x17b427e814b09de)))) (q (q (q (w 0x17a42eb85e10e0e 0x1bcc3b080af0152 0x5ba050c4ad0bc6 0x1dc18b82570042) (w 0x1d7c38385ed09fa 0x2c602485e10bd6 0x1f8418b80391195 0xe60a3854503e6)) (q (w 0x76c25881ad0081 0x1d8405080b10072 0x178c37985ed09fa 0x12b424f85e10146) (w 0x405780a9015a 0xe6331865d0c9e 0x106226880508e1 0x76c0d6878b00f1))) (q (q (w 0x1cfa03cc4ad0ec2 0x2860eb82030fee 0xbd2026c04d0f29 0x2542e540b180a2) (w 0xe2c1c8804e812b 0xcbc178809a809f 0x1e27180068137 0x97a04ec09d03d1)) (q (w 0x13d2061c72b0b7a 0x1b62062c1e306ba 0x6541ec40c984c2 0x1834026800081bf) (w 0xb7c050820c81d3 0x7b407481a701f6 0x138c2ed86df088e 0x17b4286875d0cae)))))) (q (q (q (q (q (w 0x178438385e30de6 0x7c25185eb0b46 0xbc43d780ca8143 0x3ae0d980a5065e) (w 0x143444780070c19 0x29419784a70bda 0x129c2f6850d01d6 0x3ae07b83be800f)) (q (w 0x1e0a076c0070f31 0xca207bc2570286 0xc2410f80f70472 0x1c07683990366) (w 0x17ac3af832f05e2 0xcc2974007894e 0x1433284ad00c2 0x2ac053804909de))) (q (q (w 0x17c4000887b1026 0x13f4286864f0cba 0x1c1c2f186f30bda 0x1c33084a70bc2) (w 0x70c0654033810a 0x17b4286803306ee 0x3aa019c085094e 0x1fd412a860d0576)) (q (w 0xcac11c8309043e 0xbc41cd8793014a 0x1860d98661065e 0x143403080330c45) (w 0x129c2f5875f0bda 0xbc40d9830b000e 0x2fc0254033865e 0x13c311815d00ce)))) (q (q (q (w 0x11241bc81ed0812 0x197407d8093095a 0xc4c1d1864f0c66 0x178438385e30de6) (w 0xb6432d83990cc2 0x87c11987f50c1a 0xd2c40186590f56 0x1bcc2f386650616)) (q (w 0x129c2f5875f0bc6 0xcc0b280070cc2 0x77a003c2f1065e 0x1c04280330732) (w 0x7c0f18000800f 0x171a019c0070caa 0x7bc016823b0276 0x114c464838f03e2))) (q (q (w 0x7ca016c8010712 0x4ea025c1030a92 0xb40258039053e 0x1bcc2f086f10e0e) (w 0x193c00f84a30bc6 0x12e11e823b0cba 0x3a433082df110d 0x12c1bb81830276)) (q (w 0x1dd41a585ed0a1a 0x12b42618283005a 0x1bc438380330e7e 0x128c2f186f30bc2) (w 0x8ec32e864f003e 0x2025c0070caa 0x17b427e81cd0e12 0x332027c4a30066))))) (q (q (q (q (w 0x10400082530122 0x17a42eb85ed0a1a 0x17843838077062e 0x195400f84a3095a) (w 0xb7c0b14041800e 0x3a4020866109c6 0x13c025807706ee 0xb43ba85ed0a1a)) (q (w 0x1cfc25684c30506 0x178437887070066 0x7c25185e30de6 0x197432780070caa) (w 0xf0c16f80e88083 0x12e271834b06ee 0x1dd42f6850d0142 0x1c1c39f8283005a))) (q (q (w 0x1784378865d0c9e 0x1bcc25680330986 0x195400f84a30bc6 0x154000404f800e) (w 0x17b427e8039063a 0x7c25185e10de2 0x198201cc0070caa 0x1060208039009e)) (q (w 0x4297823f00f1 0x1984212844d0072 0x60c1c6804b0a6a 0x1dd402086df09b2) (w 0x1cfc2618283005a 0x1bc438384ad0066 0x178428684fd0de6 0x7c25185ed0bc6)))) (q (q (q (w 0x193c32e80070caa 0x1c05a8656800f 0x1c39c8656803f 0x212a016c5d50002) (w 0x75c33080b303f6 0x134048860d0006 0x1c92001c6230c9e 0xce0038657013e)) (q (w 0x199400f80e30005 0x128c2f6850d005a 0x188a001c0330002 0x172434a8003011e) (w 0x20842f580490b46 0x404884a31026 0x1c32b864f0cba 0xb7c02340038cc6))) (q (q (w 0x1427b8664800f 0x7e00186530002 0xb64028175082d 0x168c3c480030035) (w 0x194c2f685eb0a1a 0x128c00f86570006 0x1c7c33140038cc6 0x6c2de80028037)) (q (w 0x6e015805e8007 0x1a6200fc0910161 0x244068850b0fce 0xae000800300a2) (w 0x272019c2650175 0x5e401640398ed6 0x10626f8722805b 0x11e21a822f07cd))))))) (q (q (q (q (q (q (w 0x1ef2024c2f10239 0x3ba025c61f0f9a 0x13e32581f7036e 0x1614422802d0111) (w 0x10f436c84ad0b1a 0x1a5c36882770836 0x1ec027806e805b 0x3ec015805300fa)) (q (w 0x1ab40b588cf111a 0x940d1404f8092 0x174c2604025804e 0x112425681e308da) (w 0x13c01280750322 0x1436c80fb0002 0xb400040258d96 0x1bcc37885b70e0e))) (q (q (w 0x187c025855f0aba 0x110436b8405004a 0x106c21a828902e2 0x14028823d04ca) (w 0x12435686cb0006 0x842012c36b045e 0x159c1f38525021a 0x187c230804b080a)) (q (w 0x233c014805e804f 0xfb200dc01b07ca 0x111c1e4804d0b7e 0x5a423e83e50002) (w 0x138c149801b034a 0x187c01386d705b6 0x1ab43658003047a 0x941b5822f0092)))) (q (q (q (w 0x71c0a481368037 0x69c369820d111a 0x101424c88cf09c6 0x3ec00283e707ca) (w 0xa4c02e8765024a 0x9400d82dd00b6 0x6e1b5822f0c96 0x49c1da84cf0f65)) (q (w 0x40424a80ef010a 0x7ec04584bb03aa 0x14ac04887b2804b 0x63a013c6d10392) (w 0x13a401381530882 0x4d4099802b0032 0x1a5c325822f024e 0x6d413380330dae))) (q (q (w 0xdc0684027879e 0x6ac24d830f010a 0x7ec0128027038e 0x2bc05487110c62) (w 0x1441d180a5015a 0x1ab4000806b0db2 0x6c1b5822f0092 0xc540c0402584ce)) (q (w 0x14404a807310e6 0x15b42a686f10e56 0x5dc0bd8790804f 0x9c0d6852f0f3e) (w 0x158c3b0831b0a6a 0x142437986f10e0e 0x9406785050a06 0xbec13b84ad0b0a))))) (q (q (q (q (w 0xfa434b86d107a2 0x14413380330dae 0x124356806b0db2 0x400d836b045e) (w 0x39c26d40258006 0x6ec070848701ca 0xa601786d2804f 0x1a2016c731037d)) (q (w 0xaa41964033854e 0x1261cc85ee806f 0x54008800b0055 0x2a008c1670017) (w 0x3e406c80db0fae 0x74008400b865e 0xaa008c32f0fae 0x260098009001e))) (q (q (w 0xc2a007c45f0f61 0x1442d940138052 0xdc0b94015869a 0x8cc39b800d0066) (w 0x2e4435865f096e 0xbc41a580410866 0x41c318400d8012 0x141c043823906ee)) (q (w 0x158c00686d70eee 0x34428285090e56 0x2441ef82f100a2 0x672006c6b90696) (w 0x41c2a685630472 0x18c41bb88590a12 0xb34043850701a2 0x1a5c36883d100a2)))) (q (q (q (w 0x37a00ec2f105f6 0x141c41c834f10ae 0x1b0c08a809100a2 0x24434b86d1003a) (w 0x3426f86d706b6 0x840d8400d8d72 0x210c0068002803b 0x3635c884d0d72)) (q (w 0xbc41a5802f0f91 0x1b641b086a7065e 0x26a010c00d000a 0x84014c3950732) (w 0x1b641b086a70696 0xea010c00d000a 0x16bc361402b844e 0xc010803383c6))) (q (q (w 0x3400286d90dae 0x4c44680dc8043 0x24178802f0616 0x45401e803e8027) (w 0xa41db86c30806 0x1436c86cb0026 0x138c19780490022 0x4e19780128023)) (q (w 0x152c02c82290045 0x14f406380a70156 0x1fc0b785050a42 0x4c01486c3022a) (w 0x18c430f801107d2 0xcbc00581430092 0xd8404881e30d4e 0x1436c86970696)))))) (q (q (q (q (q (w 0x84001805109c6 0xb3c3c2400b801a 0x7a006c61f0f9a 0x1b5c00186b90016) (w 0x3d406080b68023 0x1b6441784df0c62 0x141428680c50b4e 0x1440c280d106ee)) (q (w 0x44001800b001a 0x3600480910d72 0x13f43188027018d 0x144430285ff011a) (w 0x17f427a84c30a16 0x12b4006800b03c6 0x24400680050db2 0x13dc353400b80a2))) (q (q (w 0x3400286d90016 0x2600481728017 0xa006c0c30db9 0x34353400b8016) (w 0xb2429187a6801b 0x1cb411481570a12 0x541a7883901a2 0x132008c051022a)) (q (w 0x8f430f804b0efe 0x4e00586ad0d96 0x14365859d0d71 0x5600586ad00d6) (w 0x18c2d480d50d31 0x3cc0ae80ef0032 0x6634b80a50296 0x98c00c88b10199)))) (q (q (q (w 0x1a5c04883630026 0x1ab4365823d0da2 0x158404040138016 0x4a00cc28304f6) (w 0xaa009c6b90036 0xaec10781130afa 0xefc05780a90296 0x1a9c198809903ce)) (q (w 0x7ec00c82630026 0xce41c786310e22 0x8f415286b906ee 0x1a5c365859d0892) (w 0x1b642c2834b0da2 0x14400586ad002a 0x13a42b180448027 0x6bc2848113003a))) (q (q (w 0x14401a80cd005a 0x662a681e30122 0x44c0b7874101fd 0x147400c80af0296) (w 0xd4c1b1856d04c6 0x1442c282fb00a2 0x2c35683d107d2 0x6e36b86970da2)) (q (w 0x4c00d80390d4d 0x1ab400a86d9095a 0xcc001800b0dae 0x1b5c00180150db2) (w 0x1b5c00a86d88027 0x64089814a802b 0x1ab434b800302de 0x98c2ff84fd0016))))) (q (q (q (q (w 0x28c36886970ada 0x2c35686d70be6 0x16bc001401985f6 0x130c00c80150dae) (w 0x660098015095a 0x5c11f80910b49 0x1a5c3ed80030ec6 0x1c1c2ff84fd0da2)) (q (w 0x175c2fc87470be6 0x1ab425684c30bf6 0x1b5c16384230016 0x5e00980150032) (w 0x5c35380990e09 0x1ab426185f90e2e 0x5425680130016 0x5c0f18014802f))) (q (q (w 0x139c08c816e802f 0x2bc0f980650a86 0x81c36f8077039e 0x1c1c2b4831b0712) (w 0x17fc2f984fd0de2 0xe1c25686d10d2e 0x13ac00586ad05da 0x5c00a84ad0026)) (q (w 0x140c24687148027 0x2c37486ac802b 0x1435c809106fa 0x33200bc00b0d5a) (w 0xc0288035002a 0x1b6400586ad0122 0x1ab4365823d002e 0x1ac06440158016)))) (q (q (q (w 0x5400bc00b0d5a 0xfdc06b83708033 0x10041e7814d07c2 0xc741bb86c30472) (w 0x1234381810d022a 0x1b64009819f02de 0x1cac00586ad00d6 0x33428186f10a0a)) (q (w 0x138c00180510122 0x5400c86b90e22 0x202a00ac0e30026 0x2c356809d0132) (w 0xc043e586e08033 0x141428185bd0de2 0x1c442718003012e 0x26417380190d72))) (q (q (w 0x4c35680150d4e 0x197a00ac00b01c6 0x212c10f800901e2 0x158c219861f0bee) (w 0x1b0c15d82cf0e56 0x4424e85050a12 0x1a5c26f809101a2 0x8f40fd80130da2)) (q (w 0xc028800b0d5a 0x2c35680c90d96 0x16dc1e24009802e 0x140c2458113021e) (w 0x1440268031069e 0x3a008c1e30122 0x69c42584030292 0x1c0a185b1004a))))))))) (q (q (q (q (w 0x4430f815d01ae 0x4c27186d10d2e 0x1b2c11e80050db2 0x132007c00b0d5a) (w 0x187c069834b03fa 0xe740ae80430786 0x46048801305ae 0x100407980470b61)) (q (w 0x2f425a86c300da 0xd3c0d5810d022a 0x78c04880130062 0x96c11d82d4802f) (w 0x3fc11481b90a3e 0x14f429185630a96 0x94361811502de 0x1c0a185b104ee))) (q (q (w 0x4406b801700e2 0x14400783e903c6 0x1427186d90006 0x1a5c00486b90e22) (w 0x294071801308c2 0x540fd80a9015e 0x32003c00b0d5a 0x27404c81e306c2)) (q (w 0xc00586ad0d4e 0x1bb40014007800e 0x1ab400386310d96 0x25404140098016) (w 0x140c39586f10e06 0xfa4001879b0a0a 0x4c23086970012 0x1c318837f015a)))) (q (w 0x18c2004c00b0d5a 0x2c356800700ae 0x2435c80050db2 0x80030bea) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h92 h96 h122 h123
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2508838 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 (R u92 Z1633 92) 96),Z2674,Z3880⟩,⟨(R u65 Z449 65),(R u37 Z1911 37),Z2911,Z4082⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2140 u44 44) u58 58),Z3427,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1156 85),(R u63 Z2390 63),Z3712,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u36 Z1723 36),Z2766,Z3962⟩,⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R u37 Z1971 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4118⟩,⟨Z908,Z2203,Z3509,Z908⟩,⟨(R u96 Z1217 96),Z2426,Z3760,(R u96 Z1217 96)⟩⟩,⟨⟨(R u12 Z149 12),Z1785,Z2798,Z4002⟩,⟨(R u91 Z557 91),(R u36 Z2018 36),(R (R Z3180 u58 58) u64 64),Z4144⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z2304 101),Z3570,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2484,Z3810,(R u92 (R u91 Z1369 91) 92)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u37 Z1885 37),Z2859,(R Z4030 u84 84)⟩,⟨(R (R u14 Z694 14) u16 16),(R Z2058 u100 100),(R u96 Z3306 96),(R (R u14 Z694 14) u16 16)⟩,⟨(R u21 Z1085 21),(R u14 Z2348 14),Z3654,(R u21 Z1085 21)⟩,⟨Z1518,(R Z2589 u122 122),Z3858,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 (R u92 Z1649 92) 96),Z2700,Z3897⟩,⟨(R u12 Z462 12),(R u101 Z1934 101),(R u57 Z2926 57),Z4086⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2164 u122 122),Z3436,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1168 85),Z2395,Z3718,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u36 Z1728 36),Z2770,Z3972⟩,⟨(R u12 Z516 12),(R u101 Z1986 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4125⟩,⟨Z942,(R Z2220 u123 123),Z3519,Z942⟩,⟨(R Z1231 u84 84),(R (R Z2457 u16 16) u44 44),Z3773,(R Z1231 u84 84)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1811,(R u63 Z2811 63),(R Z4011 u124 124)⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u36 Z2024 36),(R Z3205 u122 122),Z4150⟩,⟨(R u85 Z1060 85),Z2325,Z3612,(R u85 Z1060 85)⟩,⟨Z1447,Z2488,Z3821,Z1447⟩⟩,⟨⟨Z343,(R u101 Z1892 101),Z2875,(R Z4037 u90 90)⟩,⟨Z743,(R u57 Z2070 57),Z3321,Z743⟩,⟨(R u85 Z1108 85),Z2361,Z3661,(R u85 Z1108 85)⟩,⟨(R u96 Z1541 96),Z2594,Z3862,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3905⟩,⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1941 101),(R u121 Z2939 121),Z4090⟩,⟨Z896,(R Z2169 u122 122),Z3456,Z896⟩,⟨Z1182,(R u63 Z2402 63),Z3733,Z1182⟩⟩,⟨⟨(R u65 Z71 65),Z1756,Z2778,(R Z3978 u124 124)⟩,⟨Z525,(R u101 Z1997 101),(R u57 Z3112 57),Z4134⟩,⟨(R Z962 u27 27),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3525,(R Z962 u27 27)⟩,⟨(R Z1256 u27 27),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3780,(R Z1256 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z1822 36),(R u63 Z2824 63),(R Z4021 u84 84)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u36 Z2030 36),(R Z3210 u122 122),(R Z4156 u124 124)⟩,⟨(R u85 Z1069 85),Z2335,Z3635,(R u85 Z1069 85)⟩,⟨(R u85 Z1481 85),Z2541,Z3826,(R u85 Z1481 85)⟩⟩,⟨⟨Z353,(R u101 Z1898 101),(R (R Z2884 u52 52) u64 64),(R Z4042 u90 90)⟩,⟨Z774,(R u121 Z2093 121),Z3327,Z774⟩,⟨(R u85 Z1112 85),Z2372,Z3668,(R u85 Z1112 85)⟩,⟨(R u63 Z1573 63),(R (R Z2618 u52 52) u59 59),Z3868,(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨(R u12 Z475 12),(R u37 Z1960 37),(R u121 Z2943 121),(R Z4098 u124 124)⟩,⟨Z900,(R (R Z2191 u44 44) u59 59),Z3496,Z900⟩,⟨Z1195,Z2413,Z3756,Z1195⟩⟩,⟨⟨(R u1 Z103 1),Z1765,Z2793,Z3992⟩,⟨Z551,Z2009,(R u121 Z3138 121),(R Z4138 u124 124)⟩,⟨Z990,(R u37 Z2278 37),Z3564,Z990⟩,⟨(R (R Z1310 u28 28) u58 58),Z2472,Z3786,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u14 Z258 14),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2842,(R Z4026 u84 84)⟩,⟨Z663,Z2046,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4165 u124 124)⟩,⟨(R u21 Z1080 21),(R u14 Z2342 14),Z3645,(R u21 Z1080 21)⟩,⟨(R u14 Z1506 14),(R (R Z2563 u52 52) u58 58),Z3830,(R u14 Z1506 14)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1906 37),Z2906,(R Z4046 u90 90)⟩,⟨(R u96 Z813 96),(R u121 Z2106 121),Z3334,(R u96 Z813 96)⟩,⟨(R u21 Z1133 21),(R u63 Z2385 63),Z3694,(R u21 Z1133 21)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z2642 u123 123),Z3876,(R u96 (R u91 Z1584 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 (R u92 Z1643 92) 96),(R (R (R Z2697 u84 84) u100 100) u124 124),Z3881⟩,⟨(R u65 Z450 65),(R u37 Z1913 37),(R u57 Z2923 57),Z4083⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2141 u44 44) u58 58),Z3432,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1158 85),Z2391,Z3713,(R u85 Z1158 85)⟩⟩,⟨⟨Z61,(R u36 Z1724 36),Z2767,(R Z3963 u84 84)⟩,⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R u37 Z1974 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4119⟩,⟨Z928,Z2205,Z3512,Z928⟩,⟨(R u96 Z1222 96),Z2435,Z3762,(R u96 Z1222 96)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1791,Z2802,Z4004⟩,⟨(R u91 Z558 91),Z2019,(R (R Z3181 u58 58) u64 64),(R Z4145 u124 124)⟩,⟨(R u21 Z1052 21),(R u101 Z2307 101),Z3608,(R u21 Z1052 21)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z2485,Z3816,(R u92 (R u91 Z1370 91) 92)⟩⟩,⟨⟨Z331,(R u37 (R Z1888 u5 5) 37),Z2862,(R (R Z4031 u84 84) u124 124)⟩,⟨Z724,(R Z2060 u100 100),(R u96 Z3310 96),Z724⟩,⟨(R u85 Z1103 85),(R u14 Z2349 14),Z3656,(R u85 Z1103 85)⟩,⟨(R u14 Z1519 14),(R Z2591 u122 122),Z3859,(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 (R u92 Z1650 92) 96),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u12 Z463 12),(R u101 Z1936 101),(R u57 Z2927 57),Z4087⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2166 u122 122),Z3437,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1170 85),(R u63 Z2398 63),Z3719,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1729,Z2771,Z3973⟩,⟨(R u12 Z517 12),(R u101 Z1987 101),Z3105,Z4128⟩,⟨Z943,(R Z2221 u123 123),Z3521,Z943⟩,⟨Z1235,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3774,Z1235⟩⟩,⟨⟨(R u12 Z158 12),(R Z1813 u100 100),(R u63 Z2814 63),(R Z4012 u124 124)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z2025,(R Z3206 u122 122),(R Z4151 u124 124)⟩,⟨(R u85 Z1064 85),Z2329,Z3613,(R u85 Z1064 85)⟩,⟨(R u21 Z1449 21),(R u57 Z2490 57),Z3823,(R u21 Z1449 21)⟩⟩,⟨⟨Z346,(R u101 Z1894 101),(R (R Z2880 u52 52) u64 64),(R Z4039 u90 90)⟩,⟨Z751,(R u57 Z2074 57),Z3322,Z751⟩,⟨(R u85 Z1109 85),Z2366,Z3663,(R u85 Z1109 85)⟩,⟨(R (R Z1551 u78 78) u90 90),Z2613,Z3863,(R (R Z1551 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨(R u14 (R u12 Z472 12) 14),Z1957,(R u121 Z2940 121),Z4092⟩,⟨Z897,Z2170,Z3458,Z897⟩,⟨Z1188,Z2404,Z3735,Z1188⟩⟩,⟨⟨Z87,Z1758,Z2790,(R Z3982 u84 84)⟩,⟨Z530,(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63),Z4135⟩,⟨(R u91 Z980 91),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3545,(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2466,Z3782,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u36 Z1825 36),Z2829,(R Z4023 u84 84)⟩,⟨Z618,Z2031,(R u63 Z3226 63),(R Z4157 u124 124)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u14 Z2339 14),Z3639,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1482 85),Z2551,Z3827,(R u85 Z1482 85)⟩⟩,⟨⟨Z401,(R u101 Z1901 101),(R (R Z2885 u52 52) u64 64),(R Z4043 u90 90)⟩,⟨Z775,(R u121 Z2096 121),Z3328,Z775⟩,⟨Z1129,(R Z2377 u78 78),Z3670,Z1129⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z2619 u52 52) u59 59),Z3873,(R (R Z1574 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1703 65) 101),Z2753,Z3911⟩,⟨(R u14 Z476 14),(R u37 Z1961 37),(R u121 Z2944 121),Z4114⟩,⟨Z901,(R (R Z2193 u44 44) u59 59),Z3500,Z901⟩,⟨Z1201,Z2415,Z3757,Z1201⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1770 36),Z2794,Z3996⟩,⟨(R u91 Z554 91),Z2011,(R Z3155 u127 127),Z4141⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z2284 37),Z3566,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2476,Z3787,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z286,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2854 u127 127),(R Z4027 u84 84)⟩,⟨(R (R Z665 u69 69) u78 78),Z2051,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z665 u69 69) u78 78)⟩,⟨(R u21 Z1081 21),(R u14 Z2344 14),Z3651,(R u21 Z1081 21)⟩,⟨Z1507,(R (R Z2565 u52 52) u58 58),Z3833,Z1507⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1907 37),Z2907,(R (R Z4047 u90 90) u124 124)⟩,⟨(R u96 Z823 96),Z2117,Z3337,(R u96 Z823 96)⟩,⟨(R u21 Z1140 21),Z2386,Z3707,(R u21 Z1140 21)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z2644 u123 123),Z3877,(R u96 (R u91 Z1585 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1644 92) 96),(R (R (R Z2698 u84 84) u100 100) u124 124),Z3882⟩,⟨Z459,(R u101 Z1932 101),(R u57 Z2924 57),Z4084⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2143 u44 44) u58 58),Z3433,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1166 85),(R u63 Z2392 63),Z3715,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u36 Z1726 36),Z2768,(R Z3964 u90 90)⟩,⟨Z512,Z1983,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4120⟩,⟨(R (R Z930 u84 84) u90 90),(R Z2217 u123 123),Z3515,(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 Z1223 96),Z2437,Z3763,(R u96 Z1223 96)⟩⟩,⟨⟨(R u36 Z151 36),Z1808,Z2803,Z4008⟩,⟨(R u12 Z567 12),(R u36 Z2022 36),Z3193,Z4148⟩,⟨(R u21 Z1057 21),(R u101 Z2320 101),Z3610,(R u21 Z1057 21)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2486,Z3817,(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨Z334,(R u101 Z1889 101),Z2863,(R Z4032 u84 84)⟩,⟨Z736,Z2064,(R (R Z3311 u124 124) u127 127),Z736⟩,⟨(R u85 Z1106 85),Z2356,Z3658,(R u85 Z1106 85)⟩,⟨(R u14 Z1520 14),(R Z2592 u122 122),Z3860,(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1656 96),(R u37 (R u21 Z2716 21) 37),(R Z3900 u84 84)⟩,⟨(R u14 Z465 14),(R u101 Z1937 101),(R u57 Z2928 57),Z4088⟩,⟨Z883,(R Z2167 u122 122),Z3439,Z883⟩,⟨(R u85 Z1171 85),(R u63 Z2399 63),Z3721,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1737,Z2776,Z3974⟩,⟨(R u12 Z519 12),(R u101 Z1988 101),(R u63 (R u57 Z3106 57) 63),(R Z4130 u124 124)⟩,⟨Z946,(R Z2222 u123 123),Z3522,Z946⟩,⟨(R u57 Z1242 57),(R (R Z2459 u16 16) u64 64),Z3776,(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1814 u100 100),(R u63 Z2815 63),(R (R Z4017 u84 84) u90 90)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z2028 36),(R Z3207 u122 122),Z4154⟩,⟨(R u85 Z1066 85),Z2330,Z3620,(R u85 Z1066 85)⟩,⟨(R u21 Z1458 21),Z2511,Z3824,(R u21 Z1458 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1895 101),(R (R Z2881 u52 52) u64 64),(R Z4040 u90 90)⟩,⟨Z771,(R u57 Z2076 57),Z3323,Z771⟩,⟨(R u85 Z1110 85),Z2367,Z3665,(R u85 Z1110 85)⟩,⟨Z1553,(R (R Z2615 u52 52) u59 59),Z3864,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R u12 Z473 12),Z1958,(R u121 Z2941 121),Z4094⟩,⟨Z898,Z2181,Z3491,Z898⟩,⟨Z1189,Z2409,Z3752,Z1189⟩⟩,⟨⟨(R u1 Z90 1),(R Z1760 u100 100),Z2791,(R Z3983 u90 90)⟩,⟨(R Z538 u27 27),(R u101 Z1999 101),(R u63 (R u57 Z3118 57) 63),Z4136⟩,⟨(R u91 Z982 91),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3557,(R u91 Z982 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2467,Z3783,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2838,(R Z4024 u84 84)⟩,⟨Z657,Z2035,(R u63 Z3231 63),Z4159⟩,⟨(R u21 Z1077 21),Z2340,Z3641,(R u21 Z1077 21)⟩,⟨(R u85 Z1493 85),Z2560,Z3828,(R u85 Z1493 85)⟩⟩,⟨⟨Z405,(R u101 (R Z1904 u69 69) 101),Z2888,(R Z4044 u90 90)⟩,⟨(R u96 Z811 96),(R u121 Z2100 121),Z3331,(R u96 Z811 96)⟩,⟨(R u21 Z1130 21),(R Z2379 u78 78),Z3680,(R u21 Z1130 21)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z2639,Z3874,(R u96 (R u91 Z1580 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1704 65) 101),Z2764,Z3913⟩,⟨(R u14 Z478 14),(R u37 Z1969 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4116⟩,⟨Z903,(R (R Z2194 u44 44) u59 59),Z3501,Z903⟩,⟨(R Z1206 u32 32),Z2417,Z3758,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1773 36),Z2796,Z3998⟩,⟨(R u91 Z555 91),(R u36 Z2016 36),Z3158,Z4142⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z2287 37),Z3568,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2482,Z3789,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z289,(R u37 Z1875 37),(R Z2856 u127 127),(R Z4028 u84 84)⟩,⟨(R (R Z669 u69 69) u78 78),Z2052,Z3304,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1082 21),(R u14 Z2345 14),Z3652,(R u21 Z1082 21)⟩,⟨(R u14 Z1510 14),(R (R Z2567 u52 52) u58 58),Z3835,(R u14 Z1510 14)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1908 37),Z2909,(R Z4048 u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2135,Z3339,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1142 21),(R u63 Z2388 63),Z3708,(R u21 Z1142 21)⟩,⟨(R u96 Z1587 96),(R Z2645 u123 123),Z3878,(R u96 Z1587 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1646 96),(R (R (R Z2699 u84 84) u100 100) u124 124),Z3883⟩,⟨(R u14 (R u12 Z460 12) 14),(R u101 Z1933 101),(R u57 Z2925 57),Z4085⟩,⟨(R u85 (R u65 Z868 65) 85),Z2154,Z3434,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1167 85),(R u63 Z2394 63),Z3716,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u36 Z1727 36),Z2769,Z3970⟩,⟨(R u12 Z513 12),(R u101 Z1985 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4121 u124 124)⟩,⟨Z936,(R Z2219 u123 123),Z3517,Z936⟩,⟨(R u96 Z1228 96),(R (R Z2456 u44 44) u64 64),Z3764,(R u96 Z1228 96)⟩⟩,⟨⟨(R u12 Z155 12),Z1809,Z2806,Z4010⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u36 Z2023 36),Z3194,Z4149⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2322 101),Z3611,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2487,Z3820,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨Z335,(R u101 Z1891 101),Z2869,(R Z4036 u90 90)⟩,⟨Z737,(R u57 Z2067 57),Z3319,Z737⟩,⟨(R u85 Z1107 85),Z2358,Z3660,(R u85 Z1107 85)⟩,⟨(R u96 Z1530 96),(R Z2593 u122 122),Z3861,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),(R Z3901 u90 90)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4089⟩,⟨Z894,(R Z2168 u122 122),Z3452,Z894⟩,⟨Z1180,(R u63 Z2401 63),Z3724,Z1180⟩⟩,⟨⟨(R u65 Z70 65),Z1755,Z2777,Z3976⟩,⟨(R u12 Z521 12),(R u101 Z1996 101),(R u57 Z3111 57),Z4133⟩,⟨(R Z957 u27 27),Z2250,Z3524,(R Z957 u27 27)⟩,⟨(R u57 Z1245 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3778,(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1819 36),(R u63 Z2823 63),(R Z4020 u84 84)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u36 Z2029 36),(R Z3209 u122 122),Z4155⟩,⟨(R u85 Z1068 85),(R u14 Z2333 14),Z3632,(R u85 Z1068 85)⟩,⟨(R u21 Z1461 21),(R u121 Z2516 121),Z3825,(R u21 Z1461 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1896 101),(R Z2882 u52 52),(R Z4041 u90 90)⟩,⟨Z773,(R u57 Z2080 57),Z3325,Z773⟩,⟨(R u85 Z1111 85),Z2369,Z3666,(R u85 Z1111 85)⟩,⟨(R u63 Z1569 63),(R (R Z2616 u52 52) u59 59),Z3866,(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨(R u12 Z474 12),(R u37 Z1959 37),(R u121 Z2942 121),(R Z4097 u124 124)⟩,⟨Z899,Z2188,Z3495,Z899⟩,⟨Z1194,Z2412,Z3754,Z1194⟩⟩,⟨⟨(R u1 Z102 1),(R Z1761 u100 100),Z2792,(R Z3984 u90 90)⟩,⟨(R u91 Z550 91),(R u101 Z2000 101),(R u121 Z3137 121),Z4137⟩,⟨(R Z985 u84 84),Z2276,Z3563,(R Z985 u84 84)⟩,⟨Z1293,Z2470,Z3784,Z1293⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2839,(R Z4025 u84 84)⟩,⟨Z660,Z2045,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4162 u124 124)⟩,⟨(R u21 Z1078 21),Z2341,Z3644,(R u21 Z1078 21)⟩,⟨Z1500,(R (R Z2562 u52 52) u58 58),Z3829,Z1500⟩⟩,⟨⟨(R u1 Z408 1),Z1905,Z2897,(R Z4045 u90 90)⟩,⟨Z812,(R u121 Z2102 121),Z3333,Z812⟩,⟨(R u21 Z1131 21),Z2382,Z3689,(R u21 Z1131 21)⟩,⟨(R u96 Z1582 96),(R Z2641 u123 123),Z3875,(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,Z2765,(R Z3915 u124 124)⟩,⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R u37 Z1970 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4117⟩,⟨Z906,(R (R Z2195 u44 44) u59 59),Z3505,Z906⟩,⟨(R u96 Z1216 96),Z2421,Z3759,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1774 36),Z2797,Z4000⟩,⟨Z556,(R u36 Z2017 36),(R (R Z3179 u58 58) u64 64),Z4143⟩,⟨(R (R Z1014 u28 28) u52 52),Z2299,Z3569,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2483,Z3792,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u37 Z1880 37),(R Z2858 u127 127),(R Z4029 u84 84)⟩,⟨(R (R u14 Z692 14) u16 16),Z2057,(R u96 Z3305 96),(R (R u14 Z692 14) u16 16)⟩,⟨(R u21 Z1083 21),Z2346,Z3653,(R u21 Z1083 21)⟩,⟨(R u14 Z1517 14),(R Z2588 u122 122),Z3854,(R u14 Z1517 14)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1910 37),Z2910,Z4081⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2138 u44 44) u58 58),Z3341,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),Z2389,Z3710,(R u21 Z1144 21)⟩,⟨(R u91 Z1596 91),(R Z2646 u123 123),Z3879,(R u91 Z1596 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
