import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2733713 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 9298167940976811278492) (lf 3342667)) (node (lf 9887797121270329483268) (lf 12685058205) (lf 860263) (lf 9663963152)) (node (lf 47832447049751) (lf 1794255) (lf 206716307144808) (lf 1597475)) (node (lf 53328528777233) (lf 14698602707) (lf 3293463) (lf 15772336214))) (node (node (lf 1409392645) (lf 16174686381) (lf 1008928926708973774) (lf 3440993)) (node (lf 7674638247921714299016) (lf 103366442483872) (lf 2056427) (lf 10939990040)) (node (lf 88520954929289) (lf 14832738501) (lf 68726792364093) (lf 16643981347)) (node (lf 1351843) (lf 972895731106496662) (lf 3227943) (lf 16912449636))) (node (node (lf 2617434119) (lf 93091568025196665124454420) (lf 1013431976714764496) (lf 3260781)) (node (lf 29138736029701) (lf 112163408068740) (lf 16040911055) (lf 98966515908636)) (node (lf 10404368998033204142098) (lf 16040730831) (lf 3162371) (lf 548918)) (node (lf 3691307015) (lf 6241869851) (lf 3375413) (lf 3691307015))) (node (node (lf 1140924421) (lf 16711622809) (lf 1892455) (lf 3449251)) (node (lf 12147990677) (lf 12101532530699875680264) (lf 13651140117477859147826) (lf 442398)) (node (lf 8117414157133615890572) (lf 123709085573265) (lf 3383707) (lf 1597540)) (node (lf 483375) (lf 53332555702301) (lf 3350935) (lf 483375)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 53332690001999) (lf 3473751)) (node (lf 95118293082253) (lf 16980091037) (lf 991337) (lf 9664225296)) (node (lf 118207768879239) (lf 1053962173398220994) (lf 16712007864) (lf 14362632278)) (node (lf 10805813393) (lf 120960776290452) (lf 3473689) (lf 15033204832))) (node (node (lf 78582687194285503361908741) (lf 3691421747) (lf 70925010329633) (lf 3375461)) (node (lf 1812111379) (lf 680003) (lf 13429720636300764741676) (lf 13087473688)) (node (lf 101715094446217) (lf 14832738445) (lf 114852675792889672121417788) (lf 12080037940)) (node (lf 1351717) (lf 16711885015) (lf 3457321) (lf 136354877866086))) (node (node (lf 10134560903) (lf 846777897163571348) (lf 1013430876934635680) (lf 3211631)) (node (lf 86321931657363) (lf 5839052807) (lf 1085498367919390896) (lf 117658213859356)) (node (lf 18143888236565) (lf 13893165199) (lf 3252619) (lf 819254)) (node (lf 11208507526) (lf 8255135771) (lf 3522869) (lf 11208507526))) (node (node (lf 1677860873) (lf 8254873627) (lf 13208337187768711561254) (lf 3187075)) (node (lf 17044108140563) (lf 630851) (lf 1728691) (lf 15033171998)) (node (lf 86441664234464075638292494) (lf 132505178579089) (lf 3260685) (lf 1597547)) (node (lf 1417379) (lf 139103322218715) (lf 3211591) (lf 1417379)))) (node (node (node (lf 1597575) (lf 3288719375) (lf 12913148743045081579550) (lf 3391835)) (node (lf 43432789811215) (lf 1548465) (lf 1925227) (lf 126453501706256)) (node (lf 18143619768341) (lf 7315529805) (lf 2056315) (lf 1335396)) (node (lf 123705863905425) (lf 1761367) (lf 3244315) (lf 16107962464))) (node (node (lf 11074117765) (lf 3691405331) (lf 12986944728738600452128) (lf 3539301)) (node (lf 12013707411) (lf 1728707) (lf 132507057627309) (lf 126454038577176)) (node (lf 7969822190145161576596) (lf 7449747535) (lf 139105000063164) (lf 123157382692916)) (node (lf 6778429477) (lf 136903762043033) (lf 3244331) (lf 16643981419))) (node (node (lf 11208417415) (lf 30239992635415) (lf 59930162520133) (lf 3342703)) (node (lf 12147925139) (lf 127008023044231) (lf 958547) (lf 10469859356)) (node (lf 51129237020685) (lf 8781650092566125265038) (lf 3318163) (lf 1966134)) (node (lf 3288637449) (lf 16846135515) (lf 3506487) (lf 3288637449))) (node (node (lf 84122371432583) (lf 68723570860085) (lf 1071984270166769830) (lf 3441021)) (node (lf 30238650343447) (lf 876623) (lf 8121131061) (lf 1925150)) (node (lf 1318945) (lf 1728595) (lf 3522833) (lf 16643981379)) (node (lf 3288703013) (lf 16980386013) (lf 3424585) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 3288719377) (lf 15101321431) (lf 3244383)) (node (lf 82209907356971112272592904) (lf 1450145) (lf 1007723) (lf 138548129792016)) (node (lf 1261025489527685140) (lf 7315496973) (lf 16980599003) (lf 1335403)) (node (lf 303139) (lf 1540278906820018198) (lf 3359007) (lf 876644))) (node (node (lf 1105927) (lf 11363464594523139899412) (lf 123710025212065) (lf 3539303)) (node (lf 29138736029715) (lf 6778560517) (lf 1957999) (lf 138548666662936)) (node (lf 17044376608787) (lf 5302181903) (lf 16779165918) (lf 15772057652)) (node (lf 98967120789636) (lf 136904298930329) (lf 3211569) (lf 16644964472))) (node (node (lf 1140924423) (lf 170427993604118) (lf 107598678076773038304280644) (lf 3252619)) (node (lf 10268876933) (lf 4765294601) (lf 1007667) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 6510223437) (lf 3482023) (lf 14362894422)) (node (lf 1333122667527831560) (lf 1810525) (lf 3195197) (lf 1333122667527831560))) (node (node (lf 1155085) (lf 68723570810909) (lf 7047274597) (lf 3342721)) (node (lf 47832447000599) (lf 1695949) (lf 2039929) (lf 12080021539)) (node (lf 53328528793625) (lf 12470404365078690807826) (lf 3162391) (lf 123159664394326)) (node (lf 7315365933) (lf 16980353229) (lf 3162443) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440767492) (lf 12684992677) (lf 1826911) (lf 3178833)) (node (lf 9887797121271134814221) (lf 16980091061) (lf 8121032805) (lf 10939924496)) (node (lf 47832446984199) (lf 1925327) (lf 206716776947816) (lf 1335363)) (node (lf 53328528744465) (lf 14430134419) (lf 3375385) (lf 16107880534))) (node (node (lf 2483200005) (lf 132503030833297) (lf 1843297) (lf 3490145)) (node (lf 7674638256168252850316) (lf 1597507) (lf 1941613) (lf 98966247473176)) (node (lf 101715631349911) (lf 15906480325) (lf 114852675792889672658419804) (lf 16644333688)) (node (lf 1368227) (lf 999917878962077846) (lf 3309863) (lf 15435915366))) (node (node (lf 4764917767) (lf 11363716799950764670996) (lf 1013431976714764448) (lf 3309933)) (node (lf 29139004465157) (lf 1630279) (lf 1080995317913796814) (lf 10469425180)) (node (lf 10404369013426501148690) (lf 14027448463) (lf 3187075) (lf 1597494)) (node (lf 6912663591) (lf 6376087635) (lf 3391797) (lf 6912663591))) (node (node (lf 1677795333) (lf 136351858458776) (lf 13208364209916567371846) (lf 3473785)) (node (lf 12147925125) (lf 1477237857080344584) (lf 2056419) (lf 548894)) (node (lf 17044242358287) (lf 132505178595473) (lf 3178765) (lf 15435874371)) (node (lf 876591) (lf 68725987057693) (lf 3547567) (lf 876591)))) (node (node (node (lf 1597573) (lf 15906218125) (lf 53332690001951) (lf 3490135)) (node (lf 112710479126669) (lf 103915996946589) (lf 136905372803303) (lf 13087408144)) (node (lf 83573018345606) (lf 1679437) (lf 16711876792) (lf 15033172003)) (node (lf 123705863938193) (lf 118761350267028) (lf 3490073) (lf 126458870415456))) (node (node (lf 10000343173) (lf 3959857203) (lf 53332555735073) (lf 3391845)) (node (lf 3422724115) (lf 811075) (lf 13429788191944845393964) (lf 117657945423896)) (node (lf 119309428007049) (lf 15906480269) (lf 114852565098911132447113276) (lf 12080144436)) (node (lf 3557138469) (lf 14564384921) (lf 3522857) (lf 138553901154406))) (node (node (lf 11208302727) (lf 828761849185206420) (lf 1859683) (lf 3244399)) (node (lf 99516071190675) (lf 56630687883271) (lf 1085498367650955440) (lf 123155772080156)) (node (lf 33537051025429) (lf 16040845519) (lf 3260675) (lf 15435874358)) (node (lf 3288653861) (lf 104576584825608357357961242) (lf 3359031) (lf 3288653861))) (node (node (lf 1677860873) (lf 11585104750433446281242) (lf 131407277777095) (lf 3219847)) (node (lf 30238247673875) (lf 745549) (lf 137454121795762) (lf 819230)) (node (lf 10551960966121102983190) (lf 132506252353681) (lf 3260687) (lf 1925315)) (node (lf 1925293) (lf 16980353243) (lf 3227975) (lf 1925293)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 123710025195735) (lf 3277149)) (node (lf 9961593105864873598982) (lf 1548449) (lf 893035) (lf 15771762704)) (node (lf 13745439023113) (lf 6241755205) (lf 8389615707) (lf 15435874339)) (node (lf 15100813465) (lf 52232641372183) (lf 3277083) (lf 136354475212896))) (node (node (lf 13221601413) (lf 12148170899) (lf 12987084341976450695200) (lf 3359079)) (node (lf 10403111059) (lf 1859779) (lf 139104127393965) (lf 15771828248)) (node (lf 7969822186296669536392) (lf 5436465167) (lf 139104999932092) (lf 12080414772)) (node (lf 6778298373) (lf 16711950553) (lf 3309867) (lf 16644923512))) (node (node (lf 13355901063) (lf 170427993702438) (lf 59930162520101) (lf 3482023)) (node (lf 86321931657349) (lf 963883583311200390) (lf 958515) (lf 15771861020)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3326211) (lf 16643981366)) (node (lf 1333122667527847972) (lf 14832853147) (lf 3522871) (lf 1333122667527847972))) (node (node (lf 84122371432581) (lf 68723570860061) (lf 1071983720075411622) (lf 3539325)) (node (lf 47830836387863) (lf 745539) (lf 8389566565) (lf 1966110)) (node (lf 18144022470681) (lf 6107619411) (lf 3178773) (lf 16644595832)) (node (lf 4094042157) (lf 15101304989) (lf 3457353) (lf 4094042157)))) (node (node (node (lf 872488965) (lf 3288702993) (lf 15101321423) (lf 3277151)) (node (lf 82209907429036952849072136) (lf 12685090993) (lf 1941739) (lf 85772107743256)) (node (lf 1261021641035644936) (lf 14027432133) (lf 2056411) (lf 1925283)) (node (lf 319523) (lf 1540282755446259734) (lf 3522847) (lf 1925220))) (node (node (lf 1543577607) (lf 11363716799950764785700) (lf 123710025179345) (lf 3178861)) (node (lf 29139004465171) (lf 55530505150469) (lf 1648378493627121710) (lf 10469228572)) (node (lf 32437673631771) (lf 7449862223) (lf 70926889590881) (lf 16107601972)) (node (lf 1368103) (lf 1117015867454570648) (lf 3244337) (lf 16913399932))) (node (node (lf 1677795335) (lf 12416622745) (lf 107598678076773038304280612) (lf 3375481)) (node (lf 12147957909) (lf 5436399625) (lf 811091) (lf 286750)) (node (lf 8117288054694580748428) (lf 6510223377) (lf 3514795) (lf 15033172035)) (node (lf 483373) (lf 68725987057755) (lf 3244349) (lf 483373))) (node (node (lf 15944059559941) (lf 11658617006051033448476) (lf 7047274597) (lf 83572547584016)) (node (lf 30238650327059) (lf 1794253) (lf 1693423836756607080) (lf 12080930868)) (node (lf 53328528793617) (lf 1761491) (lf 3211543) (lf 14362116182)) (node (lf 7315234829) (lf 14832738461) (lf 3195211) (lf 7315234829))))) (node (node (node (node (lf 1106053) (lf 11611185293) (lf 53332690034775) (lf 3162451)) (node (lf 9887797121271134789636) (lf 12684992669) (lf 8121032805) (lf 98965710602256)) (node (lf 84023517546408279781031942) (lf 1794243) (lf 136904835801273) (lf 1597603)) (node (lf 88521223381137) (lf 14832836757) (lf 3408153) (lf 136353804124246))) (node (node (lf 4630683653) (lf 16174686353) (lf 53332690051153) (lf 3514795)) (node (lf 7674638256168252833928) (lf 565315) (lf 68726792429645) (lf 10200989720)) (node (lf 119307817394327) (lf 13758931085) (lf 114852675792889672658419772) (lf 16912449571)) (node (lf 1466531) (lf 999917328870719638) (lf 3375401) (lf 15772467302))) (node (node (lf 4765048839) (lf 99517816152213) (lf 1013431976714698912) (lf 3342701)) (node (lf 10182728842672787832836) (lf 5839118407) (lf 1085498367919587536) (lf 10469531676)) (node (lf 14631002258) (lf 14966972615) (lf 3195139) (lf 14362001462)) (node (lf 6912532487) (lf 8255168603) (lf 3473717) (lf 6912532487))) (node (node (lf 1677795333) (lf 4094124083) (lf 13208364209916567371814) (lf 3506553)) (node (lf 6641530511650192507012) (lf 1477237857751449608) (lf 2056403) (lf 1597470)) (node (lf 52228882882575) (lf 132506252353741) (lf 3195149) (lf 15436636262)) (node (lf 876603) (lf 12839492372788972978204) (lf 3227973) (lf 876603)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 53332689936415) (lf 3539287)) (node (lf 95118293049477) (lf 139100905971885) (lf 16108036326) (lf 117657408552976)) (node (lf 117657878806662) (lf 5436448837) (lf 136904768684216) (lf 15033720928)) (node (lf 15100813469) (lf 120960373522580) (lf 3522841) (lf 15033262176))) (node (node (lf 11074084997) (lf 3557187603) (lf 70925010313249) (lf 3457381)) (node (lf 5570207763) (lf 1614019) (lf 139104396091597) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 5436465223) (lf 114852675792886373586534460) (lf 13087703092)) (node (lf 6778363941) (lf 136904298930391) (lf 3162411) (lf 1966187))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 6913040483) (lf 3260783)) (node (lf 10268876947) (lf 98531217821735768159698950) (lf 1085497268139327664) (lf 10469802012)) (node (lf 33537319477269) (lf 14966972559) (lf 3285391) (lf 876598)) (node (lf 2617548809) (lf 14967087323) (lf 3408183) (lf 2617548809))) (node (node (lf 139273) (lf 1548349) (lf 1071984270166999238) (lf 3391869)) (node (lf 47830433718291) (lf 647235) (lf 8389599349) (lf 15435874334)) (node (lf 10551960966121102983182) (lf 1008921229322190992) (lf 3326223) (lf 1966147)) (node (lf 15704883362) (lf 14832853149) (lf 3342663) (lf 15704883362)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 15101321435) (lf 3162463)) (node (lf 13825597574) (lf 1515697) (lf 909419) (lf 16107307024)) (node (lf 18143619768329) (lf 7315497029) (lf 8389615675) (lf 15436374118)) (node (lf 15100813457) (lf 1540282755446358086) (lf 3490077) (lf 138553498501216))) (node (node (lf 13221666949) (lf 98968060313746) (lf 12987084341976450596896) (lf 3408231)) (node (lf 1220629) (lf 1613893) (lf 1080994218401956012) (lf 16107372568)) (node (lf 7969822190145161576584) (lf 6375989319) (lf 139104060407996) (lf 126455917625396)) (node (lf 55528894275589) (lf 15101272217) (lf 3326251) (lf 16912449643))) (node (node (lf 13356032135) (lf 170427993702422) (lf 55531981545509) (lf 3359091)) (node (lf 10537345173) (lf 1035941177349128326) (lf 1007715) (lf 16107405340)) (node (lf 85837127663781805736280076) (lf 6510223439) (lf 3350935) (lf 16912449590)) (node (lf 1333122666856742920) (lf 14967070875) (lf 3440955) (lf 1333122666856742920))) (node (node (lf 79174032212100) (lf 33538661785629) (lf 1908841) (lf 3383707)) (node (lf 30238247673863) (lf 876635) (lf 8389566517) (lf 16643981342)) (node (lf 53328528793629) (lf 5839151123) (lf 3195157) (lf 16912449603)) (node (lf 3288702989) (lf 139103322218701) (lf 3490121) (lf 3288702989)))) (node (node (node (lf 1409359877) (lf 1369121227842879504) (lf 14967070935) (lf 3318163)) (node (lf 6493974569610265067656) (lf 12685090977) (lf 1958123) (lf 10200793112)) (node (lf 1261025489527685128) (lf 14832771277) (lf 2072701) (lf 1966115)) (node (lf 417827) (lf 999917878962176198) (lf 3162407) (lf 1966180))) (node (node (lf 4764803079) (lf 11363716799950764785684) (lf 123709890961617) (lf 3195245)) (node (lf 15944596496389) (lf 11953940561512599404548) (lf 16175194343) (lf 10469269532)) (node (lf 50029859676187) (lf 14027448519) (lf 211114890592352) (lf 136351522422836)) (node (lf 3691372583) (lf 1794139) (lf 3260721) (lf 138555109113976))) (node (node (lf 1677795335) (lf 16711622837) (lf 107598678058756990325784612) (lf 3408249)) (node (lf 99516339626117) (lf 5436383241) (lf 811059) (lf 1335326)) (node (lf 8117414157133615939724) (lf 12396644407632502292496) (lf 3522821) (lf 15033983072)) (node (lf 876589) (lf 53332555816989) (lf 3277117) (lf 876589))) (node (node (lf 24740957921293) (lf 11658900734476825231388) (lf 8121032807) (lf 85771570872336)) (node (lf 47832446984211) (lf 1925325) (lf 1693423836756607080) (lf 442403)) (node (lf 18143888220177) (lf 1794259) (lf 3227927) (lf 126458199326806)) (node (lf 11879686309) (lf 16980353181) (lf 3244363) (lf 11879686309))))) (node (node (node (node (lf 1204357) (lf 15906218149) (lf 53332690034719) (lf 3359063)) (node (lf 95117487743109) (lf 16980091053) (lf 860261) (lf 9664118800)) (node (lf 118207768879251) (lf 1925339) (lf 16712007896) (lf 14362001443)) (node (lf 10805813401) (lf 120960776290500) (lf 3424537) (lf 138552827412566))) (node (node (lf 4630814725) (lf 1466419) (lf 70925010329681) (lf 3539297)) (node (lf 1543675923) (lf 581699) (lf 68726792429613) (lf 10201096216)) (node (lf 101715631349909) (lf 15906611405) (lf 114852675792889672658288700) (lf 16912769148)) (node (lf 1859747) (lf 15101272279) (lf 3408169) (lf 16108011622))) (node (node (lf 9597689991) (lf 846777897163571364) (lf 1013431976446263456) (lf 3162479)) (node (lf 10182836931262867980292) (lf 6912925767) (lf 1085498367919587504) (lf 13087506460)) (node (lf 1286173) (lf 16040714439) (lf 3227907) (lf 15033172022)) (node (lf 88859811120685952352403462) (lf 6376087579) (lf 3506485) (lf 88859811120685952352403462))) (node (node (lf 73733) (lf 8254890043) (lf 108202919607636519910162470) (lf 3539321)) (node (lf 1237015) (lf 1477237857751433224) (lf 2056371) (lf 14362001438)) (node (lf 10551681742394114621454) (lf 123709085556881) (lf 3244301) (lf 1925187)) (node (lf 10994736881380318609442) (lf 15101305051) (lf 3162439) (lf 10994736881380318609442)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 52232909938719) (lf 3359067)) (node (lf 1171471) (lf 1548473) (lf 16644907238) (lf 123154966773776)) (node (lf 1253401) (lf 6241787981) (lf 136904768684216) (lf 819235)) (node (lf 10805780625) (lf 120960776175764) (lf 3195163) (lf 15772418144))) (node (node (lf 13221568645) (lf 3959873587) (lf 12987084341976450695248) (lf 3506533)) (node (lf 10134659219) (lf 1630403) (lf 139104396091565) (lf 10201366552)) (node (lf 7969714099905612644488) (lf 6376005711) (lf 139105000063196) (lf 117659824472116)) (node (lf 3557072901) (lf 123709622509721) (lf 3195179) (lf 1966315))) (node (node (lf 11208351879) (lf 846777897163456660) (lf 1053968771877191842) (lf 3285391)) (node (lf 10537312403) (lf 127008023109831) (lf 1007733) (lf 126454307012636)) (node (lf 51129505521685) (lf 16040714383) (lf 3293443) (lf 1925174)) (node (lf 3288653833) (lf 14832853203) (lf 3473719) (lf 3288653833))) (node (node (lf 204809) (lf 33539064504349) (lf 1071984270166999206) (lf 3416479)) (node (lf 17044108140551) (lf 745551) (lf 8121131109) (lf 876574)) (node (lf 10551960966121102950414) (lf 1080978823360118928) (lf 3457297) (lf 1966275)) (node (lf 1417261) (lf 15101305037) (lf 3375433) (lf 1417261)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 123710025162959) (lf 3211615)) (node (lf 44533509398541) (lf 1515681) (lf 876643) (lf 136349106503696)) (node (lf 10330320810210796666888) (lf 7315628109) (lf 2072827) (lf 1925155)) (node (lf 1335331) (lf 1540282755446358038) (lf 3522845) (lf 15435874404))) (node (node (lf 13221798021) (lf 1482805) (lf 12987084341976316379168) (lf 3457383)) (node (lf 15944596496403) (lf 6778626117) (lf 1135037413930401964) (lf 136349643374616)) (node (lf 7969822190145161560200) (lf 7449731143) (lf 1958111) (lf 12080472116)) (node (lf 94569074278532) (lf 16711884953) (lf 3178801) (lf 16913358972))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 59930162274341) (lf 3391859)) (node (lf 99516071190661) (lf 5436399685) (lf 1007699) (lf 136349911810076)) (node (lf 85837127663781805736230924) (lf 53331750412305) (lf 3416479) (lf 14362001475)) (node (lf 1333122667527847944) (lf 16846119067) (lf 3178813) (lf 1333122667527847944))) (node (node (lf 83572078723204) (lf 68723570810925) (lf 66527500755045) (lf 3211649)) (node (lf 47830433718279) (lf 12175328519692063703106) (lf 7852564533) (lf 16912449566)) (node (lf 18144022437905) (lf 6107586579) (lf 3277077) (lf 16913031292)) (node (lf 7315267629) (lf 123709890863261) (lf 3539273) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 11879686289) (lf 14967038159) (lf 3375457)) (node (lf 7674566190327676371080) (lf 12685025441) (lf 1925347) (lf 10200834072)) (node (lf 1261025489527668744) (lf 15906513101) (lf 68727732019293) (lf 1966243)) (node (lf 811043) (lf 999917878962176150) (lf 3211559) (lf 16643981412))) (node (node (lf 1543626759) (lf 11363716796102272647188) (lf 123709890896033) (lf 3244397)) (node (lf 29139004497941) (lf 13758931077) (lf 16175194319) (lf 10940022812)) (node (lf 50031738740763) (lf 14966989007) (lf 1729453183732744288) (lf 138550545711156)) (node (lf 6912598055) (lf 8255152219) (lf 3326257) (lf 6912598055))) (node (node (lf 73735) (lf 136901614280857) (lf 107598678076773038304034852) (lf 3424633)) (node (lf 10537312389) (lf 1477237857751449668) (lf 679987) (lf 12080021534)) (node (lf 8117414155484147122316) (lf 132506252353743) (lf 3547567) (lf 819267)) (node (lf 385059) (lf 68725987057741) (lf 3326269) (lf 385059))) (node (node (lf 42333143965709) (lf 12685058221) (lf 8121032807) (lf 9663922192)) (node (lf 30238650327047) (lf 1695939) (lf 206716776947828) (lf 1335350)) (node (lf 53328528777241) (lf 1728659) (lf 3277079) (lf 14362173526)) (node (lf 11879686285) (lf 139103053652125) (lf 3293515) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18aa3dfc2c70729 0x181c1cd462b8cde 0x1f0608e85830ac2 0x102c1cd47c38816) (w 0x1f1e20f839c8f8b 0x95a3e4c6750c0d 0x18dc2e8846909ba 0x182430585590ab6)) (q (w 0xb1c24081c30736 0x1f2e33a85ca8ab3 0x19b23e6c2550b06 0x139429c47cf8cde) (w 0xe2401a82c08fa3 0x56a3e9c37d070e 0x1f242c1415b828a 0xe5a3eac11d072e))) (q (q (w 0x13941c447d789be 0x8a412a47d98a5e 0x14ba3eec1010fb7 0x4041cc47df8a2e) (w 0x1f8e05f823c8fc3 0x118a3e2c0f30f89 0x145c29947e5889a 0x1fa606d83888fcf)) (q (w 0x19023f5c66b0bf5 0x1f9a309c6130c9e 0x19d430f46418506 0x158432a84e08fdb) (w 0x18dc32986088cab 0x1fc63e585c08fdf 0x1fb430347f384a6 0x188e31286228c0f)))) (q (q (q (w 0x9a61e482690285 0x15aa1e4c5170a61 0x19ac2c7454d8a9a 0x163e06d86c08ad7) (w 0x8e23f6c229047d 0x160211cc24309a6 0x156c2ca42438aa2 0x16cc30e85fe8aa3)) (q (w 0x13fa2adc1e705ee 0xa0c299458189de 0x79c2aa85b48b2b 0x1fce3f987ec8b6b) (w 0x1fd62e1866f0cb9 0xe223fbc7ed09fe 0x8a43f947f986f6 0x1fee26e845c8fe7))) (q (q (w 0x1fda2bec6590af9 0x3542c747f789e2 0x1ff60fe81ec8b1f 0x5a3ffc66f0b85) (w 0x14d23b9c7230ee6 0x13fa1ffc3ff095a 0x64c398480189e2 0x20160c987789007)) (q (w 0x197a403c4a30a69 0x8040f648098cc2 0x203633a86329017 0x16cc0f3480f8c52) (w 0x20461f887e68b67 0x1b9636e86e5002d 0x19c2409c3e302ad 0x6c435746718cc2))))) (q (q (q (q (w 0x19bc2d348158472 0x1fac32448178b86 0x19842f8481985ee 0x145c29c45f18c42) (w 0x2076036867a9037 0x16c440fc6590a8d 0x207c2fe48218006 0x8ea40fc2f70006)) (q (w 0x135422d48238452 0x209e1148252904b 0x182a2a9c5550aa5 0x182e2e885558c4a) (w 0x1172414c1b103a5 0x141a415c1b1090e 0x68c0e4482d8752 0x95a418c055105f))) (q (q (w 0x3cc3e1460b8c16 0x17d631285f48f87 0xa2c6c55f0b19 0x13122a3c5490a8e) (w 0xc7c25b44c586da 0xb8a2a4c4c70996 0x1a408e4833890e 0x20ce0378832906b)) (q (w 0x174a2d5c55f0b55 0x20de12985d38abe 0x79a2afc55f0b91 0x128c29145c99042) (w 0x16c62d881e69043 0x116241cc4dd04a5 0x1bc171483b89aa 0x17f62fe82f6907b)))) (q (q (q (w 0x161241fc28b03d9 0x47c420c5c30cde 0x211631585a69087 0x17ca101c2030491) (w 0x211e2c485f38ca6 0xa424c2270499 0x16a22a0c5430a82 0x16a62c485438ca6)) (q (w 0xe62425c17f0865 0x3d408e460b8c16 0x1f0e0bc87c2909b 0x1b822c3c6610b0d) (w 0xabc169466181e6 0x213e420823e85a7 0xe62428c22904ad 0x1bc08e485389be))) (q (q (w 0x215e060811e90ab 0x21660d8848703a9 0x15862b085cb04ad 0x1364293485b81e2) (w 0x170c336823d10bb 0x211c08e45578aae 0x88e11180a28b87 0x47a336c06f10b1)) (q (w 0x19d42f7484780de 0x14361db850c8bdf 0x172c42fc6750b49 0x21861bd839e8b97) (w 0x104417b87eb0c2d 0x218e13f81ec8fd7 0xe3a432c3b70a0d 0xdec1c54867856a)))))) (q (q (q (q (q (w 0x21ae26e845a90d3 0xc7c263486d847e 0x16a408f486f8996 0x21ce1d9850a90e3) (w 0xa8443ac21f03d9 0x21e61d6850a90ef 0x14c427381fd048d 0x122c284487b8402)) (q (w 0x21fe044816090fb 0xe72440c4170739 0x93a441c3810826 0x218a0fec2a103fa) (w 0x7b2442c2830f6e 0x6341504887850a 0x4dc016824a9113 0x1894317402d81ae))) (q (q (w 0x222e25185308c5f 0x111a31bc6530c6d 0x105c223488d86be 0x217c319488f86be) (w 0x2246161847290bf 0x4c2316c6530c59 0xe3a449c1350056 0x19c432f489587b2)) (q (w 0x19c627d865f8a4e 0x225e1cd87c90cb5 0x1172430c3a710c1 0x1440e44899856a) (w 0x226e16387828393 0xdec44ec0db0715 0x228618f8448913f 0x1ea22a9c5530005)))) (q (q (q (w 0x1b417348a38386 0x229e242879c914b 0x22a63a881010de5 0x1192455c7b703d9) (w 0x80c12548ad889a 0x22be20c839e8407 0x22c600380050219 0x14e2018c03102c1)) (q (w 0x113423448b38876 0x162a45bc2c7116b 0x13c04e462f8c5e 0x17bc171404b8096) (w 0xfc41c4404f8c66 0x18ce14381ec8bdf 0x166a45cc02f0715 0x1224280459b8bc6))) (q (q (w 0x22f626c82549177 0x22fe37b81010ea9 0x230613f82210541 0x722086c2330219) (w 0x69411a41c98346 0x130e24e84c2846b 0x113a16ac2af05a9 0xab4160444f8566)) (q (w 0x12d624d84b48583 0x6da25bc49b096d 0x6840dc41b78342 0x227e1d5889e8373) (w 0x12aa3fec1a10ff9 0x124c25444ab8926 0x71e0cd81c68953 0xaf21bcc2a906f1))))) (q (q (q (q (w 0xa9c16642bd854a 0x12ee24a84ba859b 0x22da3f6c4f10fd9 0x13c43f948b788f2) (w 0x20ae27b882a8fe7 0x1f4a43dc28d10f5 0x1d3c0f64305860a 0x153e2a780028fa7)) (q (w 0xa2a2c5450005 0x157401440038a96 0x152e2d681e68053 0x9aa0f3c5af03cd) (w 0x17e417b426b8baa 0x16b62fd82f68abb 0xbda2d7c5ff05ed 0x18141bc42f78c02))) (q (q (w 0x175630783ca86f3 0x13821e5c6110795 0x19d42cc44e18cae 0x175633a85d48b33) (w 0x13821e5c66f0795 0x194c2b744e18cde 0x162e312858a8adf 0x15c22cbc5e30b2d)) (q (w 0x178c01445718bc6 0x15e633485788053 0x179a2cec6690b39 0x19a430a45e38cd2) (w 0x17e633486468bcf 0x15722a5c6690a95 0x19a41bc455d8cd2 0x1596335856486f3)))) (q (q (q (w 0x17622bac66b0ae9 0x19ac31e45d98cd6 0x151633585448bf7 0x16b20f3c66b03cd) (w 0x19642d045ad8cd6 0x179632c85e48b43 0x19322f5c6590bd5 0x193c2b445ff8c9e)) (q (w 0x16f632785bc8ad3 0x153a001c64f0005 0x18742d7454f8c3a 0x15b62f0856c8b5f) (w 0x16fa2efc5e10bbd 0x1dac00b45bf8bc2 0xbfe17f80168bc3 0x5a158c2b1002d))) (q (q (w 0x1c0400b42ad855a 0x18163b480168c03 0x5a151c2a3002d 0xacc00b42af855e) (w 0x183e3b080168567 0x5a308c777002d 0x1d6400b46158ede 0x18963a180168c3b)) (q (w 0x5a31ec765002d 0x1d7400b46478d52 0x193e39680168c9b 0x5a329c68b002d) (w 0x5418440178d8e 0x195e3828308802b 0xc22005c00b0611 0x1c6c32b40118022))))))) (q (q (q (q (q (q (w 0x178638d85e08613 0x1802227c1a7089d 0x1c643024601832e 0xa8e38182a28c0b) (w 0x183a159c1a70565 0x1c9c308460f8e22 0x185638f86148c23 0x189230ec7090c39)) (q (w 0x1c5431e46258dfe 0x191e35086468c7b 0x193a326c70d0c99 0x1a0c329464f8df6) (w 0x5e35f80168ca7 0x1f4a182c2fb0609 0x6c443646578dfe 0x4400582b08cb3))) (q (q (w 0xdfc3e884bf0cd3 0x19be0d8845e8cd7 0x19d60d887fb0475 0x12b4335841b0cd1) (w 0x1f641bf837d0936 0x19d2334c3f10712 0x19ae27b87ff0c56 0x2c00880150ee5)) (q (w 0x18ac22d46758f66 0x1a2e08082548d07 0x1aa620a841b0021 0x12d4363c2090a65) (w 0xe3c19184e50e03 0xfc4382c7d90712 0x1cb63fa823c8e37 0x1cd23a1c22909fa)))) (q (q (q (w 0xb242a34759858e 0x1d761cb839b06ea 0x14ba3b0c4830e91 0x13bc3d047018e02) (w 0xd7c220476589da 0x1cca3b5c41b0ed3 0x1c023b7c4ef09e2 0x145c3bbc3870646)) (q (w 0x1cca3e9c3f10fbe 0x120c3d047f58906 0x21b615a838c8ff7 0x21ee150887b03d9) (w 0x1f3c22d84d50a45 0x12d2461c4f30c56 0x14d2462c327040e 0xea4285480b9016))) (q (q (w 0x6fc0e285c8918f 0x1726141887a837f 0xe8243dc0eb0a8d 0x2f408f48c989ca) (w 0x23360e188ac9197 0x207a467c4070865 0x6640e948d181d6 0xc2bf48d38336)) (q (w 0x235e02088d5820a 0x236634381890d85 0x236e031805b0aa5 0x154c11780eb04a9) (w 0x6b40e081bd0b6a 0x23760ec81d70366 0x237e075823104a9 0x236e46f88db11b9))))) (q (q (q (q (w 0xf2246ec5430cc5 0x1d7c22c88e18946 0x952471c2a50556 0xc2bb48e589be) (w 0x2dc05e88d691cf 0x163408f811d03ae 0xdc16048d78b56 0xe342738323049a)) (q (w 0xff407085330a6a 0x2dc08c48e986f6 0x70c23448eb81d6 0x174c2d588da91db) (w 0x23be193853291b7 0x66412b811503a9 0x16ac2e9819b033a 0x23ce0e0825691e3))) (q (q (w 0x5e447ac17f0d75 0x16c077811c91ef 0x67c22d870e91f3 0x3d443d48fb8332) (w 0x23f6078825490f7 0x124c24c85250f69 0x152c2eb827a91ff 0x72c12945d784ce)) (q (w 0x136426a845b1203 0x241622681c69207 0x14b429184990bad 0xc9401982c08baf) (w 0x3840b0838d120f 0x126624c85229213 0x242e29385130fd5 0x9cc486c5150a4d)))) (q (q (q (w 0x243e25783c884e7 0x78c10e491183da 0x3bc40f41dd83ba 0x244e25781ec903f) (w 0x16c08e804103a9 0x16e248ac5ab0b1a 0xc4410e84ab0bf6 0x18ec255491783ee)) (q (w 0x18c0ea49198aba 0x246624989189237 0x23a647b828311d1 0x16da47bc1f71231) (w 0x117a48cc21d0a96 0x23a437b491d804a 0x180a48fc17911d3 0x137448046038aba))) (q (q (w 0x199c2e9845908be 0x12aa480c65d0c56 0x12f440d492183ee 0x95a491c7510e96) (w 0x16342e9811d039e 0x249e012811e924b 0x15140d9806308be 0x1d42494c0eb01ea)) (q (w 0xa0c3a786ff1222 0xa9c15288329257 0x186c2de81dc925b 0x2122497c4110fd6) (w 0x18ac22d84e10352 0x7d40f981549263 0x11540ea820f043a 0xc2dc8577018e)))))) (q (q (q (q (q (w 0x165c2d582b90a8a 0xb342a985ec9267 0x24cc22f88330366 0xf1c1e28931089a) (w 0x23ec496892f0786 0x29c07a80f111c2 0x1bc08f811d016a 0x199c2c684ef046e)) (q (w 0x19942fa865d0c56 0x24ac1ac8283065e 0x188c219843706b6 0x116a1e2c5030cca) (w 0xae42a248e1892e 0x125c30b84591267 0xf1249ac7eb0822 0x137423443c5923e))) (q (q (w 0x47407886f6926f 0x199c2c6875500de 0x207e40f87ea9273 0x140c48f83c51271) (w 0x8742df82f6878b 0x24f610782589277 0x151a49fc1790dc1 0x45408880f50052)) (q (w 0x954041845108a6 0x16ec132856509c2 0x87448c88df0b72 0x7dc33385d30cba) (w 0xc0d981d484cb 0x9642ee811501ea 0x784107827b11be 0x242c28983c304ca)))) (q (q (q (w 0x13bc0fb84a50fd6 0x19743e785ab0ba6 0x1146281866711e2 0x1f3c31589030a45) (w 0x99446f83789207 0x24642db85150a4e 0x1f3c33385d3043a 0xde625281f70cba)) (q (w 0x6cc13d85470bb5 0x3d426c81d50a4e 0x176e12c8253022a 0xde40f0820f11be) (w 0x240c0fb845105de 0x1f3c2d585d309de 0x140c33388f10cba 0x1146249849886f3))) (q (q (w 0x60c49f86e306f1 0x114411b817f02f2 0x13bc281865d0f9e 0x66c0cc81d486f3) (w 0x240e0f9852c8933 0x2334166490b894e 0x415c81051066 0x16b405380c7080e)) (q (w 0x1bc496811f023a 0x17e429184bb094a 0x9cc2ba85790bc6 0x24642dc85b70a2a) (w 0x2034333858d043a 0x242c22885f50cb6 0xcbc277865d0f9e 0x140c3328623086e))))) (q (q (q (q (w 0x235402188328003 0x75405381b308ae 0x16ac2c6811f023a 0x15d633285f50cce) (w 0x154c2f682cd1065 0x6cc22b80f5119a 0x4740ea857501d6 0x1fac289852300de)) (q (w 0x203433385ab0b1a 0x114433285f50cb6 0x13bc281865d0f9e 0x151a2bac6e3065e) (w 0x75407480ef0366 0x15e62fe806f023a 0x128c2f1c4bd0991 0x1db423384590ec6))) (q (q (w 0x18ac15382a50556 0x119e32d880d0cba 0x16342ba84070af1 0x1f3c22886670b56) (w 0xd4c233832f0cba 0x140c3328623086e 0x20ec291457589de 0x15d23f5c4a5061a)) (q (w 0x8dc0008213041e 0xde421b87eb042e 0x18ac3e786650c46 0x15d627785030cba) (w 0x15d441dc06f0931 0x15d628186670b56 0x117246ac8e7018d 0x15d2473c1d5120a)))) (q (q (q (w 0x188c1bc843706b6 0xde628183c50cca 0x83c46f84670bb5 0x174c10b81e10426) (w 0x1f3c48586670b56 0x24cc22e45758cba 0xddc12981cb0382 0x149c13285ad09b6)) (q (w 0x14541178355125a 0x8742eb89190b72 0x17d433385d30aea 0x5fc48584510cca) (w 0x1f3c3f583530306 0x24fc478865d0c56 0xf141bc8433085e 0x140c33386650c46))) (q (q (w 0x1d52132c4ef046e 0x10c23443779246 0x84c10788ac86f3 0x151407a8924878b) (w 0x87448c85b9045e 0x116c31686628aeb 0x176e277844d0a02 0x1c74331c2831221)) (q (w 0x23c60cb87170e4a 0x22b449081cb0bb5 0xf1420884bb05d6 0x13bc280865b101a) (w 0xcd419d8462915b 0x17e4482c8ad0677 0x16e42db85fb0bce 0x196c40683c5043a)))))))) (q (q (q (q (q (q (q (w 0x179e277844d0a02 0x151c0d982bb08b9 0x17e62088619125e 0xa9417489211201) (w 0x94c07a84dd0bf2 0x87410788df04b2 0x185c30d85fb0b7a 0x18ac33385d30822)) (q (w 0x248449442e98cba 0x16e411785fb124a 0xbcc2c6821d1232 0xb3417245f985d6) (w 0x6cc2a985ed1203 0x1bc0ea490b83a2 0x96407a890b1247 0x16ac2e9820f11be))) (q (q (w 0x140433285f50cce 0xbd42fc490b89de 0x179c17482f31216 0x140432e862b0cce) (w 0x18c17242e989de 0x249407a80eb0a8a 0x87448c85b9045e 0x17d40e882e485e7)) (q (w 0xbcc10789230cca 0xba417682f1066a 0x199c33285ab0bea 0x13bc2f383770a02) (w 0x211a174c40311e2 0x18c49342ed91aa 0xbb60aa82ec85e3 0xbb2179c2f1078e)))) (q (q (q (w 0x151c2c882f30286 0xaac49280eb05e2 0x18ac22d845f09ba 0x19742c68597122a) (w 0x176c1bb85010cce 0x7dc0fa81f103e6 0x13bc11b82e903b6 0x154a0a1c40311e2)) (q (w 0x6cc08f811d014e 0x83c49181f583a2 0xba617b85bf043a 0x16ec10e83c506ed) (w 0x47c08e80a70a8e 0x1b62176c1d10366 0x239a179c2830502 0x15142ce80630576))) (q (q (w 0xaee10e85b90b6e 0x3a415d820f1245 0x23e417482ed10aa 0x16342d5862b101a) (w 0x1404333865d0cb6 0xaee3a688f109de 0x7dc0f885db06ed 0x215215dc7410576)) (q (w 0x140433382e98b1a 0x103415d80f105db 0x10a42778143080e 0x99429d8403084e) (w 0xaee02083788287 0x17ec2ff86191209 0x4142bd857f0afa 0x47408f80a70576))))) (q (q (q (q (w 0x199c32d858d101a 0x13bc1bb844d0a02 0x24c04c42bb8806 0x186c2a2854d0042) (w 0x22b448043778c2e 0x154c31f864b0bda 0xddc33285f50a8e 0x13bc28086670ae2)) (q (w 0x15b432243798432 0x117c04c84ab0126 0xde40d980250042 0x86c1bb841105d6) (w 0x18ac33385710432 0x24e27785010cba 0x24b4049833505c9 0x47408f80f501d6))) (q (q (w 0x199c332858d0bea 0x23c427782bb0a02 0x1fc40f409380d2 0x3a404c802111aa) (w 0x23e408e811f02ca 0x1404333858d0ae2 0x13bc11b874d0e82 0x1fe049806911e2)) (q (w 0x4740b2c58d0ccd 0xbae07882bb8a02 0x24c203840d00fe 0x10a4213814300d2) (w 0x1fe132853b09de 0x116a049c35b0861 0x24f40e884dd122e 0x16342e9811d124a)))) (q (q (q (w 0x1bc436e81ec8287 0xdde1888920866b 0x94a1bcc53b1271 0x10460d481cb1092) (w 0x125c2ba81ef0669 0x245c22f845b05e2 0xa0c20881d5041e 0x3ac2d585d306f2)) (q (w 0x14ec32e862b0286 0x199c2c6811f016a 0x1bc49684ef0a02 0x140447486650bea) (w 0x23ea19ac4ef0a76 0xcd40efc1df122e 0x140432e862b0a76 0x1b74489433589de))) (q (q (w 0xde61e4849b0de6 0xcd2214c4bd0995 0x188c474843106b6 0x13bc37085010cca) (w 0x71c49143358a76 0x167c10e81f10bb6 0x245c2a385450b76 0x15b60d9891c8a9b)) (q (w 0x125c18685d50af1 0xccc22d845f09aa 0x4740b481d1039e 0x153405680a901d2) (w 0x245c423856d11f2 0x246a054c92d09de 0x18ec322854103ea 0xd641aa85fc815b)))))) (q (q (q (q (q (w 0x15b446a8547027a 0x3a40568377108e 0x844233816f02da 0x2a40f18213041e) (w 0x23e4218835303be 0x166c31585f50c46 0x196c332858d0b56 0x8dc28086670cba)) (q (w 0x2a60bc84ef042e 0x13bc31088090a01 0x5a64958754827b 0x2a40bc813d0125) (w 0x10c403481428127 0x16343158623023a 0x1404333865d0cca 0xcd40bc809301e2))) (q (q (w 0x13bc132853b00fe 0xc4c18b845e80ff 0x3d407585448127 0xbc446889248153) (w 0x116c22f84dd092e 0x245404988f711f6 0x544042413d8b1a 0x93427385328287)) (q (w 0x201a0b6c28302a3 0x19120efc4590506 0x78e24989210b6a 0x1ed20fac3dd018d) (w 0x159c0a142138c82 0x3d42ba85470132 0x47408f80a70ae2 0x2a412b41438b1a)))) (q (q (q (w 0x246410e822f0b72 0x99622b82e68153 0x14020b7c21102dd 0x2352108c58b0cca) (w 0x15dc0fa82f707c2 0x3ac07a85530006 0x199c2c6811d023e 0x59428141f58a02)) (q (w 0x2d40b686f68627 0x163408e811f01e2 0x7440b485010cce 0xcce1ec84ef0352) (w 0x191413585df04f9 0xefc0fb892103c6 0x4f42b680bd0782 0x47c049880903ea))) (q (q (w 0x754128820f0b1a 0x197431582e90b56 0x4f627785010cce 0x7bc32087271155) (w 0xd5417283390286 0x83c04983d90426 0xf920a1c5ab03aa 0x15b405e89210c26)) (q (w 0x47c09e82ef0286 0x16341ec8213046e 0x18ac04986650bea 0x13bc28086670cba) (w 0x248441c845a817b 0x3ac05e81cf015a 0x2454315809305d2 0x19742e9858d0b56))))) (q (q (q (q (w 0xccc0b485010cce 0x24e03f84ef123e 0x1dd2056c6410e49 0xf6405680930c82) (w 0xdec1c6409380fe 0x2f603782e4815b 0x149209ec49311c1 0x21b20a1c4a703e6)) (q (w 0x11740e7c37b01c2 0x78e0cc819f0d7a 0x79447f85d904f5 0x2a610e80a90b72) (w 0x177413d82650a49 0x94c07a800309b2 0x2a40f0893d11be 0x8dc0c1842b127e))) (q (q (w 0x1f3c33385d30a3a 0x13bc32e862b03c6 0x140c33285f5125a 0x7c41ec83e30a76) (w 0x2a60d981cb03a2 0x19520e5c35b0131 0xb920f0c51f08a6 0x72c0ee855d06aa)) (q (w 0xfc2b485bd010a 0x23542b985770086 0x47408f80a7018e 0xf6c1ef82370152) (w 0x78c33385710b1a 0x24b4277865d0c56 0x14ec28186650bea 0x7440f883d907c6)))) (q (q (q (w 0x29c46a403f8366 0x21601b82ac8087 0x8dc054c043108d 0x16842dd40c783c6) (w 0x11340fb81c7043a 0x75422e845f041e 0x31e063806305e2 0xd5c08280910131)) (q (w 0x167c2d185ad0486 0xbc422e844d038e 0x47c05388d50042 0x31c034821903aa) (w 0x215409e81e3046e 0x16ac2c6893f122a 0x15ac0a040218ae2 0x246410e826b0b72))) (q (q (w 0x94426a81f70a42 0x75422e845f041e 0x4f4054806305e2 0xb9a048c0eb01e2) (w 0x10c178809986b6 0xba40488069023e 0x16341ed8237122a 0xf8c0f1892d0b56)) (q (w 0x20940a1409187b2 0xae401440a9894e 0x16e42b285450106 0x3d40ea820f043a) (w 0x16ac08a811101d6 0x246411782548053 0x60c0548029127a 0xfc09e80210122))))))) (q (q (q (q (q (q (w 0x1f3c2fa892d03c6 0x199440485d30c56 0xf8c28186670cba 0x24c29d83df07b6) (w 0x86277807f07b2 0x1baa014c05b1099 0x39c42a403f82f2 0x215407886ea80ff)) (q (w 0x1d2428186670b1a 0x14ec33187a08107 0x20a048c79b0e22 0xfe3ce8091007e) (w 0x7dc48140218042 0x6cc03181d88107 0x24e03781d88123 0x47408f80410085))) (q (q (w 0x1bc021c8d303ae 0x17d404880c7925a 0x199c332858d0b56 0x8dc29d83e30a06) (w 0x45646e81d8820b 0x50608f85a903b1 0xb9c0a1c5f50cc9 0x74608281688397)) (q (w 0x77614187271109 0x11c20e8c02103a1 0x8dc06341e3897a 0x77c3ba40c78122) (w 0xb320efc2a50556 0xad417382e306aa 0x75c05a81c3015a 0x15142f4806f023e)))) (q (q (q (w 0x41406388eb03be 0x17d401488d30122 0x19942c685ab0c56 0x74428086670cba) (w 0xa61ec84ef0042 0x31e1bd80e10719 0x19942fa81cf05cd 0x10ac03786bb0a06)) (q (w 0x10b41ec817f02f2 0x68404240298052 0xf1c0408154810b 0x151c2a982f70ace) (w 0x6b41ac835506b6 0x10dc2198041014e 0x47c04881d903ae 0x16ac2cb8623023a))) (q (q (w 0x140c33386650b1a 0x6a422f410580de 0x73e16183a482ab 0x17b20e8c28306f1) (w 0xb9c1aa82cd11b6 0x7042eb845705c6 0x17d40bf81c3037a 0x6b40eb88d30cca)) (q (w 0x1bc33385ab03b2 0x140c32e87cf08a2 0x89434341df89de 0x3c412b41e58ea2) (w 0x101c0de88d683eb 0x114413982f70b66 0x84e2d581d711a6 0x9b413383c31261))))) (q (q (q (q (w 0x13bc08282f70b62 0xd64219832f0cba 0x6b405a8623086e 0x29c2a3855303b2) (w 0x163408e8041023e 0x17d4496806f03ae 0x16ac46980910cca 0x24d2082c5030cce)) (q (w 0x20cc22a810505ea 0x235c0e181bd059a 0x12ac2a285e90c56 0xcbc2a9854f0426) (w 0x13bc32e87cf0866 0x47c05385410c76 0x75c2c6811d0082 0x24446985f5125a))) (q (q (w 0x1994311843706b2 0x16ac03781d9035a 0xbda082c5030cce 0x41420380f10e9a) (w 0x10c02080a70aa6 0xd6408e811f03ae 0x10cc197806f125a 0x188c4698091086e)) (q (w 0x19942c685ab0bea 0x8411b85030cce 0xc8420042138052 0x12fc40d42438716) (w 0x1bda132c41f04a3 0xbac0b441d183a2 0x84c29d806f03a2 0xa34487416989de)))) (q (q (q (w 0x17d449681de8427 0x8dc49f85030cca 0x74401081690052 0x742010c16902f2) (w 0x5a40bc80210a76 0x16bc32184a88043 0xb342f585fc8053 0x1224010803e82d3)) (q (w 0x1b9c07882e88043 0x14ec28186670e8a 0x12141ec86410f0e 0x7542088744807f) (w 0x405a820f10c6 0x8dc037835b023e 0x174c38387090f02 0x10cc33385ab0b1a))) (q (q (w 0x140c3328623086e 0x14ec3bd803f090a 0x414203881e8003 0x47408f8043014e) (w 0xcbc2c6823700de 0x199431184370866 0x140c33385ab0122 0x1dfc3ab8707090a)) (q (w 0x18ac3e784370fd6 0x199431184ef0cba 0xfc29d84850a06 0x1872000c77b0002) (w 0x1e0400a800b0022 0x43318786807f 0x8438487810f06 0x10e0bc86e68003)))))) (q (q (q (q (q (w 0x170a000c0210002 0xad437a82e701e2 0xf8c21286d7018e 0xd6449d402187b2) (w 0x20c49e843706b6 0x161c3e787cb0c42 0x103408e85850b06 0x1ec437a80f1080e)) (q (w 0x1e7c279806f0ee2 0x96423988a28107 0x24629c84e30392 0x24425e88cd0f51) (w 0x16b41d286490976 0xb9c17282b70586 0x1f2c40685f3127a 0x103408e85830b12))) (q (q (w 0x1dc43d880f1080e 0x100c03784870f72 0x8404184270dea 0x1bc3cf848706f6) (w 0x178c3d440218ea6 0x148c0e183530946 0x188445e81d7086e 0x161c3e787cb0a86)) (q (w 0x4742c285830b12 0x70415b81688107 0x75c17382e50386 0x4742c485430be6) (w 0x121c0788407081a 0x217c0eb409180de 0x12f43d481c3119a 0x109404141058972)))) (q (q (q (w 0x1bd40788091084e 0x1dc43d884f30042 0x1d4c037879f090e 0x1ecc3c281ed0442) (w 0x8600087b90e46 0x7b401082130f79 0x43dc87b30e46 0x16242f982e68043)) (q (w 0x3c434b811d06b6 0x242415a86f50312 0x1b5c1bd8281018e 0x14aa041c3d907c6) (w 0x7c40f9845b09aa 0x1f3c31584f303ee 0x5ac09f85ac8123 0x24448c821d0b72))) (q (q (w 0x10c41ad835506b2 0x161c2cc862102de 0x3c408e85850b06 0x1ec439080830dea) (w 0x1bc3cf84870ee2 0x8840f640918ea6 0x19d41678472827f 0x14e425884e30a36)) (q (w 0x5a63d9872303da 0x107c33a84b103d9 0x1ea42648169083a 0x10c40dd81c306a6) (w 0x161c2a1862103ae 0x121c082813f0b12 0x1bd2082c7230f66 0x20c082811d01e2))))) (q (q (q (q (w 0x1bc3cf84870122 0x1ef2041c7b90ea6 0x1c8c01080830cc6 0x43dc87850f66) (w 0x20e15c82e28043 0x70c22e884503a9 0x70c0ea4091889a 0x233419b8468820b)) (q (w 0x5a60e1844d08f6 0x9620b5c58b0239 0x3c40b7c5830f96 0x5e437a41d18386) (w 0xb02000c0010042 0xe241c580218642 0x7de00380d103bf 0x14c2109c62f023d))) (q (q (w 0x14c085421d895e 0xb02133c39f073a 0xe2c190826b8016 0x138c237427b8712) (w 0x9f624584bd0a72 0x20c429c84e308d9 0x9f6245827d097a 0x94c166c5d30c71)) (q (w 0x5be0b7811c85d3 0x67c24c884508b9 0x126c1e442eb8332 0xdec1d4838885df) (w 0x861c5802105e3 0x47217ac48b1059 0x97446343338b52 0xcde2508538866b)))) (q (q (q (w 0xce60d281a1048d 0x219bc49d066d 0x74408e4357866a 0x39c0e741d181e2) (w 0xdde140824e839f 0x18521bcc2250541 0xefe3d780150022 0x113a1e0c0d1055d)) (q (w 0x23bc1e443c7893e 0xf96136888a87bb 0x5821c1c3830561 0xfe43ef44018116) (w 0x109601f8411895a 0x4213c25d0a11 0x10b607886e68857 0x1bc3a281c302de))) (q (q (w 0x10c215848b0efa 0x752000c00106ae 0x43c140438b96 0x1ac04c400186ae) (w 0xadc25284588133 0xc8c160435789e6 0x113e19d84348857 0xcc6198832d08c5)) (q (w 0x192425d444f889e 0xa9c15282de88a7 0x1036206843488ab 0x96222bc41d0739) (w 0x135c338446781e2 0x188440484fa894b 0x20c423744ab8866 0x2c15744d588da))))))))) (q (q (q (q (q (q (q (q (w 0xe2c1f783e7015e 0x142a28fc053070e 0x188c33243b18762 0x10d22b2c4330a9b) (w 0x7f22b3c18306b6 0xe3a0fec1ed04fe 0x13416a456987e2 0x10cc30383968ad7)) (q (w 0x13c41f184aa8ae3 0xe7c1a282d48aeb 0x15e646081ec8aef 0x4da2bdc037036d) (w 0x6da2bec1310092 0x161e125857f8406 0x10ba1a4c3490129 0x164620584fb0a9a))) (q (q (w 0xe6a2cbc37b0741 0xff43f34599858e 0x3dc2a9459d8512 0x17f417b875d01da) (w 0x168e3f784688b43 0x14d22d4c3a70ff1 0x67412945af87e2 0x3e41cc45b58336)) (q (w 0x16e63e5865a8b6f 0xe222ddc3a9073d 0x21201ac387006a 0x16f612782490466) (w 0x1b8a2dfc0bf0231 0xed43f445cb82f2 0x1f2432d85008bab 0x176607888548baf)))) (q (q (q (w 0x199c2c685cb0dc6 0x8240f645cb89fe 0x11122eec5330a5e 0xa9c3f045df86d6) (w 0x13bc3af45e38552 0x17a6242845c8bcf 0xb8a2f5c4bd0a71 0x50c17145ed8912)) (q (w 0x17ee1f887748bf3 0x17fe00a800b0545 0x13b42fd460786be 0xa9415385ec8bf7) (w 0xa940d885e88bdb 0x13f22f4c4f10556 0x197428046138cba 0x178c37146178c56))) (q (q (w 0x18661d585e38eae 0x14d230dc65b0f92 0xa9c476462f8512 0xa24299463f8556) (w 0x181e1b286068c87 0x16da32ac1430a05 0x24b22ebc4850bae 0x121428086650bea)) (q (w 0x175c3ab46718ebe 0x1d7c15482a7074e 0x1b8e1b084468baf 0xe823aec55f0c61) (w 0xea43f0c39f068a 0x207e0c981308fd7 0x922412c3270791 0x8a447e483184ba))))) (q (q (q (q (w 0xec613083b0908b 0x21261c483210715 0x142a121c2430711 0x984285484d876e) (w 0x1f1a442c3b710bf 0x120431f488b859e 0x181e3b386068c7f 0xe7a451c48b0a0d)) (q (w 0xea4029c39d00a6 0xeb428348ad86f6 0x14602883a09183 0x14e2468c4030881) (w 0xa9c2db44c38986 0x13d411e48d38552 0x16e427f48d78452 0x136626c84cf04aa))) (q (q (w 0x236e1ec81710865 0x110a470c4e500a5 0xe9c45748e78326 0x8a411e48e986f6) (w 0x23b613c86c491d7 0x175e2f385d70e81 0x175e2eb83b50d4d 0x11222f3c0110c0d)) (q (w 0xd4c35386890322 0x17b422a806f00da 0x115620c84408323 0x6422f6c4850a01) (w 0x120c28086650bea 0x6462eb875f09de 0x17ec0c986710d4d 0x442ff46078322)))) (q (q (q (w 0xd7c3b385e68bff 0x223c2ff45e7863a 0x111c20183950eae 0x1f241f383ef0bce) (w 0x181c3af85ed0cb6 0x175c1548767054e 0x13ea0c8c1910bf6 0x175e15282a70bf2)) (q (w 0x11220c8c1910ed9 0x139429745e78636 0x17e618d831f070e 0x142a2fdc193088d) (w 0x97428545ff84be 0x122c31f87628c0f 0x18fc407882a8ce3 0xa9412e872b0ebe))) (q (q (w 0x1db445187630556 0x142c3a081910ee2 0x14a31fc1910ee2 0xecc31f47638702) (w 0x1caa0c8c1910ee2 0x18d4315882b0bfe 0x1d7c15587410ce2 0x17fe43282a50eda)) (q (w 0x17fa31fc82d0ead 0x22c05245ff876e 0x17cc496875e901f 0x1a9c3a088d30c12) (w 0x19c231fc63f0bfe 0x1bc31f8475009e 0x1db43a082a5054e 0x2442027c5ff0d4e)))))) (q (q (q (q (q (w 0x18cc2ffc7670e06 0x18fe3b387030eea 0x6443ad853b0b95 0x13c3b8863f09da) (w 0x122428145cb8e82 0x172e2e5876c8c7f 0x11742eb81cd04b1 0xbc097848301ce)) (q (w 0xaac152875f0582 0x197431586670ba6 0x13c3b884ed09fe 0xdec424889f0e82) (w 0x7362e586a701b6 0x19c62e5818f0d4d 0x10dc338835b0d11 0x6443ad81cd02e2))) (q (q (w 0x13b427f86650c46 0x1f242f1804f0ee2 0x1dc427684ff0cb6 0x10ca0e6c741009e) (w 0xb541ce45e38816 0x13c24487709057 0x1a9c30d81cc91a7 0x14ec3a084fb0b96)) (q (w 0x1dc427681910eb6 0xa0412641cd809e 0x7841f182270d8a 0x117422c81a9039a) (w 0x13ec32e865b0c56 0x13b415582a50552 0x1dc40c8875b0a76 0x172c35380db009e)))) (q (q (q (w 0x7363ba88d30ebe 0x2d406a88ed0e85 0x14ec27685cb0d4e 0x1dd43a081cd0e56) (w 0x13c3b881910eb6 0x4bc073825483c3 0x15c1ad86890ce2 0xa9415385d705be)) (q (w 0x174c11485cb0d4e 0x13f433285f50cce 0x1cac0c8875b0a76 0x1dd42768741039a) (w 0x18640f0804f0ee2 0x1a9c27e865b0f92 0x1d0429d84ed0b96 0x1dc40c8875b0eea))) (q (q (w 0x17fc027c8d3009e 0x1d9c38186330eda 0xeac3fc404f809e 0x1954171419181b6) (w 0x78610a84ba839b 0x1f7a152c3f1070d 0x36c12542a787e2 0x94620d82508497)) (q (w 0xe0a154c7d704ad 0xaae1d1839f05a2 0x9521c1c3b30a0d 0x5432345cb89a6) (w 0x175e359800b0022 0x14022ffc47d0f4d 0x1f5c12a461989e2 0x1f243e580f90c37))))) (q (q (q (q (w 0x1ebc00583be8cab 0x16fe0b985be877f 0x19c61fd83ed077d 0x10d222bc38108ad) (w 0x23ca344c35b02f6 0x16cc2a786a78206 0x84610881188d8b 0xb1c45b87ef0735)) (q (w 0x1d0e243870e8e83 0x1d7e03782c70f85 0x67c0cd82c708d1 0x199c2d5883a8edb) (w 0x1fe60b2811e8fdf 0x234e39084850e1d 0x95a476c0db0491 0x6740cd85010b72))) (q (q (w 0x4400a860091df 0x1fbc28046018016 0x23c607c82568fdf 0x23ce2e8858b10a9) (w 0x95c2e785431245 0x6640ce819b01f2 0x122c3b6871291ef 0x97e12f884c91f3)) (q (w 0x65c33148fb8d3e 0x16e42da48ff8e2e 0x23fe47f871c9203 0x174c12b80f911f5) (w 0x122c389876d0c72 0x1bf40ce819b0e3a 0xcd619a870708ea 0x23c60ce819b11e1)))) (q (q (q (w 0x16d219ac335084d 0x240427f48fb8ba6 0x241627684fe9207 0x1a0247dc8fb0df9) (w 0x15c036812d031e 0x16ac12b849901ce 0x96c0ce819b0ba6 0x13b4280412d8dfa)) (q (w 0x1c8424488ff0e4a 0x36c0964499866a 0x1c8424484990cce 0xcd4469412d866a) (w 0x23fc39284ed0fde 0xcd4390812d0d3e 0xcd640c84ba825b 0x35412082790d79))) (q (q (w 0x13d40cc819d016a 0x1c2a120c12d0df2 0x122447744998a76 0x1c2c29d89028d03) (w 0x1a040738131076a 0x1be427a884d0e42 0x1402340c187025a 0x98439084891202)) (q (w 0x4b437c84f50d02 0x8ec13c86bd0dfa 0x13d43ff81990482 0x9060ce812d0df2) (w 0x1a7c37e874311ed 0x178a120c2410d03 0x1d0c41d45e382f2 0x23e23f7c2410b4e))))))) (q (q (q (q (q (q (w 0xedc38e850708ea 0x1be427a85009033 0x1c8441dc489025a 0x1a7c120865d04c2) (w 0x14ec27f48d38fde 0x90432e883a91df 0x1db443e87129077 0x1c8446982410c6a)) (q (w 0x1a7a120c71d1076 0x90423a87ef0a1a 0x906469883b0e42 0x201a26ac4bd09a9) (w 0x82c25a450d84da 0xff435e46358656 0x142413086808edb 0x1fbe272838c8d03))) (q (q (w 0x14d2403c0b510cd 0x128c05f826d0eda 0x1db622d823f0476 0x206647d86391031) (w 0x17343ff862b0ed9 0x13dc40c869f11e2 0x1be40cf8199033a 0x90439286fd025a)) (q (w 0x1a06387868108ea 0x1c723b6c3fd0a65 0x1ffc11d826d1222 0x65c0ce85b50b9a) (w 0x90439281990e2e 0x1be4340872109e2 0xcfc2244241825a 0x20660c988e70d03)))) (q (q (q (w 0x12d2120c2410df9 0x122c26a483b8402 0x117416c846889ab 0x20342a1862d03aa) (w 0x6640cd85c10b8a 0x4b437c84f7033e 0xad405a838a833f 0x13dc0cf82eb047e)) (q (w 0x1a7c387871300de 0x20b41d884750916 0x6640ce837b0752 0x904383812d0df2) (w 0x1c5c300419f8e3a 0x39c12b86fc85d7 0x7521d8c19d0336 0x173c099854300ae))) (q (q (w 0x66c3f98827016a 0x1c8409686f90332 0xa5c0974601833e 0x173c2a181d500ae) (w 0x18042da81990336 0x180405a87f28c03 0x1be40cc819b0e86 0x67c39086fd025a)) (q (w 0x1c5c0cb89108c03 0x17343ff823b04da 0x67438e86010762 0x67c39084f10332) (w 0x1c1c1d5812d0df2 0x9b43b641978482 0x13c40cc819d0476 0x4b437c819f0e42))))) (q (q (q (q (w 0x1bf428b85b50fe2 0x12b41b284cc8763 0x66c3f986fc8b6b 0x1a7c1d886bd017e) (w 0x1be40cf8721032e 0x209a0cbc199025a 0x180633383b18ba6 0x18b61bd83a70bdd)) (q (w 0xffa0cbc1970e49 0x241c1c743ff8512 0x13c4481470f82c2 0x4b437c819f0e42) (w 0x12f416a47138dfa 0x146c22b87630a72 0x111c447836505d6 0x10640c983af05d7))) (q (q (w 0x1c84389853b0e16 0x9043838197033e 0x1c1c20c82ea8e2f 0x90438383a70482) (w 0x1c2c29d87128483 0x67c39081970482 0x13fc0c684988483 0x1f2c05f865b0d7a)) (q (w 0x1b6c37e81f50fe6 0x13c40cc819d0336 0x4b437c819f0e42 0x65c38b869f0482) (w 0xdec2dd412d8e3a 0x66623b88b4832f 0x1faa0cdc4ef0bd9 0xc742fc419d86f6)))) (q (q (q (w 0x9061f58304833f 0x176a175c4f70cdd 0x145c1ee430588ee 0x126626884a487bb) (w 0x242252c4f70cb1 0x7c4054409188f6 0x7c629d85748153 0x2332255c4ed0955)) (q (w 0xdfc0fb457588f6 0x2a627980a883ef 0x1e5a255c53b0955 0x1fda2ddc47f090a) (w 0x13dc22e45db8362 0x24622f6c44d0362 0x17e6096827104ee 0x207232cc57b0719))) (q (q (w 0x185c2f6466f80de 0x18d40b0461788ee 0x1cb430c46358a6a 0x70c1d8469f89e2) (w 0x18c416c845c8763 0x11a40ea84f70762 0xb6622681c308f6 0x8fa325c64b0975)) (q (w 0xc8c29a41b5836a 0x1f2c3e482a88d7b 0xdd407683988db7 0x1d7422e46f9858e) (w 0x119237ec4f7047e 0xb1c23144659072 0x3e408d4463889a 0x12bc14685348e0f)))))) (q (q (q (q (q (w 0x1c2e2a68436851b 0x16e412a471389f6 0xe6238bc0f10a02 0xb3412b471d858e) (w 0xf02392c8b70e43 0x8c412b43c181c6 0x1b6c32d472d81fa 0x92a3a1c0f90336)) (q (w 0x1c4a2bfc0db0afe 0xf8c255475d86b6 0x72c27d44ab82ea 0x1db629d87ba8397) (w 0x1fae33f81810d75 0x1fac0ba817b0cf9 0x2c00a86528fd7 0x110a349c6930022))) (q (q (w 0xfdc22246818d02 0xe9c15243f786ca 0x207631584a48fe3 0xe8a32fc65f09fd) (w 0xe5a024c049009a 0x2a207c0f3081e 0x10ca41cc36706c2 0x6fa187c435061e)) (q (w 0x4b42a041bf825a 0xe09680028a83 0x154a2a2c12d0a89 0x4b42a34553825a) (w 0x153e096854e8a8f 0x16c22d9c12d0b65 0x4b42a545b1825a 0x79e09681e68a97)))) (q (q (q (w 0x24622adc12d0ab5 0x4b446a4867825a 0x21ee096887a916b 0x1b122d0c12d0b41) (w 0xf34210412d825a 0x156e1aa855a8d8b 0x233635b83ab0f09 0x234e1d483b70d55)) (q (w 0xedc35a48cd919a 0x23c62a785b291ab 0x1a6247bc1b10ef5 0x4432648f986b6) (w 0x23ee3c780150016 0x222247fc55305ed 0x1a843314889910e 0x240e35a89018d66))) (q (q (w 0x1a722dcc5b90a01 0x1af2483c6a50fba 0x6c411f46bd8642 0x243e35282291217) (w 0x1cc43a80870139 0x102420285fc90eb 0x244e19b800a9223 0x1eba448c1bb1121)) (q (w 0x3e412a49158916 0x142248cc229122f 0x11ca48ac295122a 0x1f74378491b8376) (w 0x199c2e9891d8e9e 0x1e6a48fc4f109f6 0x6c43cd4923890a 0x199c2d581d9124b))))) (q (q (q (q (w 0x6c40ec49278c32 0x1a4c03689269253 0x85c49187af044a 0x1ecc183830305fa) (w 0xb441dd4927922a 0x38c06d84730bc2 0x6ec123824f0466 0x12740ec81d70352)) (q (w 0x1ecc28188dd093e 0xc0c17e88fb0a76 0x1d3a46ec7b3060e 0x245e1238227122e) (w 0x174c2d581d90352 0x1e042eb85010cce 0x1b446e83a7076a 0xbf410b82250d26))) (q (q (w 0x1ce414a83070606 0xbbc3db84ed124e 0x24543d989230522 0x13a444e41a98f5e) (w 0x36c2be82490b7a 0x11bc02a846c91bb 0x13a42bd838a88db 0x15ee0f5824f0492)) (q (w 0x11b624f849d08d9 0x248e0dd85b904a5 0xb443c085b9122d 0x245c4918472922f) (w 0x89c122846d08ea 0x6da122c49f093a 0x13b4122824703d6 0x24543d982ef0f6e)))) (q (q (q (w 0xc1c14c88dd0bae 0x38c2f082fd0606 0xa440d4857b01a2 0x1d3c4938739052a) (w 0x6a641b866681c7 0x14243d984770f35 0x6a427d41eb88ea 0xed447d853b0386)) (q (w 0x36c12482270e9e 0xc0c17e87b309da 0xbbc3db81eb060e 0xa5407187a50522) (w 0xa6414a88dd076e 0x24943f941a98522 0x1d3c2be80b50386 0x91617787b683d7))) (q (q (w 0x1e9414c829503d5 0x7ae0d4873901c6 0x15c09a80af026d 0x209c2e7854303ae) (w 0x178423f874f0386 0xa6414a821703d6 0x6a439c80e30f4a 0x4d442687b2826b)) (q (w 0x24940e94135852a 0x70c10b847503a7 0x8a412a85cf0a86 0x74a0f5c89301ce) (w 0x7ac28787b308fe 0x70c12a85cf0a86 0x224c073874f0452 0xa6414a8217026a)))))))) (q (q (q (q (q (q (q (w 0x6a439c80e30f4a 0x74e0e18826826b 0x140433385d30e9e 0x1eca0f5c7a509e2) (w 0x14ec48f4217876e 0xed43db878111f6 0xc0c17e82ef0756 0x8942624299860e)) (q (w 0x126c18182fd093a 0x1ce4148829888db 0x1eba148c1350352 0xa6609a83b908da) (w 0xa643d9847f0521 0x7aa148c0e30f4a 0x1ce4071821708ea 0x4d614881350352))) (q (q (w 0x174c0d4c1c308cd 0x7420f5c5010cce 0x1a4378874f02ee 0x175c3d782250d26) (w 0xbf41818307026a 0x472071c0e30f4a 0x162c2df413582ee 0xbba10bc5c703a3)) (q (w 0x1122148c7b703ba 0x3f41cb4299832a 0x32c06b85e088cf 0x35e27688ee8197) (w 0x4bc06980c9055d 0x106419b40c9830a 0xcde47285b681a7 0x1f2433385d301f2)))) (q (q (q (w 0xdec3f8446d8cb6 0xfc41bd8034893f 0x143e44c838c898b 0x6fe115822d037d) (w 0x94a2acc1010ab1 0x15ac097457b926e 0x154028456b8742 0x127426387ae80a3)) (q (w 0x1e3a02ac0e30936 0x108429c47f190e6 0xc1c181849d0942 0x128646387f10846) (w 0x6c403781c30085 0x1ce4359874f03a6 0x128423a825d04c2 0x1ebc3cd848b0f4a))) (q (q (w 0xad444a404380aa 0x6c427b823a80ab 0x5cc01288b48943 0x47408d82e70382) (w 0x17d446f884504b2 0x199c33285d30b1a 0x1d3c378819b01e2 0x1ecc3b3879b00de)) (q (w 0xd4c26384750086 0x38c24d849d0992 0x8ae115823a8f4b 0x1aca2fcc5f910ce) (w 0x23c2359c7af0f4a 0x180c1ae47a58152 0x714165819886bb 0x180e03782e6838b))))) (q (q (q (q (w 0x1fc62d881c10a8d 0x154a154c1c30551 0x1492076c0ed01ee 0x212a28ac51504e2) (w 0x36c35947f387c6 0x224e1da86b29097 0x1aca44ac1c304b1 0x22c4359825b0afe)) (q (w 0x212c2be8131021a 0x1acc0c9825b1126 0x1322086c3910f1e 0x16e448e457d86d6) (w 0x10c3d9857f89e2 0x1e02086c10d0e72 0x34e3c7810d01a6 0x43602184890f65))) (q (q (w 0xf6c2ad40d381a6 0xf7c1ac84368ab7 0x4043eb868a8b73 0x199c2e980d30816) (w 0x1d3c378865b0f92 0xa4429d84ed09f6 0x34c02187b30e72 0x1e3e08185468de3)) (q (w 0x10c3d9857f0de1 0x1acc1d581308aff 0x157c492823a8de3 0x224e29d82909097) (w 0x36c0c888db0de1 0x199431180d30d66 0x15fc3c087b30a06 0x1bc602186b304b6)))) (q (q (q (w 0x34c02188930f65 0x1e6c25385b29127 0xa4400c854f0a4a 0x8bc11881bd0382) (w 0x95426c82590bc2 0x41c2e987cf0b96 0x199c32e80e70212 0x1d9c24885030de2)) (q (w 0x1d3c359857f0f02 0xa4602188930f66 0x10c3d984f11095 0x199c28044918452) (w 0x1ce4278874f0922 0xa4602187b30522 0x227a248c8930de1 0x32c2f0824f006e))) (q (q (w 0x96c2488109020e 0x9b42bf87810d66 0x176c3cd40378522 0x1ce402187b3016a) (w 0xd4c26487ae8197 0x61c38783d9085e 0xbbc3db82790da6 0x1994311874f0196)) (q (w 0x38c24d849d0a06 0x1ce4148826d01a6 0xeac02187b3006e 0xde359857f0f02) (w 0x1ecc01b853b0489 0xa4413680d30086 0xdec1d5839e806f 0x100c2bf87810d66)))))) (q (q (q (q (q (w 0x244c2f04043806e 0x100c0218109020e 0xbf42bf8781006e 0x43435983070606) (w 0x154c1658398806f 0x83c0e3404381da 0x752065c1d503b2 0x19043aa4045808a)) (q (w 0x1a8c48186b881a7 0x544251815481c7 0x8c0ec40ed8a6a 0x8642d8410d803a) (w 0x9c411541518436 0x71e12d824e82ab 0x77612d81dd049d 0x75201ec03d0089))) (q (q (w 0xf41cc80410076 0xb2402f82e28077 0x9c00f81d4807b 0x7f2022c72d0aa6) (w 0x17e01b825b0326 0x15220f6c03703d9 0xdc41f4219806e 0x8ae01b88628437)) (q (w 0x1ff2122c037110d 0xdc3194291806e 0x2e01b800a8597 0x21da171c0370b91) (w 0xdc40542ef806e 0x4601b801085fb 0x1aa200ac0370029 0xdc09f4303806e)))) (q (q (q (w 0x9ee01b827a827f 0x7f2135c03704d5 0xdc33141fd806e 0xe6601b851e860f) (w 0x1772248c0370af1 0xdc41c449b806e 0x136601b8888893b 0x114201bc03710e9)) (q (w 0x193a228c7b50a76 0xce4171451f8016 0xa2431a42e38506 0x152600a86108a4b) (w 0x2c00a80110c79 0x15fe27185388af3 0x172600a80110a3d 0x177633385d30fb9))) (q (q (w 0x4c004800f0c49 0x2c00885488bc3 0x16fe07985be8a93 0x18ce07981730421) (w 0x2c00a8011002d 0xf2e28983ca8c6b 0x1112331c4a308b5 0xd9c33a46a986be)) (q (w 0x168c2db46b386c2 0xf7425a83c88b47 0x102c0bc85708b6f 0x105420d86748ae3) (w 0x1bc603586848da7 0xa8239cc3650891 0x19d23a7c187048a 0xb623b3c3e907ea))))) (q (q (q (q (w 0xb243054781901a 0xd6c452479b8382 0x18a42d587808f5f 0x11340d8845b0c62) (w 0x1e060c188348c53 0x12923d9c25d0e51 0x217a252c2390a1a 0x12bc0f643b98772)) (q (w 0x1ede420811a8a1b 0x131a3fec50d0791 0x202e09f84bd0a1a 0x1c4241cc4850f11) (w 0x6c43cf483f890a 0x198607c86609097 0x11c2431c8410471 0x228438048758376))) (q (q (w 0x16c08e48778a5e 0x14bc18f870080b7 0x221e32a8582863f 0x1f42444c1ab0475) (w 0x40c3cd48938982 0x13161d384c48f37 0x23aa2f6c47b0bd9 0x13bc30b489989e2)) (q (w 0x103e1b9840e8c2f 0x22ea0dac4f70369 0x2401b48a189e2 0x197e276865e806f) (w 0x18ca458c4f7121d 0x11ec31448db817e 0xb660d882d88c53 0xda231c47908c5)))) (q (q (q (w 0x13dc3144037831e 0x15c607985708c53 0x1e9a383c06f0e0d 0x143429a48e58902) (w 0x20342a182d88a1b 0x14c441d82a091d7 0xb3616684688a63 0x8fa234c5610b05)) (q (w 0x13743054561835e 0x93a2d1c0f90b46 0x5428f483b840e 0xc0e20d84150606) (w 0x147e38884770e29 0x68c0d384bd08dd 0x5400582b288df 0x10541df48ef8022))) (q (q (w 0x244e2438732921f 0x129216dc2db0869 0x12960d887ff0c56 0x1e4240ec7ff1039) (w 0x1bfc40549158706 0x102c36f49178ea2 0x247e2458750923b 0xe0c3a34917922e)) (q (w 0xff4317491f923e 0x249616587e69247 0x121c2528585108d 0x245e48b8752908f) (w 0x1bc2448313023d 0x145c36387de8627 0x24fc18989168d8f 0x24ae037811a924f))))))) (q (q (q (q (q (q (w 0x2072493c9270d49 0x1bfc165492d890a 0xbf617e82a0925f 0xbf40b886610231) (w 0x98c3a383f1125e 0x18fc333858d0dfe 0xbf6493891709f2 0x1a8c408826d1029)) (q (w 0x205617e89270d5a 0x2052493c8010d45 0xbf449386670abe 0xfe433a42fd922e) (w 0x163442b481587d6 0xfac1fc8634922f 0x9d42d9492787fa 0xc6c16045b384de))) (q (q (w 0x24c6067864e925f 0x2492485c4f71215 0x1f2c48c493387e2 0xbf43838583126b) (w 0x24e637d8932926f 0x24e4398891d0ca9 0xbf449b87070b06 0x2476350893285fb)) (q (w 0x1a8416587fd0d69 0x127416042fd85fa 0x62c2ef449d86de 0x54158838c8317) (w 0xc24008800b04d6 0x24e615a866a926f 0x22d202dc0f700b5 0x6ac09640f78382)))) (q (q (q (w 0x24da096c04f0452 0x17ac12884ad082a 0x24642ce86c28357 0x2fc40086670ba6) (w 0x167436b425185fa 0x94617e80bf04a2 0x1b54405c48b1015 0xbec21048b58d7e)) (q (w 0x167445a42fb85f2 0x94612882fd017e 0x1cea45ac3f90b91 0x2d415383f10356) (w 0x6ae128851705fa 0xbf612886fb1249 0x134440487f509f5 0xf642f185710c42))) (q (q (w 0x1b7c0d5873105fa 0x22d20d5c2510e7a 0x202c39d42fd87d6 0x6ae12886fb0356) (w 0x13c2a085730189 0x119e1ba84668ae3 0x241a310c1ab0d69 0x13c427f86670ba6)) (q (w 0x20260d586a30d6e 0x2024350880b0c41 0xab415241ab8356 0x2c00a83090562) (w 0x1a0412083650022 0x18861da83f10892 0x1282404c4a10f3d 0x21b2405c1b110d6))))) (q (q (q (q (w 0x21ae252866b016a 0x8e245ac1b108b5 0x153a403c66b100e 0xa922a7c0bb0186) (w 0x205c11c42a58582 0x153e2a785b2902f 0x6d22d9c2290941 0x22a4154493b8186)) (q (w 0x33430a42a98ea2 0x1d443ee86f2927b 0x24fe45086670ba6 0x70c36d49418f72) (w 0x70c23481188db7 0xb62234c0f90452 0x173e2e785430c6e 0x1bf42e285430089))) (q (q (w 0x1cb42a280c3036a 0x11ec22685cf0d4e 0x1160e182290362 0x18de20588870b7d) (w 0x1ff2396c0bf08d1 0x1c8c4a089438596 0x46442088989283 0x11cc1a282d2928b)) (q (w 0xb4e00781a3034e 0xe5c3eb84d10479 0x16142c187ff0f92 0x177430c43458232) (w 0x1b6e08086da928f 0x40448c81d10ba1 0x2fc0bf846883a3 0x25261ad869088d3)))) (q (q (q (w 0x1bcc3d3840b0551 0x102c36d42a98f92 0x250c38a86dd0bc2 0x199c32d85d30552) (w 0xaa627884890a02 0x250c25e82d30bd5 0xaa449f894b8a2e 0xfe41df42a98722)) (q (w 0xaa44a0493f87d6 0x40444b86189283 0xdc426d850e912f 0x17343ff88088a1f) (w 0x7b2404c2290fba 0x253614182870df6 0x1b6e0cd86db0cb5 0x1c424a7c94d0ff9))) (q (q (w 0x1b6e4a786dd0db6 0x1b6c39a8715060d 0xc1a36dc3911296 0x1b6c20586df0dba) (w 0x25341e484af0cae 0x77432a86b48db7 0x12d40cd82070cb6 0x1cec28e87510f3a)) (q (w 0x4624a8c6f30816 0x1d4437980f3110e 0x254405a80db0d6a 0x5d420583c907f2) (w 0x1b5437982830c82 0x25042ce86db0e76 0x174c3e4861a92a3 0x186e28086670cb6)))))) (q (q (q (q (q (w 0x1e024a9c4ef090a 0x1c8c183495581f2 0x1ee44a889410e7a 0xdf4275494192a2) (w 0x25460d281a70612 0x1afc37f86370d41 0x22144a186fb0dba 0x10aa31bc9410b3a)) (q (w 0x7443504957800e 0x256636e86bf0dfe 0x188c21885591291 0x1a722acc7dd0ba2) (w 0x156435d86ed0e5a 0x142414b80a30fd6 0xf241058201091a 0x22144ac81ed0596))) (q (q (w 0x74433e45098b3a 0x1fac218835b0d6a 0x15c08e86b48ab3 0x156405180a102e2) (w 0x1f742e8858b0c46 0x170448545598202 0x1a7437580bf0caa 0xf6411485590d76)) (q (w 0xb2c1e4820b0402 0x10841a6833f03da 0x256424d83eb0722 0x108c28b859d110a) (w 0x18d40e885d6869b 0xd3c1a085088ab3 0x1b921a7c7510982 0x5400580110ab2)))) (q (q (q (w 0xd341a7881a8a13 0xfac3a8850907b2 0xb2c1ee85170936 0xd362ce888512b2) (w 0x1a7426084690dd9 0x100c205881b0d76 0xf743a88509069a 0xb2c28b849b07d6)) (q (w 0xd362ce888512b2 0xd3e08080f90d39 0x18dc4a0834d0e75 0xe34058823488d3) (w 0x210448540b189d6 0x1bc05f817f023a 0x14263af86e0846b 0x8d436745598e96))) (q (q (w 0x83c43345d78f2e 0x18a41f284a08c6b 0x218c08f43e58452 0x18de1fe86428c53) (w 0xb322e1c5c305c9 0xb36305825709b6 0xc1a305c25f1201 0xce612e82830672)) (q (w 0x190e0d384d50e29 0x168e2d184df0599 0x19f64a0833908d1 0x20ea396c323071d) (w 0x142c1e485b7070a 0x16de12e82830c82 0x11a633e84691282 0x1e2c36580450e8d))))) (q (q (w 0x19f6398875b0f12 0x19dc02780450dfd 0x1afc38887150cf2 0x19f433b46bf8df6) (w 0x54072467d8cf2 0x19f435f89328fbb 0x19f61c8894b0b3a 0x14f2310c1930c41)) (q (w 0x14f6234851d0cfa 0xe3433ec2b505d5 0x14ba35fc4e50946 0x128427284dd0cc6) (w 0x6c431583f110d6 0x16bc35f85328cc7 0x129405a866304da 0x331c62b07e2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312578073),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,9187451444438462791812),(20,269902968788186869195566759980),(22,65288783476258500376731781),(24,66497856797758229383905413),(26,120960776290437),(27,779206857906569349),(29,103374078517964625997496327),(30,1477237858221195271),(31,981902380337037398),(33,8296352310013454361379438493581316),(34,8296478579897978001519542222102557),(36,999917878961578119),(37,6494006103054195196039),(39,67),(40,972895731106242695),(41,999917878962176135),(42,118757188673605),(45,1261055726567235591),(47,1013409432833564820),(63,153941761589273),(65,12101532542244747280389),(66,108312969494662),(72,35062649253004379685158920),(73,1333122667527831577),(76,12101532540045589946385),(84,940942028977764200924332826669),(86,120960709066900),(88,9224389971330935062708),(94,1477237857751449625),(99,990910128676315293),(100,4381493223491685054086858595696774),(101,732949363142068962167430905862),(105,120958426775606),(107,206716575621217),(113,83571205636120),(118,59155777806808923694313832570239623236),(123,163424709834326936883669647364),(130,10920940922625841201160),(134,1333122667527708677),(138,1697914237344841736),(150,51509734987502575441508606129532452868),(154,10330316306611169271816),(158,13134604256868827963428),(159,16174686370),(160,31433842359558615108583432),(161,3088713),(168,1783483730447704081),(170,11363757363134139375652),(173,66498963579883003948712076),(178,3088665),(180,1612345298226110519),(181,1932061834005889032),(182,1139531664151838868),(183,2029313002487754702856),(197,8892344075504718160017),(200,120960708944025),(203,136904097587350),(204,13208413748962578186278),(205,25233924197),(206,136903627759766),(207,139102718140621),(212,1396172513024925721),(213,9335092931777203798103),(218,11363649242107861958661),(219,11544076420),(220,12080947332),(223,262474420603564631530274086916),(226,13208413748962578325511),(227,846776246755074196),(228,1368215),(229,38690090862208708050976776),(230,4722911475603859865608),(231,999917328869679127),(232,3209981195944106106905),(233,170431214968885),(238,815241702776406140),(239,118761349873796),(240,201218077605927),(241,1085495069048881318),(242,11878711312),(243,1769972931565568044),(245,36574286156398622937440281),(246,1409186),(248,309521583664748079433361129501),(250,11437229051169768464409),(251,14496997523),(254,828761848111431828),(257,828761849185280148),(264,36574286156359588261314580),(265,1607802660835196936),(267,11400326545377130127382),(268,9298244511517264707756),(269,103915996856477),(270,1139548160852983981),(273,72845455256526777146785932),(277,12685058210),(282,30528955852337956302037014),(284,1387141674136010772),(288,16980336856),(289,76170591758970140002320532),(290,12684902557),(293,828761849185206425),(296,626467481985997647987178119193),(303,16711590041),(306,139104395911375),(307,8191327264458147037330),(308,1270082716897075218),(309,119860593524933),(313,114852675792886372512522269),(317,981903480117117076),(318,136905372786910),(326,1139543211641315501),(328,1450149),(332,1013430876934635665),(337,80273342496835),(338,9335065929974541811844),(339,16980476129),(340,1139477232688488501),(341,69823657410009289765077124),(342,887298196832829572),(343,896305396087570564),(344,950348591616016516),(345,124804368744580),(349,36574286156359588261314568),(350,1459221259950268420),(352,13691822212),(357,16980091042),(358,257522661221262924919569956886),(361,1071983719874216099),(362,126457663250566),(364,13209201878897367900213),(365,106390194929471082685792265),(369,139100570427552),(372,197366028582950),(373,13134568226422339960885),(374,4464634540571238801430),(375,846777895888355473),(376,136903963369620),(377,103915996545052),(378,136905372786903),(379,15053020595190753755202),(381,123160269340877),(382,1139532215585505332),(383,932334193106534532),(385,1013432525396541492),(386,544994935452770340),(387,139104395632802),(388,119860593524899),(391,12987084341976450572320),(393,576527274904592404),(399,1139548160786137297),(408,13208337187768711651407),(409,1337586683192983560),(410,33551602609416438540681262),(411,103374594950228148538777622),(412,139104932995253),(413,13208337187768711766095),(418,232759023736076107084845989908),(420,13355835526),(422,9335174029552153976885),(423,83568722632727),(427,13134644787616005505101),(430,262472305868950137102397882384),(443,828761848245624980),(444,1085470876638642321),(449,16712007905),(460,557138307421240675575851663511),(472,238051180077109),(476,16711950489),(479,131956026753228),(480,896315842521899142),(482,13208337187768912715823),(483,1884387),(484,16980476092),(485,126035128804232467466305562),(494,16980222140),(498,93096623288784281955393589),(507,8892344075503711551645),(511,139104395829405),(512,66498484090639526938181777),(518,106390194929463386641268767),(519,1540281106178498585),(520,16980517069),(530,9335137988668359819350),(531,16712007861),(532,1085495069048963248),(533,15906414724),(534,963817602948472855),(551,7261974186584418533846754320310304),(552,114857250567402254978785372),(553,215511728767022),(554,1013430876934693072),(555,120411020517574),(561,1612349146651205719),(562,108210298332288151586267174),(563,1540282755446136851),(564,16979337303),(566,1697904892972556313),(567,132506722295971),(584,1085468677414076576),(588,38690238458679296669671484),(589,139104999932066),(590,72543851193610551338565829),(591,139103322169540),(592,1387164214594281522),(594,126039851738175487900819476),(596,1639370194458083372),(597,37783396443450693290024989),(602,131957301805228),(603,138554371571884),(605,201218077605934),(609,1126031863674814670),(610,139103322169477),(618,136905372786914),(620,1013411083040604317),(624,15385134060406556999730),(644,463924093772021785),(646,1139543211641372834),(647,881479804352028280888970862628),(650,114852675792886373586264117),(655,126454776930409),(658,9335133486164619796628),(664,76473782543638223448899744),(670,1139543208956534871),(672,1751936540138848260),(673,3481897),(674,1769950938648330244),(675,1787965337157812228),(676,1135026966690889852),(677,1751958533056086060),(678,3088737),(679,262463237855265752723526688774),(680,3514653),(681,1842008532686258180),(682,3514711),(683,1032480683002443303965184925716),(684,1035881246448074777),(685,20771337609745775726571586984662646828),(686,14352044320389790793794),(687,3547445),(688,11363716796102272516101),(690,13909421545661928276000),(691,12987084341976450146321),(692,1139534415279980692),(693,4665489063924366846413394807013524),(694,107598678076773038303649797),(695,3481873),(696,1033125766064871882756),(698,1612349146651205687),(699,69521204589670402033369222),(700,1035947774888738918),(701,108210298305266001851637798),(702,8892402629996791070865),(703,15973769438),(704,206716776947813),(707,828761849185075332),(709,3514649),(710,3547417),(711,84122639171612),(712,2596448045819607004783098634829855),(714,139104999932085),(715,118761685827734),(716,1540287703718486038),(717,3547423),(718,2072733),(720,56826646987983072070380302455355416580),(721,257522661221262924918764544022),(724,123709823836308),(725,3547433),(726,14499618272979467206722),(727,139104060448956),(728,1783483730447679532),(729,1387164214594297909),(730,9335137996365679403184),(731,139104932987061),(732,12987084357369814687776),(733,15436030057),(734,7268863942938726662278),(735,10330568523584068886553),(737,31435023104301719850500104),(740,981897982156111924),(741,170432154492950),(743,1400676115739500597),(745,3547447),(746,1013430876531761305),(747,569499569941812566332427935766),(748,1261038134381240345),(749,4722911473953585668116),(750,1697904891965906975),(751,8892344075504718184593),(752,1335350),(753,106390194929469984247898137),(754,3252549),(755,8302025743848334467232),(756,1603347994575921205),(757,137455128600798),(758,1603338098971279413),(759,1139534415280095380),(760,2892105),(761,3481929),(762,3514697),(764,51177813426153845169603150163604701200),(765,1013431976446263449),(766,14610298737421724516418),(767,131956831363177),(768,207261633257510),(769,1477237857751433241),(770,80273342496875),(771,16711876789),(773,1139547611097112600),(775,80273342496868),(776,1134987379439861884),(777,1873567821851426920),(778,131951194325124),(779,544992186539212853),(780,206716307046453),(781,36574286156393677282795542),(782,963850593599782998),(784,139104395993241),(785,3514721),(786,80273342496822),(788,18135842811238431282331656),(789,3416421),(790,139103322169492),(791,139104060407965),(793,299616552193145448315199102996),(794,3910970979345800421392),(795,16980590749),(798,1035908187637710950),(799,25233981561),(800,16980345013),(801,136905372229734),(803,684627416702812184),(805,217710752022574),(806,1008886589873487968),(807,810728206269186100),(809,657604719426961424),(810,1860038328989442073),(811,1409078),(812,990907378286502036),(815,4722929499901396746300),(816,5838675991),(817,1032535089387183350704168017973),(820,9335137992516784373908),(821,15385052987364913676341),(822,1333121018595950617),(823,10201726985),(824,131956228079773),(826,1117012568181407864),(830,13134969048988400787509),(832,1013430876934627488),(833,126034796825896133218549796),(836,12987084341976450195473),(837,1396163716932059167),(841,981897982155816976),(847,4464580473187864035348),(851,1396163716932059143),(852,8892344075504718569632),(857,9150598490336890331256),(862,139101979844796),(866,1008928926910300366),(867,16980345005),(873,1117016417612955768),(877,9335137935334193160244),(881,8302034751047723122833),(882,80273342496798),(888,810727101253754889),(892,1540287703248216083),(894,257522057164172478927826354196),(896,1139548160786137292),(898,1139542661885788308),(899,1261055728110739476),(901,13909421545661793959968),(903,8117540273316546453652),(905,316949224343213745701061787680),(907,36574286156372234322829337),(909,1139542662221332628),(910,1540287703248683030),(912,1616822506151526422),(914,31133566489222998084861974),(918,1067474072463057044),(924,8892344074404938490016),(928,3800484194429417340950),(929,36573732709031619284221977),(935,828759099332337817),(940,1035926876180766772),(942,316949224343213745701061394449),(943,463924093771833369),(944,8121032758),(945,999919528296767623),(946,16912425077),(947,9335169517714511872120),(948,8892344075504718643407),(949,1085491220020134095),(950,1135039056150732897),(951,12080586869),(953,1116972980930379896),(955,76473782543656367538503890),(960,1261061223655587857),(967,119989097627488584571437060),(973,391858251249369095),(978,284382278397948935859439868163578059767661796427612164),(983,1477237858892283921),(985,136901613240372),(987,1391626030229389320),(991,1540287703718486098),(992,28412966809682178847457288),(993,3579060201952221798408),(994,12618009843414641926169),(995,972895731106570438),(996,3383639),(997,3383607),(998,154485075099670),(999,3416445),(1000,15973728467),(1001,1139542662221332690),(1002,28412966863725374375903240),(1003,1540282755446104086),(1004,1139540462862532756),(1005,170427993726998),(1006,539804124335218269037048012932),(1007,16980476124),(1008,972895731106570390),(1009,93091568025196665124397081),(1010,13208364209916567396422),(1011,16980345020),(1012,990910679371653273),(1013,85771571437601),(1014,11363739315200122454036),(1015,138003474841748),(1016,2150098843603716468584701136879620),(1017,106390195055573523063087129),(1018,98964167532596),(1019,4722911448664683872276),(1020,1697874653382606856),(1021,138546787590249),(1022,139104395690146),(1023,3416373),(1024,206716776947765),(1025,810736453881167924),(1026,963858841211764822),(1027,8458527442285835901709679392628772),(1028,74957828426530855745658911),(1029,881506399539432153216383942709),(1030,3383655),(1031,62871706577752443885592712),(1032,16980385980),(1033,703187724824897537175839735820),(1034,1139547059999326328),(1035,1337602078234935316),(1036,1013430876934627481),(1037,16980492510),(1038,15385071003414905135124),(1039,8302007711854148894868),(1040,114856697196610189892943964),(1041,11363716799950899028004),(1042,139103053652156),(1043,170427993727014),(1044,10920940921526195453990),(1045,69521425955105635693084806),(1046,16712007895),(1047,1368198),(1048,1121499673456427156),(1049,1477236207812902937),(1050,1261025489527685137),(1051,238047958810662),(1052,123153423343712),(1054,1477237857080344601),(1055,10939736169),(1056,2531609),(1057,1391629878721413128),(1058,1396146124611641369),(1059,76472675112910429073121300),(1060,118761350340756),(1061,136347495342117),(1062,16711614617),(1063,10367592616121956859924),(1064,1396146124611698710),(1065,1540278906014556182),(1066,153933775577110),(1067,10330415389651463372805),(1068,1333121018595950600),(1069,15237258330353936097305),(1070,114852675792886372512530483),(1071,16711876761),(1072,123709958054038),(1074,16712007833),(1075,3910970979345934680080),(1076,118761685811348),(1078,120960373129285),(1079,1085498367650930864),(1080,1337586683192967176),(1081,16711950520),(1082,1071984270166769703),(1083,76473782543649770468737184),(1084,136904298913976),(1085,14647012062339038109700),(1086,136905372786872),(1087,66497856833787026402869393),(1088,8302007728900404797638),(1089,1013430327178879174),(1090,2039961),(1091,1265563178176536601),(1092,11363716799950764785709),(1093,1040450275608510671),(1094,8892344075504450134176),(1095,8892344072205848141984),(1096,1071983720074371111),(1097,127008492904655),(1098,170431214968854),(1099,299612925046751744395705753631),(1100,11363739317949035880468),(1101,131955757473863),(1102,972892981387763865),(1103,118210654806169),(1104,25233924149),(1105,136905372786904),(1106,1477237857751433233),(1107,16107118697),(1108,16106840087),(1109,138550009151612),(1110,136904097587335),(1111,1013428677844287638),(1112,11363878952077338279956),(1113,1126030763827601617),(1114,107598678076773038304280629),(1115,1612345298226176038),(1116,972892978166177925),(1117,25233924212),(1118,170432557146134),(1119,138546787311639),(1120,136904768757975),(1121,1032480683002407281767987511332),(1122,131957301944485),(1123,16711868600),(1124,1130522268155822230),(1125,10330320812410021150725),(1126,119305065381912),(1127,106390194929469984516341791),(1128,1013430876934635615),(1129,136903760986136),(1130,136905305563160),(1131,11363757332347545362452),(1132,88514310144016),(1133,299616552193145460409961259033),(1134,7969840217739689722009),(1135,170427993497619),(1136,1130525566757953671),(1137,13135221294548803977283),(1138,16108011625),(1139,1013431976714764441),(1140,15101255830),(1141,15681592505930850164789),(1142,846777897163571353),(1143,124809201172684),(1144,262463237744553761983627837444),(1145,170976205807638),(1146,702614870398582809),(1147,117653515968549),(1148,1134986279256858705),(1149,1008926177124515936),(1150,1396146124410314777),(1151,262470492037476332790507159556),(1153,139100368863256),(1154,206716776980601),(1155,1396199453207470104),(1156,8117513251720191541405),(1157,1387164214124494868),(1158,114852675792886372512530491),(1159,1080987620594008268),(1160,119687567288493311217205314),(1161,12080455732),(1162,136905305686112),(1163,15975119076206586167301),(1164,1396163716932083737),(1165,1071983720075411495),(1166,139103321653272),(1167,136904700592182),(1168,1639378441399271473),(1169,16980476061),(1170,16980344994),(1171,139103053660188),(1172,10920940921526195453960),(1173,153933305790484),(1174,15385129552409084207124),(1175,14027366532),(1176,6641535013599545688116),(1177,16980385954),(1178,1860034478551244825),(1179,990911778615034004),(1180,15385471823781741166645),(1181,11363649242107862032389),(1182,1080948033208762500),(1183,139104328851662),(1185,16980517026),(1186,299599625423736802445373915156),(1187,4464580488031405252639),(1189,139104396042454),(1190,16980090932),(1191,139104395477044),(1192,137452779569315),(1193,4464566981082961338390),(1194,10330613578273650843665),(1195,15906414739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733713,get4 s2733713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9449b800b0fb9 0xa7422486810482 0x1afe31083f10512 0x198a3eec4e5070d) (w 0x198e333865d0abe 0x17aa1a5c34b0991 0x70c45b483b882a 0x100c080895290c7)) (q (w 0x218c3c585eb0dd2 0x13bc280865b101a 0x1e2441c87470a2e 0x2406234886b8f26) (w 0x1654272865902d9 0xa0c43680ec82db 0x1902076c59509ca 0x14f42cac90107e2))) (q (q (w 0x19a43b589508a7b 0x1f64272832307e2 0x36c1da85d50ad2 0x1344287456987e2) (w 0x6cc15c845c89a3 0xb2c286450f890e 0xfac1fc88fa8a1b 0x5f60be88348bab)) (q (w 0xa961f880350549 0x186a0eec0db03b9 0x3e42d146598806 0x14f423487908b47) (w 0x1f6638f89248cd3 0x20d61da81930891 0x218a3ecc3f10fb1 0x19a2436c65b101a)))) (q (q (q (w 0x1c1229ec53d0fb2 0x19a61f883b501b6 0x168a480c1c30b45 0x14922d1c1c3058e) (w 0x2d405f86d5031a 0x1d42252c79d094a 0x1cec07680b50e0e 0x19742c6862b094a)) (q (w 0x1ad427785010cce 0x3b645383f10f3a 0x20d2252c3b51031 0x149628b83f1063e) (w 0x39240cc37311fd 0x5140af48ff815e 0x11a43868924926f 0xec431c88629283))) (q (q (w 0x1cc4022878a9293 0x1d6c1db825f1146 0x1c1a022c6790cee 0x6c405f8677909e) (w 0xce439884f70452 0x1d1c3c480450d5a 0x14f427c851d0a7e 0x11a41fe86cb08d2)) (q (w 0x11623489410f22 0x1a8c08082290e49 0x11a60e183b90d3a 0x1a9229fc6210d61) (w 0x97423446798772 0x21cc1d988a30a7e 0x145c43b44698cf2 0x21cc1f881270a7f))))) (q (q (q (q (w 0x11a448e83b30e36 0x12b427282a4824f 0xfc435f85af0a66 0x16be14e844888d3) (w 0x1af218fc533063e 0xa941c3819f0b5e 0xfc4234831f09ca 0xc7e1d98873033f)) (q (w 0x21cc12e853d008a 0xc7a022c53d008a 0x14f6439846984ba 0xf922d7c3090561) (w 0xf9643186390abe 0x1f2c3e482c3066d 0x4740dd858308e2 0x168a19bc0f902de))) (q (q (w 0xaa43c544718902 0x192a31cc3911296 0x22dc3df82150676 0x2ac012854708c6) (w 0x9b4250823909be 0x17b422d84a30792 0x17a422681b1038a 0x197431586670abe)) (q (w 0x13f432d880d0f92 0x1e22055c4f1008a 0x122431c80ab0552 0x2ac36d886a8157) (w 0xec433340ab89f2 0x178c0ba869a838b 0xf8421b42a98866 0x23d434e433b86b2)))) (q (q (q (w 0x16cc37f42a98552 0x9b416587110df6 0x11428186670abe 0xec605588a70506) (w 0x2541c5837f05fd 0x1c409581290582 0x1fac05280a300e6 0x7a4100820b04c6)) (q (w 0x145c1e48531096a 0x10cc217835302e2 0x154c05d86d480e3 0xc3426d82f70076) (w 0xbac09e845b0ada 0x102431581b1125a 0x1dbc37586df080a 0x19741e484a30816))) (q (q (w 0x196c3e486670b56 0x114453876f09f6 0x13ec32e862b11c6 0xee453876f008a) (w 0x1aec2ed814d1015 0x128c37086eb0dbe 0x1c4c3b788a70792 0x18ac333855f0076)) (q (w 0x229c3b784fb0cba 0x188c038840b008a 0x1143b784fb0cca 0xfe41fe83d909f2) (w 0xaa201dc8a70fce 0x10cc0b882e304b6 0x1c61fe83d9008a 0x188c038840b0de5)))))) (q (q (q (q (q (w 0xec02285030cca 0x2ac1d888a70fce 0x1c643186ce8077 0x1e42095c7dd0a65) (w 0x4f6055803b8076 0x232a100c25b11b9 0x18c42b42a980c6 0xbae07e878e85c7)) (q (w 0xec624a84630f45 0x22dc2d6821508a5 0xaf21d8c3b108c6 0x7e17282df003e) (w 0x1aea15ec54d0a05 0xb1c23643e18b3a 0x114e0138458880b 0x188435786630d45))) (q (q (w 0x143222cc76f09fa 0x13f2055c0ab07e2 0x1bfc38a84ef10da 0x16ec02280ab0e22) (w 0xfc428e80d28157 0x118e163883c81a7 0x1f6201dc0ab0075 0x11b201dc03b0156)) (q (w 0x19404140ab8eb2 0x12d620d890e892b 0x137e07981730239 0x6ac08784590fb1) (w 0xee022813d0076 0xec334813d0ad2 0xa340b64459827a 0x5b601d813d07e2)))) (q (q (q (w 0x240c09e870701a5 0x116428186670b1a 0x5b405a803b008a 0x4f422c80ec8077) (w 0x15c201dc4890076 0x252439e40a7814e 0x219401d879f0f52 0x242c2a784a081a7)) (q (w 0x34c432875281db 0x221424740d38076 0xf9435740d381a6 0x175a09ec4810b46) (w 0x1e2c358859d01f2 0x34c1148517027a 0x5b623886a2827b 0x4f6069813d0e6a))) (q (q (w 0x250a146c03b0ea5 0xa341a685090d42 0x1d1c3a5813d01a6 0x34e09e8729027a) (w 0x1b7a09ec03b0f71 0x49c357428d8ebe 0x49e01d86210d6e 0x123429283830d6d)) (q (w 0x49e069803b024e 0x12042d1853d0ea5 0x49e09380d30076 0xec093831f0f51) (w 0x182c2ca80d381a6 0x24043a9412781a6 0xb1c01d879f08f6 0xce40694127824e))))) (q (q (q (q (w 0x97c35a4127824e 0x24043a8431f81a6 0x49c472813d063e 0xce43d44127858e) (w 0x49c06987a70076 0x34c1c8894a81a7 0x6aa093c03b0f72 0x34c09380450b6e)) (q (w 0x6aa09ec127110a 0x11419c848b10ca 0x34e0698127027a 0xe72093c8b50f31) (w 0x140209ec37b074e 0x6f43f8431f8ff2 0x20618c80808673 0xcc419784db0729))) (q (q (w 0xce443d82568633 0xcc611480b90182 0xbdc07480ef0aa5 0x6ae02281aa869b) (w 0x126a1cac4830ef5 0xec1f485190e12 0x13fa1f2c241074e 0x69c275416582ca)) (q (w 0xa1c29a43e9834a 0x13c446d4287895e 0x216410781d888b3 0x1322107c1b100de) (w 0x1634495449b868e 0x1a409a44af8cce 0x13fe1ca8784826b 0x142619e801105a9)))) (q (q (q (w 0x14ba28cc4170dc5 0x1408545319192 0x14a4267852c8a7b 0x47400e8118899f) (w 0x14b6130873c8a53 0x16a22a6c2771111 0xac41ce456981c2 0xf0c1d842b1855e)) (q (w 0x1f2440683570e3a 0x16142c1832f0c56 0x11843e0811d0b86 0xf0e1638479089a) (w 0x165620f841d0b91 0x11ca2d1c03b0e5d 0x1bea2d4c1a70346 0x68427684f103ba))) (q (q (w 0x16de321871e83bb 0x111a1f4c37b07d1 0x11bc38f45d7875e 0xfa628b83e88bd3) (w 0x182e20e841f0611 0x147a31cc47f0a01 0x714280451f88c2 0x2214350451f8a3e)) (q (w 0x1c4228fc51f0e46 0xb5228fc51f09ee 0x147c2f04643867a 0x92e12d824a8a3f) (w 0x6840d2851f0df6 0x10642eb451f8d42 0x170447585c48baf 0x30405c88f08b83))))))) (q (q (q (q (q (q (w 0x242c2a681c104e2 0x157c10788591046 0x6c438c87030b56 0x1786114806f09ee) (w 0xe7a325c3f3071d 0xf9c22146638216 0x69412546698826 0xfcc2b4424b8342)) (q (w 0x198e20c86628ad3 0xe2a33cc3ad0739 0xa4415046bf8752 0x1b8e1f983868db7) (w 0x5a381c17d0ca5 0xed43254719829a 0x1c6e20980528c97 0x1ae214cc36b0531))) (q (q (w 0x1c7601d88bb09da 0x12822a2c0b90a89 0x1c963ff87cf10ba 0xe5a3acc48b0995) (w 0x15c42a380f91222 0x102416287c08f1f 0x1e660e188508813 0x27233bc2290ced)) (q (w 0x2760c480a50686 0xb320dcc2370371 0x1afa166c1c3058e 0x3c410b46bf86f6) (w 0x142210bc0bf0fda 0x110c22383e707de 0x41603781048f7f 0xcce037833310b1)))) (q (q (q (w 0x1f061fd83ed0015 0x1bf23ecc2cf1101 0xfbc39c47dd889a 0x17407a82ba8e73) (w 0x2bc059815880bb 0x2fc13c82388167 0x5161e981448473 0x3041e9c2710671)) (q (w 0x1fb4411854d0172 0x13b42e9855f04ae 0x122404947f18452 0x13b41f1875c8127) (w 0x45608a84fc8ebb 0x1fe61f181750865 0x60629d81810eb9 0x12823aec1b10fb9))) (q (q (w 0xfb41c447dd8b82 0x1f7611487dc9017 0x13840d983751031 0x192a1bac62b08ba) (w 0x12f424744e181aa 0x206618e85c88c97 0x172241ec3cd067e 0x193a427c36706c2)) (q (w 0x11ca42ec109020e 0x14b4285457f8afe 0x1232432c3b709f2 0xfac2e487c7059e) (w 0x7b414786c707ba 0x231c41686fb1286 0xf761bd83a90e7e 0x1cfc1ee80d30e5d))))) (q (q (q (q (w 0x1b1e00280e487bb 0xde2435c8ff03bd 0xd942e443798312 0x1124209886d86be) (w 0xfbc2e444138886 0xf9c209888f10ef 0x21ee14b84138826 0x111c221833d1031)) (q (w 0x146c33c850b052e 0x19e620c85390fa2 0xdba40cc297088d 0x111c22b884f063a) (w 0xa5c260846b0886 0x141c285887b091a 0x19e61d686790832 0x2292209c3a70825))) (q (q (w 0x1cd22f8c4310be2 0x1cec39e887d051a 0xa3639e88650d46 0x1cf414688730e61) (w 0x8bc19c428d8e5e 0x138c4598758909f 0x135425e813f1146 0x1cbc37d84710e6a)) (q (w 0xa3413086a30f66 0x57243dc73b0e7a 0x1084105829707aa 0x914263883d067e) (w 0x4fc24582190eb2 0x147437d84bd04fa 0x11c439a421987ba 0x1a8c39d887b0432)))) (q (q (q (w 0x1cbc14682610f66 0x21bc2ca42198e7a 0x12f413e813f0916 0x1bc0b7428d8df6) (w 0x1cd407881c30843 0x1cc436f8179051a 0x1ca439e82190cf2 0x14b409f874e8433)) (q (w 0x1cec37d82190d46 0x14b6463873c8433 0x10843acc0f10dbd 0x1a8c10c86c102fe) (w 0x70c33c873104c2 0x1ecc39d828d0e6a 0xcda146c73d0a5a 0x1bc2388735097a))) (q (q (w 0xa3439787b30a0a 0x1b041d9873102fe 0x1cf443286a30432 0x11c439442198e76) (w 0x1cec10c887d0e6a 0x1cbc39e88650d46 0x5b43d94219851a 0x228c39a850b04c2)) (q (w 0xa34397873d0432 0xad435f416d8e76 0x5d43604219816a 0xcde32584cc851b) (w 0x108639888030825 0xb52282c595073d 0x10da296c4570ec6 0x20f440d464b857a)))))) (q (q (q (q (q (w 0xeac1ce46798682 0x19e417e476386f6 0x5960b2811c8cf3 0x1ece1f3886d0e75) (w 0x192a1e8c3d10bd5 0x1d8c34286a30306 0xf641a9833d06c6 0x1cc429d8489107a)) (q (w 0x1cec33c873f0f66 0x21941e885c890cb 0xf4639d831d107a 0x1cbc2c8c5910dbd) (w 0x13b41ec835307a2 0x1ecc398853b0912 0x1b7a1e8c6790e7e 0x17241f686c102ea))) (q (q (w 0x1224389831d06c6 0xd4c33c873f09da 0x5ec36f47b387b2 0xd4c38987b30d0a) (w 0x19e439f84ed07b2 0x10fc20947b38912 0x190a209c7b30e62 0x21b422b83cf0e36)) (q (w 0x104c29d8731087a 0xf3e1e886790e7e 0x1cea1e8c7d10f8d 0xf9c43643cf879e) (w 0x1cc429d85908827 0xf641a9873b0826 0x1cbc33c873f09da 0xf421e7c489079e)))) (q (q (q (w 0x5b21a0c341067a 0xdec1ce43cf879e 0x16542f544138752 0xa361468432887b) (w 0x14b221fc41f1035 0x10442e4843d0b2a 0x14741ee873d0b46 0x1cf42d183ab0a2e)) (q (w 0x110a1eec51d07ba 0xe8221ec447079e 0x8942be445785a2 0x164606c88b88afb) (w 0x22bc20c81210879 0x2172090c3ab06f6 0x190e1d5837b0b22 0x141420183fb0519))) (q (q (w 0x13ec3328623073e 0x1fd41bd84ed0a76 0xfe4282428d87b2 0xeac1bd828d0e7e) (w 0x3341c486430dbe 0xa361d5837b0c9e 0xeac1bd804d0741 0x19e42c8828c8cf3)) (q (w 0x1cc2146c3ab06f6 0x82090c28d0242 0xe84026864f019a 0xdec090873d0b22) (w 0x116a010c6430756 0xce439981ad094e 0x96426e822f0462 0x19742e9862b04aa))))) (q (q (q (q (w 0x1cdc39584fd0cce 0x1fd427687290032 0x66073885d02da 0x1cea026c4190879) (w 0x6429d81218842 0x99439d401982da 0x1cfc01a82fd035b 0x21741d5837b0032)) (q (w 0x9cc0c386c08033 0x149c29181f903ce 0x19242d6851307b6 0x113c39b872b0976) (w 0x1f3c185812f02e2 0x188c32d880d0cba 0x1fe42c7412f8cca 0x1cec1ee873f025e))) (q (q (w 0x11343f28199042a 0x1b7c28287f50042 0x100c45787310fc2 0xeac1d082c3073e) (w 0x196c406837b0032 0x1cea097c6650c46 0x10cc1f1873f07ba 0x1a1406486c102ea)) (q (w 0x4bc39a82d10d12 0xe8436f80210df6 0x100c45787310fc2 0x641bd83ab073e) (w 0x8639986650c46 0x1dbc01087f50a05 0x1cfc20885048043 0x8439d81210a76)))) (q (q (q (w 0x5b400c83ab06f6 0x8606f89308033 0x22b40cb80af055d 0x3436340af8826) (w 0x96446f80f6801b 0x2b405a831e8193 0x13207bc2b505ba 0x5e436f4121874e)) (q (w 0x1a8c0b881210e62 0x249439f41218032 0x1b041ec86fb07c6 0x1a8c03585c2825f) (w 0x79e34283530586 0x79a10ac51b0985 0x10f40738441032a 0xe9c4578419027a))) (q (q (w 0x5b43fa801906f6 0x7840cc41e78242 0x3dc41941998fca 0x1ccc09087f5017a) (w 0x17d40b680190d46 0x13b43fa84fb0cca 0x5b40f387310a76 0x163403f40f78586)) (q (w 0xe9435184fb0cce 0x1fd400c837b01ee 0x1cfc29d84ed0242 0x79c398816d0b3a) (w 0x3de003815a80ff 0x294023802100ee 0x62404582250146 0x10d42b383530d0a)))))))) (q (q (q (q (q (q (q (w 0x13ec332873b0c46 0x1cfc29d84ed0d46 0x165420e816d0b3a 0x4840f387310806) (w 0x1fc0b680190fea 0xf640f38731025e 0xd405782f08043 0x103203fc37b0752)) (q (w 0xf9c43b40af86aa 0x56e4668388825f 0x24120f0c0c10a89 0xc620f3c53b0aca) (w 0x2fc3644273865a 0x1a12146c72f0d56 0xec216ec0bf02fa 0x3bc2a3431988c2))) (q (q (w 0x12240e640e981d2 0x65428c41cd80de 0xaa402d8546865b 0x7ae23e81ea80b7) (w 0x46c24a81730191 0x174c2c685f5023a 0x199c33285e100de 0x16a424182c30a02)) (q (w 0x7ac38a8711097a 0x1c7c1f4872709da 0xb0c23640c981e2 0x12f424184730a02) (w 0x68c0f587150e22 0x1c9c276871f034e 0x32606487090076 0x68e0c383fb0e1d)))) (q (q (q (w 0x9e41cf80170c16 0x1c9c05a80e704da 0xeac3f682551046 0x174c2af837b07d2) (w 0x251c333861d0362 0x11bc11484750a02 0x77438a87110df6 0x324323851f0496)) (q (w 0x3c0048013009e 0x32637f86dd0e3e 0xfa430e41a783da 0x10cc2ad843483bb) (w 0xfbc33a41eb861e 0xfc42ea42a987ce 0x2060fd8080861f 0x14520fdc1930bad))) (q (q (w 0xe0438d43a189ea 0xec61d986e28703 0xd021eec41b1125 0x1141284341883e) (w 0x103627a854c84a3 0xf42209c48108c5 0x120408243d1883e 0x108623d875c820b)) (q (w 0xb32227c4f30e49 0x1f842b542cd8902 0x27e04a809e88c7 0xd42237c51b1075) (w 0x9e43f1435186be 0x1064029448189ea 0xbe4470882a894f 0xd0440c44bb89ca))))) (q (q (q (q (w 0x231c1f783e70a92 0x10641d6872700fe 0x110c18e84468a0b 0x145624389288a27) (w 0x146645184710f55 0x1eea28fc4e31235 0x1ae428287870a32 0x173c12b43b98772)) (q (w 0xee61d983b88a0b 0x14661b583f30891 0x1bda291c3b90ea9 0xed440f452782f2) (w 0x1d5445f89528a8b 0x1bdc20587a10a8f 0x15162a287950a9b 0x156e39384910f75))) (q (q (w 0x15142b2c25f0f79 0x229402a84308a8b 0x18243e485f30c3e 0xad41ec85f080ab) (w 0xe5c1b8889d0fd2 0x159424488f900aa 0x1e5434c86f70816 0x5c40c98125031e)) (q (w 0xb202ac54501ce 0x156a016c59109d2 0x153c3f6405580aa 0x1842092c4f11046) (w 0x7f21b8c109020e 0x1e5406d87270326 0x1543c341fd84b6 0x4dc01683710a9f)))) (q (q (q (w 0xb612d80db0262 0x90c03a83cd0091 0x64444f837b005e 0x63c0c385450f0e) (w 0x4cc01681fd0846 0x16f2017c25b01b6 0x1e1c44f81090526 0xbc09180db00aa)) (q (w 0xeac2a7402d805a 0xb6016825b01b6 0xaec2c184d310b5 0xbe03780f110aa) (w 0x126105832b096d 0x215202ac2bd02d9 0x1942a9407582f2 0x1c5c02e81650462))) (q (q (w 0x1a8c395872901e2 0xbdc0b6853b09da 0x1b7c3958737080e 0xcbc00c87f506b2) (w 0x14ec09084370866 0x14ec02a816d0042 0x249200cc16d0fea 0x6439f81ad05fa)) (q (w 0xc0c21e40198df6 0x98c17740218e72 0x17626d850e80ab 0x6cc225891b03a9) (w 0x952090c4870a1e 0x48e3e587c910a6 0x5b2099c2bf071d 0x122405e416589f2)))))) (q (q (q (q (q (w 0x5b60448222817b 0x482041c0670105 0x19e04180670586 0x254a041c0f30735) (w 0x1b7c090c1010816 0x1cf400c872f0e66 0x660b287290e62 0x8600c83b50041)) (q (w 0x1cca055c0ab0e51 0x6460b2873d09de 0x844360858d05b9 0x5c40c681950cce) (w 0xe9c02685010eb2 0x59439e80190fea 0x52c0b3404d8e52 0x1f3c1a8852b011e))) (q (q (w 0x199c32e82c30b36 0x5cc280863308da 0x1b7c23a85110946 0x4fc26585390992) (w 0xfcc25f841b0d82 0x1bec1ec83cf025e 0x6440b2873d0032 0xaea047c72901f2)) (q (w 0x5c40ca84750de2 0x106c222813f0996 0x6437d835f097e 0x4be0c881650e7a) (w 0x52e26484b103d9 0x11bc25e886d0b92 0x1bec28080ab027e 0x1cfc047812f0032)))) (q (q (q (w 0x3e40b2873d0b46 0x1ca40c8804d0e5e 0x200c010404d9226 0x64211804d0d46) (w 0x8618d838e8033 0x13603581770575 0x1cea047c3010429 0x1c2418340198032)) (q (w 0x4be0de88368157 0x12420b2c41b1119 0x23f4373416784b6 0x6b620d86a88323) (w 0xfc40d683e50849 0x59c00c41b38f06 0x12f409f814a83fb 0x1d120a5c3650e12))) (q (q (w 0x174c1da86ab0352 0x1dec23b85010cce 0x1124373814b0efa 0x6cc3c384ed06ca) (w 0xf1419a414b8f06 0x75c1ab857502d2 0x196c2d5862b101a 0x70c03686670cba)) (q (w 0x1a3422684770c72 0x11bc2ef877d0e8a 0x6b401f83bd082a 0x1e0c3ab877f0296) (w 0x1dec0d9878709da 0xc741f3803e8297 0x9e444c416986be 0x1aac10b87448367))))) (q (q (q (q (w 0x1b9c20d8447076a 0xf9c1f9803f0d92 0x52c0b488f707de 0x5cc2ec41698f06) (w 0x1aac1f986c90dce 0x66c333858d02ce 0x1c240b480190e8a 0x52e3bd87830296)) (q (w 0x239a0b3c1a90dcd 0x620b4c3e7082a 0xb2c10e41a98456 0x75e28b870903da) (w 0x1e1a105c6010c31 0x52c3bc853b03ae 0xa4c3fe414b8f06 0x75e3c1814b0e12))) (q (q (w 0x3c403484ff0575 0x13b40b884f90e8a 0x1a3437388050d56 0x1e1c29d8779032a) (w 0xfa0a5c14b03ae 0x1e5201fc4150836 0x172c28042118002 0x160c2c587cb0cca)) (q (w 0x85e3b28500842b 0x1bc10ec7650575 0x8ae0b8822381f2 0x3c40bc821510a9) (w 0x1e5401686b90dee 0x22aa121c7fb0eaa 0x954113824d040a 0x3e439386670ba6)))) (q (q (q (w 0x85c01686b90f0e 0x63407083f302c2 0xbcc36c82430ad2 0x19a210bc7550ff6) (w 0x179c1c34243874e 0x1f642a442bd87de 0xdec1d38243057a 0xb435c83910422)) (q (w 0x1e1c3fd82228423 0x1ae437b81730422 0x8463aa8217005a 0x8443d581c3005d) (w 0xb435c86f702e6 0xbe3aa87fb042e 0xe4400088e90f29 0xaea108c02d0d72))) (q (q (w 0x39c0ca869900d2 0x1e1c00082110f2a 0xb435c87650456 0x1d543fd802f02e2) (w 0x1eac43e87ba805f 0xb435c825d08e2 0x43aa802f0f7a 0xbc3de83b90f2a)) (q (w 0xbe01686b90eaa 0xdec2f784c51279 0x85e08484568423 0x23a111c231109d) (w 0x70c282422b883a 0x76420685f88463 0x16342d5855f0f02 0x8c61148230857b))))))) (q (q (q (q (q (q (w 0x110a15fc1b10fe1 0xe3a16ec18d07e6 0xbbe1ec85210cfa 0xf2432088c5049d) (w 0x128c2be42838506 0xe344ab893685e7 0x57e0af84e507ae 0x75a17bc02d0d71)) (q (w 0xec3bc41d7808a 0xc0e291879485fb 0x230c40e80b505dd 0xf42177c1b10c56) (w 0x201a183c4c1059e 0x113a195c1b10ffe 0x242a197c32b07b2 0x400c43359086))) (q (q (w 0x1d603a86f686a3 0x5820a2c14502b1 0x21d419941598436 0x5e43e180f30586) (w 0xedc352806f0dc2 0x1d4424588a3097a 0x1d1210dc91f0e92 0x86e3a8821b05ea)) (q (w 0x86c1dbc4270031 0xd210dc7510916 0x122c21343b98f82 0xf1610484b6877b) (w 0x34611980d10499 0x8ce11481b10df9 0xaf21bbc25d06ed 0xaf627a8229025e)))) (q (q (q (w 0xb9c26883590f1d 0x17dc3068631007a 0x19dc05c80c1057a 0x13c24381b1046a) (w 0x13d407c806f0452 0xdec1d48386807b 0xdde070837685cf 0x134415b879b0f1d)) (q (w 0x8a411a804f007a 0x19dc06080b9016a 0xaf4318860d09ee 0x3e403781b1090e) (w 0x2c3e08132807b 0x40c164839a8267 0xade08486148207 0xaf635a88d510bd))) (q (q (w 0x13c12a822304b1 0xf3645187908793 0x14fa170c2c305c1 0xcf42bf43cf87e2) (w 0xf9c1df43d18982 0xade15b82aa87af 0x157c09786a701d9 0x3b6114804f0ba6)) (q (w 0xf4e027827707a5 0x41c15543e58476 0x1a0c2e642ab856e 0x131c483844b0946) (w 0x1a8409f84d5097a 0x34c35c84f3090e 0x221435780190362 0x1ad215bc8850d6a))))) (q (q (q (q (w 0xade44282b70916 0x221415b83bd0d69 0x1aac17a82bc856f 0x202a15bc885056e) (w 0x228c3ce42f586fa 0x1096069877a880f 0x10b2213c8a30f75 0x1f0c379442d81f2)) (q (w 0x16ba21bc7910f06 0x20bc239443d8016 0x100c0b887d4889f 0x6225bc4410892) (w 0x43bc45058c0e 0x10fe260843e8a43 0xecc00c83bd0f21 0x415b44c18a0a))) (q (q (w 0xdd2000c0190982 0x135c26d835905ae 0x189c3eb83970862 0x163420582c90f92) (w 0x10dc20485850b06 0x1bc42a84f30de6 0xe4421187ad0f3a 0x641de86d48593)) (q (w 0x5fc1f182c885af 0x3e41de804f05ae 0x34c01784750436 0x130415b8001076e) (w 0x5c40b5402f8032 0xa4412a82a10ba2 0xddc418822700de 0x3e4017828101c2)))) (q (q (q (w 0xadc10d825d0002 0xd6c34a40018032 0x1d60788074805f 0x195416184030afd) (w 0x5bc2c181bb0246 0x5ae03780f910aa 0xcd2148c0110879 0x1de414686c902fe)) (q (w 0x24941f883fd00de 0x1dec384821b0452 0x43c000823704a2 0x21040da4251856e) (w 0xcd2032c06510ae 0xea412841b580de 0x196060806484a3 0x1f2c485811104ad))) (q (q (w 0x21642d385a50ffe 0x242a146c06f0452 0x37c21542c98f6e 0xa2438289230256) (w 0x4ae1fe82511146 0x1b5437980f10469 0x86c0008229056e 0xb5e49f8924846b)) (q (w 0x4ac12888a30469 0x142c0cf87908257 0x9444518001046e 0x944203412b8256) (w 0x18c164412b8256 0xf9412b40638182 0x13d411485d30abe 0x14ac0358080846b)))))) (q (q (q (q (q (w 0x15042c9856304d2 0x3ac07a801b0006 0x464409815301e2 0x162c2a88673023e) (w 0x9e41f185c70abe 0x8a402784f50902 0x5fc00080bf0436 0xfbc1354003856e)) (q (w 0x218403f839907ce 0x1f64451871f027a 0x228c3c1841906f6 0xea43bc401b879a) (w 0x1e1a00dc01b0766 0x1fe00d812b0006 0x1fc1d48003084d 0x1f8200dc12b0036))) (q (q (w 0x1c00283b90216 0xdec1d482b7021e 0x1854073845680ff 0x77c05a80cf0592) (w 0x1b543ce807f00de 0xadc10d80010452 0x1fe1d488a306f6 0xf4a040c06f0591)) (q (w 0x5e404083330172 0x16ca067c22901e2 0x21542c280cf0ffe 0x8a4078817900c6) (w 0x6e00d807e819f 0x6c1d988a30f05 0x86c06786e680ff 0x1dfc09587870002)))) (q (q (q (w 0x1fc3bc877b056e 0x210446b401b8036 0x1edc240407f8232 0x5cc03f40eb817e) (w 0x12f4293816a80ff 0xadc181801b0436 0x127207ac12b0f76 0xe2425b83dd0636)) (q (w 0xfcc17a84d1071e 0x3ac36a879d0766 0x8a400d80f901ea 0x46615b80010436) (w 0x1e440b5c0cf0de5 0x2e411a86310232 0x20403181b1016a 0x122c3d6879d00de))) (q (q (w 0x3e4000822908ea 0xadc00d80f50436 0x43d6816a80c7 0x1e7407a82b70436) (w 0x1b4401e86cc8103 0x12436283d502ba 0x21bc263833f11de 0x4fc14782970996)) (q (w 0x135443e84bd04fa 0x421180030102 0x3d41c8812b0436 0xadc00d84610b6e) (w 0x124025400380c6 0x131c21d833f06da 0x4fc14b84cb10de 0xe6c16181e3105e))))) (q (q (q (q (w 0x100c48c85d10aaa 0x21f425e84e30bd6 0x4ac00084d51146 0x11842db821b01f2) (w 0x245403182b70036 0x62000c0630006 0x97400c40038502 0x420a808e8037)) (q (w 0x12e12f8018807b 0x107c3e383471035 0x5d420581e680c7 0x1444410408187c6) (w 0x203a047c5390992 0xe2a07ac189044a 0x3c4026411989ca 0x5762b480188257))) (q (q (w 0x155a0b5c0e10031 0x107429641e389ea 0x3840ac421b8602 0x56612d801881c3) (w 0x80613c82010031 0x6211ac34103f5 0x91c00c42518516 0x9261248018848f)) (q (w 0x6212dc27f0031 0x93400c40db81b6 0x93e1278018849b 0x62072c23701c9) (w 0x8dc13140dd81ba 0x97e44f801884bb 0x62101c2030031 0x242400c40c7818e)))) (q (q (q (w 0x7de0fb801884c7 0x62134c6410031 0x16f400c426b8922 0x9fe1e0801884fb) (w 0x2c202fc05f0031 0x8dc0cf40b1846e 0x92e1258018833f 0x23fa0d5c2370355)) (q (w 0x71c00c4281846e 0xa2e4768018838f 0x21aa15bc5870031 0x8dc00642c9846e) (w 0xb60168018801b 0x6202ac23700a9 0x2ac00c423785ee 0x34606880188157))) (q (q (w 0x62141c2830031 0x38400c42f58a42 0x199c2e981908033 0x1d140a582291002) (w 0x1df40b3874481c3 0x173c3bd41678002 0x1df43a2801b02ce 0x3042b041678002)) (q (w 0x1f2c0fa86e685ef 0x70c11481050b4a 0xc0e47b80010efa 0xba60e182e90ae9) (w 0x174c19ac80d0af5 0x7f21bac6670cb6 0x107429c4377831e 0x102c3a0438b8a36))))))))) (q (q (q (q (q (q (q (q (w 0x9e43ee43998202 0xdd60e183748737 0xa140a2c14502c1 0x70407f8256876f) (w 0x7ec18e88e681ff 0x52c28142578832 0x13e427f84fc8773 0x1de21dec4f10296)) (q (w 0x4c401283b50f5e 0x176c09280b50ae2 0x1d5c3bf877b11ee 0x19942fa86670abe) (w 0x3ec35584890296 0x6f40e086e7085a 0x174c3ed80e7104e 0x98435541318cce))) (q (q (w 0xc5c254416782ce 0x20140c086c88383 0x59c4394261830e 0x59c42643178f0a) (w 0x9ac3c143c18f0a 0x219c08a426b8e12 0x15c400e84890262 0x1fb40aa81bd01f6)) (q (w 0x157c41387db01fe 0x43c3bf86670ba6 0x8a427886e70296 0xef41e041158782) (w 0xce41e9890c8263 0x6bc41387db01f6 0x197408a85d30f9e 0x1d5c3bf81310cce)))) (q (q (q (w 0xf0427886e70296 0x51c1e081a703de 0x5840ff82a0822b 0xf040d3811507b2) (w 0x16743c3411584d6 0x23dc0924115822a 0x209c07f8131837a 0xef433385d30abe)) (q (w 0x8a437387570efe 0x4540a3c6c90782 0x23dc11f411584d6 0xe5427e86670abe) (w 0x52c06d84f10452 0x45608a80b50782 0x4540d48285028d 0x4561e081a70e12))) (q (q (w 0x5541d081b10381 0x1f3c333855f03b6 0x9843c341478cba 0xd4c17084728383) (w 0x128c22e84c90896 0x15c400e856d004a 0x1dec47b890b024a 0x3ec0dd81bd097a)) (q (w 0x3fc12a82530efa 0x157c31585f503a6 0x199c32e86650ba6 0x8a414a839509fa) (w 0x1dfc0fe811509e2 0x52c08787570e12 0x761e087450dce 0x1d5c3bf813104a5))))) (q (q (q (q (w 0x157c07f87450452 0x8a427e86670ba6 0x3fe3a2814b09e2 0x1b9c07f80ab0381) (w 0x1a340c386c90782 0x13e427f801d031e 0x116a00ec7830782 0x10b41e4877b08a6)) (q (w 0x6440f784d309ba 0x19742e9862b034e 0x1d143bf83b90cce 0x128c26584750d56) (w 0x211417a40ab8992 0x199c34685d306d6 0xe5410a83b9026a 0x1aac3a286e7085a))) (q (q (w 0x456384813e81ff 0x2ae08a80ff0155 0x196c40685750ef5 0x12f43be83950772) (w 0x1e0c3a280ab0972 0xc0c17a40ab803a 0x1e140b388730e8a 0x7600e86ab0156)) (q (w 0x1d52055c3e30cbd 0x78a07fc6c304f2 0x200208ac27907c6 0x10b43a241318e16) (w 0xdf414841678cc2 0x9b4100419186fe 0x76e1fd84008383 0x26628181430131)))) (q (q (q (w 0xeb4441838105a9 0x110425d85088287 0x50a0f1c4e5073a 0x1f6a0a1c0010602) (w 0x14f20ffc8270082 0xd143c24007800e 0x9b414e8873128a 0xe8a100c16702e2)) (q (w 0xd7c46842538502 0xdec29987010402 0xbe405a82a509ca 0x14ca100c3f10d02) (w 0x8041c484e50526 0x24ca100c3f10d02 0x74437a42618e46 0xecc1d387850dae))) (q (q (w 0xec07041d18402 0x167410083a703a2 0x21cc1d9819e83a3 0xe2419e8252833f) (w 0xdec1d382dd0882 0xec3558417098a 0x12940e8819f0d6e 0x23043cf41d187e2)) (q (w 0x8062448475090e 0x80610084870849 0x1432129c0d30039 0x9ae39181d10ece) (w 0x94c135846910f1 0x4c007810a84a7 0x123c23585310596 0x112414f85b50992)))))) (q (q (q (q (q (w 0xfd4256853506ca 0x38607086aa8217 0xdec1d3810b0549 0x13e401d862101c2) (w 0x9b434f40e184a6 0x90405a83bf0d7a 0x127c1bd83a70bde 0x38410081d10452)) (q (w 0xf3a085c03b003a 0x74643983b3053a 0x7440d584710f51 0x42c18b80e11022) (w 0x38440881d10d6e 0xe9c3e9410b8216 0x42e070810b06f6 0x42a0d5c48d0a0d))) (q (q (w 0x2042085c0e10a4a 0x7a085c10b129a 0x7e2fe835d0bca 0x4120e8c487065d) (w 0x4da082c06f10e2 0x142c8827d0526 0xeac06d815903be 0x4de00e825f06f6)) (q (w 0x8064a6882504d1 0x93c0478207066d 0x1dca120c25b0442 0x922084c1070212) (w 0x564145424989ce 0x70c3908574849f 0x94e25c84bd0f52 0x132417d833f06d9)))) (q (q (q (w 0x1e7c129825f8a72 0x4fc08081ed040e 0x1bd43dc875306ee 0x56412481370722) (w 0x89c0e381a100be 0x94e0ac884d049e 0x9ae3a382e90f15 0x1e2436680810dd5)) (q (w 0x1c4c1a9824084fb 0x14dc27c84ed02e2 0x19743e784bd0b76 0x61c0f6827d0b02) (w 0x14ec09b805f03fa 0x5644a7802d04a6 0x1aea120c1c70342 0x9041f186c30d16))) (q (q (w 0x14ec2c086670ba6 0x7f40c3827d044e 0x94c127894f005a 0x4dc0e381a100be) (w 0x89c25c84bd04d6 0xb40fe818704fa 0x17c129824f129e 0x97c09b81c70342)) (q (w 0xddc09f81ed040e 0x56412481370722 0x7f60e381a100be 0x1e4436a80810de5) (w 0x5640c386da8103 0x17c09b8081038e 0x94c0fe8283005a 0x6a40ac81c70342))))) (q (q (q (q (w 0x252016c0db0496 0x87c01b80a50686 0x14ba01bc073031e 0x205c28a405f8eee) (w 0xf8c26740738362 0xe6c3de408184f2 0xfac00841598f3e 0x3ec12a41a187f2)) (q (w 0x15cc19880c50dd2 0x55413c854b0b62 0x242c0d8875b0f1a 0x1322062c5b30452) (w 0x23ec2598287063a 0x43c98265034e 0x12f41c5870d027e 0x4bc20680c481f7))) (q (q (w 0x157c31585f500ce 0x197433285d30b56 0x13c411488a10cce 0x19e00087930912) (w 0x12c4264831d0041 0xe940e484728043 0xb3c2f587d109c6 0x1ab2062c4bd083e)) (q (w 0xda409b868f0256 0x1d1c37484c900ce 0x13b41c881ed0962 0x20e43c480fb0f2a) (w 0x23ec0008793027e 0x1c3425e838b018a 0x17ac28f825880cf 0x11b420185d30586)))) (q (q (q (w 0x1ab4280861b0cce 0x12f42418947005a 0x1e4c17e879509da 0x1de437481010002) (w 0x19e3c4874700ce 0x8d2062c2210419 0x8c05340fb875e 0x22405981448047)) (q (w 0xec3a240a784a2 0x236414280548167 0x116402686c30d0e 0x195c27886ff01e6) (w 0xed435287610e8a 0x24202ac3b30ea6 0x8a411884210226 0x183c1a884f30362))) (q (q (w 0x5c05287028227 0xadc12680030536 0x183c16085e1064a 0x1c1c30180b506a6) (w 0x19940b8858d0bea 0x122428082bb0cce 0x1c54000877309da 0xad403b847100de)) (q (w 0x43c15681a5010a 0x1152042c61d01f2 0xb0449783a707de 0x191c37f80850257) (w 0xc6c0698611106a 0x4ac30e82ad0642 0x19ac4a640858582 0x4ae15a86bd04da))))))) (q (q (q (q (q (q (w 0x4de15681dd0e4d 0x55410781f910cd 0x18ac335809308be 0x19740d885ab0abe) (w 0x18fc1a880990cce 0x183c27782b50c0a 0x21432681370a76 0x1bfa09bc2ad107e)) (q (w 0x21432682b50226 0x4dc39180010c7a 0xfa43934113855a 0x44e30e82ad0226) (w 0x18440b081c1002d 0x2d4329812b031e 0x128448587af04da 0x1974332855f0bea))) (q (q (w 0xc8419285010cce 0x8a43b982c1107e 0xeac312888509ee 0x187408986a10496) (w 0x21432682ad056a 0x76c32941138c1e 0x19942fa82c10f5e 0x5c0c380d504da)) (q (w 0x140432e866b04f2 0x121427b80850c9a 0x184412582b50c1e 0x44c44287730076) (w 0x1bfa095c2ad0d42 0xab4000863d08e2 0x28209bc12b0226 0x2643298225012a)))) (q (q (q (w 0x184409b87730a76 0x34c03b82f9064a 0xad430a82c1125e 0x43c08980850c9a) (w 0x14a42d040858256 0x5e4079840b081e 0x17a423c863c8133 0xab404284750c1e)) (q (w 0xfa4069861c810b 0x18544a180a18c22 0xd4432340d38c22 0x4ae241860e8227) (w 0x2d405f89270719 0x28600980a0826f 0xfa071c02d01c5 0x37c099403f8832))) (q (q (w 0x4ce27a815481bf 0x95a07ac36901e9 0x42614145875e 0x69601686a482ab) (w 0x8420d4c487041d 0xcfc1e841c1876a 0x72638f82aa838f 0xa2002c005006d)) (q (w 0x11dc0cc40298926 0x4b60d7812c806f 0x7b20ccc2ef065d 0x233a0d7c4e70406) (w 0x25405141dd87b6 0x14742668049032a 0x18541b582ff01a6 0x7f616c862483f3))))) (q (q (q (q (w 0x196c40686670b56 0x14ec276847d09f6 0x183c016864d01a6 0x19340c086528407) (w 0x61c0c9818f002e 0xf64098418181a6 0xe3c29d835b02f6 0x34c27080d50c9a)) (q (w 0xc241584131810a 0x5144478243007e 0xfe30a861d0756 0xfb41fd80890d25) (w 0xc1c0d38131076e 0x7f413c863d002e 0x16ac0e8880d071e 0x199c32e865b016a))) (q (q (w 0x193429d85810bb6 0x21406986e5007e 0x60430e83ab0c4a 0x189201fc4890c1e) (w 0x1814280866701da 0x183c01f848909da 0x34c04284e1002e 0x12f4227403f8406)) (q (w 0x32415782b30c2a 0xfe016803f0c7a 0xfe01f88850ee5 0x18940e1828d0209) (w 0x18f405a860f0362 0x191c04280010d7e 0x1043d240ed807e 0x19b40d485150266)))) (q (q (q (w 0x183c020c06f0362 0xa8c18988550172 0x18ac2af85ab0c0a 0x1634171865d0f9e) (w 0x14ec24485030cce 0x191c076877301a6 0x44415f4105807e 0x2a431a41118bb6)) (q (w 0x1bc054c1d903aa 0x157c31587cf0266 0x140c333865d0b56 0x14ec30284890362) (w 0x60c076877301a6 0x183c01f8647020a 0x4161bd866281db 0xfc076864d074e))) (q (q (w 0xc7c0bb86e481db 0xec43b9860f0906 0x194c05a819100d6 0xa641c787390d02) (w 0x191c04283f3031a 0x185406984f5007e 0x3cc0b9834480d7 0x100c076861d0dca)) (q (w 0x9e401f8647017e 0x11c4312413181a6 0xfc32380010c7a 0x1ac09880168303) (w 0x8a423e869e80d7 0x1dcc2f5863d0c4a 0x4640c080bf04f2 0x1ac16e80e5002e)))))) (q (q (q (q (q (w 0x191c042861501a6 0x1ae076861d007e 0x12bc072c12b0c31 0x3b430e86e501e6) (w 0x191c03583b30ee6 0xd5c2d0412b807e 0xe5c04184db058a 0x134329818b0806)) (q (w 0x181415180f3081e 0x191c06984f50c2a 0x120c076861d007e 0x5c060860f0dca) (w 0xfc323812b017e 0x196c3e4865d0c56 0x1ac1d9877301ca 0x16342df86e48107))) (q (q (w 0xfcc00b80e50cce 0x1ac1d987730106 0x3b430e803f0c8e 0x14ec2f186e480d7) (w 0xfc32386650c46 0x3b430e80d301ae 0x2ba041c06b0c9a 0x163429d809902f2)) (q (w 0x188c32d87c90cce 0xf7c37280d70cca 0x191c30282a30106 0x3b430e80d3007e) (w 0x1b82041c06b0c9a 0x18f404cc75f08e2 0x191c04187730002 0x1934076861d007e)))) (q (q (q (w 0x6043b9406b80d6 0x19341d681048107 0x187401f864706a2 0x20e03587730106) (w 0x191c0b780f10dc9 0x35e0e180c1807e 0x12f423980c9055d 0xacc30a80d70c7a)) (q (w 0x189406081bb0106 0xfc03786468183 0x5cc37240c18182 0x191c060815d002e) (w 0x44a00bc06b007e 0x5c3268391007e 0x1224041401780d6 0xdcc02186508183))) (q (q (w 0xb1c4068319006e 0x20a01bc7c90df2 0x12426440438192 0x1dc24780a5097a) (w 0xdac27c803f0a3a 0x14ec32681950c2a 0x19340fc808301a6 0x10c30a813f0a76)) (q (w 0x1b92021c08301a6 0x16340218653026a 0x13b406085010cce 0x5c30e862501f2) (w 0x20c069803f0c8e 0x12607c88948087 0xf641f987190cbd 0x22f408c87ef0776))))) (q (q (q (q (w 0x21430a80d30bd6 0x187407c808309f2 0x2d401f8647002e 0x1d0c157891a810b) (w 0xaec042840305a6 0x18f425e806f0e0e 0x174c15986150092 0x30428086670b1a)) (q (w 0x3e404180d309da 0xfc32380170c3a 0x5e30786250086 0x140c28081d70ec9) (w 0x444286b08087 0x4400580828093 0x144c4478143002a 0x28a042c3ad09f2))) (q (q (w 0x1d2a023c0a5008e 0x1da060c7450b32 0xb435a402b8056 0x2e4116823e8193) (w 0x1ba4078823081a7 0x396033879081af 0x6aa046c08d076d 0x1f2c19a40ed8002)) (q (w 0x15dc2cb41058386 0x25243a3411386f6 0x1e2402580010f16 0x1604380048097) (w 0x9601380250fd9 0x1fdc46b82710259 0x2004333855f0ba6 0x1d1c16c8788804f)))) (q (q (q (w 0x196c40686670b56 0x3943c5802d0c72 0xe4417e879509da 0x126a025c04b0f26) (w 0x6ec1054087867a 0xd8c1a583a481cb 0xc3c3f34087810e 0x164433411984ca)) (q (w 0x2ec19c882903aa 0x4bc13a826f024a 0x16ac2d981b11216 0x166114855f1276) (w 0xb2c17e81190f21 0x39c3cc41198e1a 0x4ae07886e8824b 0x19c3c581c50c31))) (q (q (w 0x199c2e98258825b 0x1ab409581c30a02 0x1e2c276812d005a 0x4ae3ca874700ce) (w 0x4663c884890232 0x286004800f0141 0x69a096c3eb1249 0x14d419481b9018a)) (q (w 0x28416584ad0402 0x7b41f582868263 0x99400b8131002a 0x104400541318142) (w 0x4c40508265025a 0x46429d80450296 0x9940d08924825b 0x284022814b025a)))))))) (q (q (q (q (q (q (w 0x151a096c1190a76 0x4c63d0801d0816 0xd440bc80f10665 0x1443aa83ab0d72) (w 0xdec1c887a10376 0x3c41d586b880a3 0xc7418d83c9070e 0x174c31584c90a1e)) (q (w 0x23bc333865d0962 0x1d540f7841f0336 0x138c22581a70bd6 0xb441c5805108e6) (w 0x12f43da813106f6 0x1d943d080a1027e 0x14ec37b40518dee 0x38c44b87548263))) (q (q (w 0x1d7c163840b08fe 0x71431c415d803a 0x5be27780e30eaa 0x154c04986451241) (w 0x157c18a82e301a6 0x199c182858d0b56 0x5e430b86390362 0x1dd41c8816f06a2)) (q (w 0x57401cc4ef0072 0x1443d581310f42 0x24e08c812d0a76 0x72069c2c706e9) (w 0x46429d812d0a9a 0x44c2e981248263 0x22841d586670eaa 0x4963d580e30d72)))) (q (q (q (w 0x199c2c680750ded 0x1d9431c4075824a 0x1d63aa87ab00ea 0x122403781790439) (w 0x1b6402c87a0824b 0xdc4333888b01be 0x38c35c86190756 0x1ed43ba80e7024a)) (q (w 0x37e37b848906f6 0x1b6413680b50345 0x1e8402c85b31216 0x199c3f0855f0a92) (w 0x1ae430c82290756 0xdec3da877501c6 0x496078812482bb 0x1d5437b80df02ba))) (q (q (w 0x122403a84bd0716 0x4b429d813100eb 0x132a049c0930232 0x57a06fc4bf0682) (w 0xc8c05840338066 0x145c13487010fbe 0xeac38b86b48163 0x89c058893f00c6)) (q (w 0xdec379851709d6 0x18e3a8879d09de 0x18a096c43f05ad 0x75c453812d078e) (w 0x14ec05080930eda 0x70c23240638232 0x196c40686670ba6 0x131421582a68127))))) (q (q (q (q (w 0x18c022814b093e 0x1064253882a808b 0xb9413980368143 0x1bc2fa8357092a) (w 0x199431587c9101a 0x11f4163865d0cb6 0xe9c1834037889a 0x8ac0a283be8233)) (q (w 0x57602287ba8263 0x7241b7800503d9 0x3ec1d781fb028a 0x4c2002c4190e3e) (w 0x6bc29c413181f6 0x284253834704fe 0x10641bd83a7027a 0x1ad40b882ec828b))) (q (q (w 0x4f409880e70f7e 0x17fc20c83a711d2 0x226c1ba413180c6 0x4c445087a70ea2) (w 0x1efa098c5ff09e2 0xe9c09e8145052e 0x4c438f80630832 0x1eac238875482bf)) (q (w 0x606238875082df 0x1ad40af814b0f4e 0x1a7a098c131005a 0x8a413c80bf114e) (w 0xb740ae87510daa 0x1435a8419074e 0x186a002c0630262 0xed447384031152)))) (q (q (q (w 0x18c1f7875109e2 0x1d4448c86b482bf 0xefc07281c68307 0x12d4473844707ce) (w 0x60c1da819302be 0x228433385d30ea2 0x18c09880050296 0x21241eb40058912)) (q (w 0x464253827f0712 0x10641bd83a7027a 0x219c08640e58e3e 0x8bc11181bd026a) (w 0x95412c81ef0de6 0x16342d58707034e 0x140407c86670ba6 0x57427687ad0ea2))) (q (q (w 0xb435a80e50296 0x18c0278489000a 0x4403540058262 0xfda035c00b002a) (w 0x123c26540e5831a 0x512098c35f097e 0xa5c0f480070592 0xb743df81a701f6)) (q (w 0xe9c474813d0142 0x3ee031841906f6 0x116420182dd0d85 0x198437080c100aa) (w 0x174c3e489071232 0x18c28086670cb6 0x15627880fb0296 0x1ac437681350d21)))))) (q (q (q (q (q (w 0x1ce40b4806a8183 0x4c40a2c3b50326 0x13e40d380550442 0x156244800500c6) (w 0x198409a840f003d 0x2f418682730dc2 0x1f2440685f50826 0x196c33280370b1a)) (q (w 0x13b431c82c70cce 0x1d343aa86a50e96 0x18c02780450846 0x52c02a802d0912) (w 0x34c38e401f81f6 0x111201bc4890d62 0x15e2069c3e7082a 0x34c20186cf01ca))) (q (q (w 0x6541b5861b09be 0x1bb406084ed00de 0xd3c10a84710f56 0x884098801f006e) (w 0x122402a802d034e 0x18c27c80fb0296 0x5a00fc005008a 0x2e00a80110016)) (q (w 0x12c4264401186be 0xed42fd401586ca 0x241c33082ba806f 0x5c40ca85d30cde) (w 0x97402182a10cce 0x52c23a83c5006e 0x106c08c84290992 0x11bc022806b06be)))) (q (q (q (w 0x7c0d38221097a 0x13c400284f900c6 0x111c1c281ac808b 0x139c123824d052e) (w 0x96c26485eb040e 0x2c022835f0836 0x12f40d38221002a 0x14031801f08de)) (q (w 0x5639c800a800b 0x110c1af83e70015 0xed40c980370e72 0x223c1218014803f) (w 0x11643614015874e 0x1de201bc6a50dc2 0x5e435c40458096 0xd9400540558dee))) (q (q (w 0x1ae0c2840080c7 0xc606e80310499 0x2a03bc077013d 0x27e272851b0fb2) (w 0x103202dc0b700b5 0xb435740b78452 0x376138890c81a7 0x215405785b90699)) (q (w 0x5e40ee86670b1a 0x245c057c6650c46 0x3960bc866700de 0x99449283eb0015) (w 0x3c00b40fb8822 0x4b4004c0130012 0xe9407387da801f 0x2aa009c37b059e))))) (q (q (q (q (w 0xb2200bc00504f2 0x1f6c3a840ab800e 0x199c2e9839f01ce 0xdec1d5848909fa) (w 0x41208cc00509e2 0x1d443d38799039e 0x199c2e9865b06f6 0x14278848909fa)) (q (w 0x199c2e987da820b 0x3c3dd412d89fa 0x2bc3794105820a 0x1d4411486b505ee) (w 0x140c333855f0f5a 0x122402784f1000a 0x2be3c881050232 0xdec1d5805300e9))) (q (q (w 0x41600480af01f6 0x41435c81250ded 0x2405780fb0eaa 0xb5424780de820b) (w 0x222c1c5827a81bf 0x7b411080df097a 0x14c083803f01b2 0x13e41d58763073e)) (q (w 0xfe00480af06f6 0x2d41fd831b0159 0x12c42ed869b0992 0x144400586af002e) (w 0x12f42f580130716 0x7b40e282210d62 0x199c2e9803f0d4a 0x41405780050c7e)))) (q (q (w 0x19402040138012 0x8a43ed88df0222 0x13c07286e10dd6 0x157c2d585d30912) (w 0x19743e7862b0cce 0x1c5a00bc0050c7e 0x5c3a686ef0452 0x41400984f10912)) (w 0x27 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,12684861492),(2,1056889),(3,10201784453),(4,163),(5,14631420108),(6,702645114753835061),(7,139104328933591),(8,1085491219885859020),(9,8265141262344776327221),(10,132506252402848),(12,8117297063543304192052),(13,16711622708),(14,1753174),(15,132506252460185),(16,72846562254850724789067924),(17,1365185175439756402694),(18,11363739322896838205445),(19,21270183533372639676526916514726707218),(20,32946918338680239438708780),(21,83572884054150),(22,1253428),(23,131951059804241),(24,66497856856305024539598900),(25,621517536693527769701386715269),(26,120960776290437),(27,47153715320161680872620085),(28,5111699575142935409869115102076959),(29,16979533911),(30,136905305628891),(32,2329659641079797846196001212103751784354341495347005767684),(33,206722548310120),(34,123159664861280),(35,7674638256168252833927),(36,16710942744),(37,123155570753623),(38,36574286156359038505500689),(39,67),(40,76171219006770905290317921),(42,1134990677303369761),(44,8782582971911051953050540050915357),(45,983009019209995686307134906389),(46,1603345245796982789),(47,9335178533160036794578),(49,1085491219885859022),(51,132506655129696),(53,66498484090637877402304657),(56,108207347060400290575867932),(57,3726512548007251181576),(58,76171218934712761496576097),(59,515045321926071078214939230340),(63,2535449769885858562826891715330068),(64,114852675792881974801506333),(65,80273342496888),(66,9187564039927511048352),(67,596758433491956377050806403217),(70,6383294111765480226949),(71,63143218449824545772970867996780036188),(72,35062649253004379685158920),(73,1697917539638370359),(76,56631359103001),(78,7637744766371566289032),(79,9261305980225672896716),(80,8486515702584238031054),(83,52291945363584463420923956),(84,4237626198995346115251963221441817182721933320),(85,7969939281536382853173),(86,120960709066900),(87,8855446083757335846965),(88,1139542662288474322),(89,139102583201846),(91,1387177408398270509),(94,1477247203600285721),(96,10331212592764192342038),(98,8892393596405767504012),(99,990910128676118580),(100,16106553368),(101,732949363142068962167430905862),(103,309517050082244038691221921817),(104,103365100068916),(105,6711312408),(107,67703646382614760565153817),(109,10268876852),(110,114852675792886372512522293),(112,1139543211975827509),(113,8321925144),(114,7646785371009579816764727340818457),(116,14647012049144898576388),(117,37780887443024900887068680),(118,16712073432),(122,1085480220675416200),(123,66498963579883003948662917),(125,139104395911330),(127,1134992872098414645),(129,1540282755446136839),(132,9150553418602596302968),(133,16980385847),(134,1333122667527708677),(137,1035946675980648582),(138,126035239624311244400599060),(144,4464566982732228780063),(145,1860034479557894166),(147,107598678076774687773048885),(149,9298244503813233639520),(150,38690090862208706373132310),(151,238047958810671),(153,1387177408666705956),(155,76472306650985532246663189),(158,123709958054086),(159,16174686370),(160,31433842359558615108583432),(161,136904298946775),(162,1085491219080093749),(163,933516806593691155129820471349),(168,1783483730447704081),(170,1126036812148228302),(172,76171476761270781768802333),(173,8117513229725864738840),(178,1085491219751624864),(179,14361501719),(181,10537312308),(182,72845455256526777952116878),(183,1135033558256771097),(190,1261023840260243473),(192,131948308258841),(203,136904097587350),(204,1032507279481195831444978311221),(206,136903627759766),(207,139104932864053),(210,3624304664),(217,93091900341310668878880788),(218,3726481021159518445588),(219,11544076420),(220,11074043957),(223,262474420603564631530274086916),(224,9335133488917089820806),(229,38690090862208708050976776),(230,576527277455081497),(232,126038486264794412548063285),(233,170431214968885),(237,7564011834922329342097),(239,118761349873796),(240,14499438108649850052614),(241,621515421257923492424391000279),(242,11878711312),(243,4612231007314922668064),(245,479138842808177588275104622598658365685792),(246,1409186),(248,309521583664748079433361129501),(250,11437229051169768464409),(251,14496718900),(255,170427993726983),(261,544992733207896102),(265,1607802660835196936),(267,8523368657784918974599),(268,136903626629141),(269,126458535805143),(281,31435797993673398440861716),(283,138546787024920),(284,11363757328497979400217),(289,123709756727456),(290,12684902557),(294,846774597487591476),(301,12684992564),(302,136351858229301),(304,139104865755256),(305,8117513251718782230580),(306,139104395911375),(307,8191327264458147037330),(317,981903480117117076),(319,896305396288897076),(320,5756068781163868618805),(326,3726490030008443346969),(340,1117016417478754424),(349,36574286156359588261314568),(350,16712073240),(352,13691822212),(358,463918594066366486),(365,106390194929471082685792265),(366,123709958062237),(369,1261037034869563397),(371,136903963369668),(373,14647106643980540108804),(376,136903963369620),(377,1085498367180677229),(393,576527274904592404),(405,126038634235052224560988213),(406,1013428677844263057),(412,262463237744594294381683556356),(413,12987084341975309352989),(416,118761685917903),(420,13355835526),(423,83568722632727),(424,53332085735449),(442,1697914241036107831),(444,1085470876638617745),(449,16712007905),(453,15973703895),(460,31133566534276586880155679),(475,6383294111765480226956),(480,117658012811350),(481,2535556246633138567323417024053256),(483,1884387),(485,126035128804232467466305562),(496,16978788380),(511,139104395829405),(514,1697913690206429209),(520,16980517069),(533,15906414724),(552,114857250567402254978785372),(554,1013430876934693072),(561,569517707998579912017085382804),(563,1540282755446136851),(567,132506655138011),(568,56630687752217),(588,38690238458679296669671484),(595,1013428677844287623),(596,1639370194458083372),(597,37783396443450693290024989),(615,14020102025498287898684),(620,1013411083040604317),(623,10330568511489306730504),(642,16711876660),(652,8892344072202156744849),(673,3481897),(680,3514653),(681,1842008532686258180),(682,3514711),(684,1035881246448074777),(686,14352044320389790793794),(687,3547445),(691,12987084341976450146321),(695,3481873),(696,1033125766064871882756),(709,3514649),(710,3547417),(718,2072733),(725,3547433),(728,1783483730447679532),(729,1387164214594297909),(736,1391668916484759605),(743,1400676115739500597),(745,3547447),(750,1697904891965906975),(757,137455128600798),(758,1603338098971279413),(762,3514697),(777,1873567821851426920),(779,544992186539212853),(785,3514721),(788,18135842811238431282331656),(789,3416421),(790,139103322169492),(791,139104060407965),(795,16980590749),(799,25233981561),(805,38690090808161665037238304),(811,1409078),(812,67402079078056151419904022),(822,1333121018595950617),(824,131956228079773),(826,1117012568181407864),(836,12987084341976450195473),(851,1396163716932059143),(857,9150598490336890331256),(873,1117016417612955768),(899,1261055728110739476),(903,8117540273316546453652),(918,1067474072463057044),(924,1085491219751608480),(935,828759099332337817),(946,16912425077),(948,8892344075504718643407),(949,1085491220020134095),(983,1477237858892283921),(994,12618009843414641926169),(996,3383639),(997,3383607),(998,154485075099670),(999,3416445),(1004,8523409190731657134287),(1005,170427993726998),(1013,85771571437601),(1017,106390195055573523063087129),(1023,3416373),(1028,74957828426530855745658911),(1030,3383655),(1033,703187724824897537175839735820),(1034,1139547059999326328),(1046,16712007895),(1059,76472675112910429073121300),(1060,118761350340756),(1061,136347495342117),(1064,1396146124611698710),(1066,153933775577110),(1068,1333121018595950600),(1073,1612345298226176055),(1075,3910970979345934680080),(1076,118761685811348),(1081,16711950520),(1084,136904298913976),(1087,66497856833787026402869393),(1090,2039961),(1091,1265563178176536601),(1093,1040450275608510671),(1096,1071983720074371111),(1112,11363878952077338279956),(1126,119305065381912),(1129,136903760986136),(1140,15101255830),(1145,170976205807638),(1154,206716776980601),(1155,1396199453207470104),(1157,1387164214124494868),(1160,119687567288493311217205314),(1170,16980344994),(1178,1860034478551244825),(1180,15385471823781741166645),(1185,16980517026),(1193,4464566981082961338390),(1194,10330613578273650843665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3ec00984890255 0x38a009c009015e 0x5e009839106a2 0xe441a880130191) (w 0x29c1d2403f8026 0xb7c33d82c30312 0xf6406382b50f5e 0x12241bd80050c96)) (q (w 0xd22029c16b005a 0x2240b683a5008e 0xd6c33d8189014e 0xdec0b5805306a6) (w 0x240f68221005a 0x12f404986b080a7 0x192c1a9808f0972 0x13b4029869b07c6))) (q (q (w 0x7b4110802d0912 0x19942fa865d0f9e 0x2400281a5120a 0x2c103808680a7) (w 0x29c0ed83ed01a2 0x2240b58019076e 0x5ec0ba867b0d36 0xb41bd805302e2)) (q (w 0x240f6825b0442 0x5c009802d0d3a 0x4c1c88351007e 0x4c07d87908027) (w 0x4ac3c840178012 0x4c00b84890033 0x1a9407d81c08027 0xe9c1bd84a70eaa)))) (q (q (q (w 0x23a407387db0012 0x5e33385d30026 0x1d240e882dd01fd 0x13f201fc51d074e) (w 0x5e2788005002e 0x4c002803f0c25 0x4b4244801709e2 0x4c47480e7000a)) (q (w 0x111a00bc4f10912 0x47405e817106a6 0x199c332858d0bea 0x1400b806f0c7e) (w 0xb0c47480e7074e 0x1ac200bc013027a 0x13f40d2802d06ea 0x1f640e6823709da))) (q (q (w 0x21a41f3800b056a 0x9fc1c488490c5a 0x129c0028489002e 0x4f416183a706f6) (w 0x1aa009c0090026 0xfe402f401781aa 0xfe1bd85170822 0xfe400783c70161)) (q (w 0x2122007c37b0822 0x14e1bd83ab01b6 0x1074005800f0f75 0x1e72007c013083e) (w 0x5c1c7826d1272 0xf6436a83ab01aa 0x10cc0f886b5005e 0x10740058403086a))))) (q (q (q (q (w 0x188c32e8013083e 0x1424485030cca 0xcac3ce400f801e 0x19c406a870f04da) (w 0x140c32e8013083e 0x3c0b880050912 0x5d437940178756 0xbc00b86d4805f)) (q (w 0x1b52007c6b5001e 0xc4c05f87bb0b3a 0xf8402a4017800a 0x43c00b817f02f2) (w 0x5c07286f2802f 0x140c02787ad001e 0x76a007c489000a 0x1a6c00bc16b0006))) (q (q (w 0x14c35a402f8cf6 0x107c20e800b001e 0xe4400783510026 0x1e8401c87aa801f) (w 0x104437b807500a2 0x4c20f841d0016 0x1c3a028c00f0073 0x2406a8187048a)) (q (w 0x7ac0de820a80ab 0x18ec0a386c3016e 0xeac02a86d10aba 0x107c20e800b0616) (w 0x7c4333855f09e2 0xf6c1ec843506aa 0x140c33286230866 0x4c20180050912)))) (q (q (q (w 0x28c023809480bf 0x8940c480658116 0xd6c02f869b0cf6 0x100c21a81f106a6) (w 0x4c20f841d0016 0x1994311804f001e 0x14400284890a06 0x1561fd805480bf)) (q (w 0x132436684a30331 0x1b0c0e986cf097a 0x199c2e9865d02ea 0x1ae00284890a06) (w 0x12641e583550051 0x52405b8059085e 0x9e41f181150102 0x1ac35d86e10dde))) (q (q (w 0x1543f58369044a 0x2c18584030756 0x157c009841f083a 0x188c32e87cf0cce) (w 0x1424485030cca 0x8940324029801e 0x5d433d869b06d2 0x5c4014869d0d12)) (q (w 0x1994311805100be 0x122420180050a06 0x107c20e800b001e 0x98a014c04f0026) (w 0xc344867b0312 0xf8c332869b0c46 0x140f384fb07b2 0x1a74244840306f6)))))) (q (q (q (q (q (w 0xa411b84ed00a6 0x1074005800f0822 0xba028c013083e 0x1440b8817b02ea) (w 0x2c01480530d3a 0xa6009841f083a 0x1d32017c0410dd5 0xba028c0e501e2)) (q (w 0x2e401c80510dde 0x3c189885505c6 0x157c2d5858d009e 0x19743e7862b0cce) (w 0x1424480290a06 0x1dc01580f6805f 0x3d404583fb008e 0x19fc35d8369044a))) (q (q (w 0x2c0b8817f02f2 0xbc1a8402b821e 0x199431185670056 0x1400780290a06) (w 0x107420f84030722 0x62007c4890026 0x107400583ab007e 0x10640078489083e)) (q (w 0x106400786ad0026 0xad409b40298026 0x10406587950c2e 0x7842cf87890362) (w 0xb8c05c80f101de 0x107c1bd8313023a 0x1bc374875b0f1a 0x199c2af85ab0b1a)))) (q (q (q (w 0x140c32e87cf0c56 0x3c00284890052 0x62015c0130832 0xac0b986cb0b3a) (w 0x3c24480290dd2 0x1d1a00cc0130832 0x1bc374811d01e2 0xa428186670b1a)) (q (w 0x106400780050912 0x5c347402b8026 0x5c40b981770d96 0x1ba401480190056) (w 0x10740058419001e 0x2492007c013083e 0x85c04140138012 0x44a00bc37b019a))) (q (q (w 0xbc401a8281001a 0x36000837b0752 0x18a00cc48d1059 0x78c0aa40298286) (w 0xf420c84410682 0xd841b3800a8057 0xeb4000802a805f 0x11043b480288057)) (q (w 0xa61d684190056 0x2841b2809f0bd5 0x10643dc876b08aa 0xae1d3837b07b2) (w 0xe62f6806f0425 0xc9412280c503d9 0xb9c0dc842b0582 0xea41ec800d006a))))) (q (q (q (q (w 0x400c800906f6 0x241ec89248033 0x1e7c0678752807b 0x1bd435b87b1007f) (w 0x643c9803d0f7a 0x64014802b0033 0x8cc3a9401987b2 0xad43d4844d08f6)) (q (w 0xd41c380b5002e 0xe441bd88cd02b6 0x1e7c00c810f07b2 0x2a00bc019110a) (w 0x16c200cc3fb07da 0x4a014c27104ee 0xb02009c265102a 0x18bc05686370066))) (q (q (w 0xae1ff83fd0512 0x4c3de884b0471 0x1bc08f85850ffe 0x1e4c3dc80bf02fe) (w 0x26a019c6b70dae 0x45c074816302a2 0xd609d806900f6 0x2d43cf8179108d)) (q (w 0x1adc01583fd0dea 0xae01987b90f26 0xac3de803f0de9 0xae35b87930f62) (w 0x90c15486b30891 0xce0ca83a7065a 0x4fa01ec00903d9 0x2426c403f8012)))) (q (q (q (w 0x11e00489428083 0xd2004c0090e9d 0x15440a98157012e 0x17142e3856f0b16) (w 0x1bc0d880730472 0x1b5c3cf8279017e 0x1bd40b8818d0d2e 0x1ec400b80150066)) (q (w 0x9843de86b70ee2 0x242a015c02b0f72 0x4c0ac40338452 0x1d4c3d487b90dae) (w 0x4e00987b8806b 0x14603e807b0671 0x132409483270e59 0x14e0c78369014a))) (q (q (w 0x146036805110b1 0xa8426482090079 0x1a5c0c7836900a6 0x1e409c813b00a2) (w 0x1dc43d8881302a6 0x171c2a885c50a86 0x1460ba82790b66 0x14405a80210079)) (q (w 0x222c1c586f50016 0x23343cf84bd007e 0x43c00b839106f6 0x1e4c3dc86d70056) (w 0x1d4c01a80130f7a 0x4c0c980148027 0xaa009c7b90056 0x23401e40178756))))))) (q (q (q (q (q (q (w 0xdec23181070212 0xac00b818701aa 0xe2c33a40178026 0xeac25e888b00aa) (w 0xac009801706f6 0x23cc0fa40138f72 0xea4009401781e2 0x8407680128043)) (q (w 0x173c0fa86f68043 0x1eac3d082290386 0x6d2015c0010eaa 0x1bc14680910432) (w 0xd60d881c30452 0x16240df85430cd9 0x47c0da82b903e6 0x6c401c86290282))) (q (q (w 0x2ac0cb403980de 0x540c6800d0872 0x2a006c3a906f6 0x1bb2005c2650822) (w 0x1e8c3cb874b019e 0x1bac0bc8016802b 0x5e11481c3006a 0x77c13d80070339)) (q (w 0x41d4821b06f6 0x1b840bc8038800f 0x5400b874d0e92 0x13c000802b09ea) (w 0x1a942e088b0802b 0x2d400a86b10d5e 0x86c23a800b000e 0x8400083a9105a)))) (q (q (q (w 0x35c3c440078026 0x400687470f16 0x21414b88788017 0x2c356400d8832) (w 0x840098007001a 0x1fa003c013110a 0x24d43a9400b817e 0x5e407988550b06)) (q (w 0x1c3c286f50d6e 0x2e13c800a8027 0x2c36b803f0081 0x1bd4079875304ba) (w 0x1ee435b80070f0a 0x4c3c982610f7a 0x1ef402387b88017 0xf4147887e8027))) (q (q (w 0x1c4048784802b 0x1bd200bc6f50ea6 0x1742b840218816 0xcc2338103072e) (w 0x17443ff862b0aaa 0x4043cf82550b9a 0x1d4c11480210dea 0x1e1400984f504f2)) (q (w 0x5c005810f000e 0x1ce4369801e8027 0x4c3c983b50326 0xba005c7b90016) (w 0x4e2218449082a 0x402480f90e95 0x7e238878a802f 0xe0a010c3c10d55))))) (q (q (q (q (w 0xd3a015c001091a 0xbe11482cd110a 0x43d381810579 0xce00387830016) (w 0x1d2a01ac0070039 0x2c000878b01c2 0x67c3a340398066 0xd4005803908e2)) (q (w 0x1b0c28c86868073 0xecc370817302ee 0x5c3e6404182e2 0x43a58229006a) (w 0x5e437640478016 0x400b804710aa 0xd404c80350016 0x63400980c080a3))) (q (q (w 0x1b3c02383b307e6 0x5c3c5822901d6 0x5bc037810f0e96 0x401a80510072) (w 0x59c1e140138016 0x1d1c02780410e92 0xe40b7801308e2 0x2c000800700a2)) (q (w 0x4e03780350066 0x84005802f0091 0x4c3528013000e 0x196a003c00b110a) (w 0x1c002863f126a 0x4e00787828017 0x1d4200bc00f000d 0x1ad400b87830016)))) (q (q (q (w 0x124c24b81268043 0x72017c00709e2 0x3c3bc4033802e 0x5e416d811c806b) (w 0xe607987c50816 0x1c00281b10151 0xcc00586e08083 0xde41428656808f)) (q (w 0x13e412e80370d0e 0x3cc026800b000e 0x122401084f1008e 0x42005c033000e) (w 0x2cc3aa401186ca 0xb7c18a84ce8043 0x1aaa01bc35907be 0x1c0058047801e))) (q (q (w 0x174c0058906809b 0x13c402684fb0cce 0x2e00380050912 0x13c411d80230479) (w 0x8e005810f000e 0x141ad80610395 0x12aa026c00709e2 0x2c00380450816)) (q (w 0x1b9c01d86f680a3 0x72029c017000e 0x13c427e80170bba 0x14c02ac007000a) (w 0x8600b80070042 0x174c3ed81ff0045 0x219a011c2290abe 0x9c012810d009a)))))) (q (q (q (q (q (w 0xa412a80fd05d6 0x16ac2e9804f04e2 0x199c2af80b70452 0x1c00284f109fa) (w 0x13f43338023004b 0x4bc003800509e2 0x13c427e86670452 0x92011c007000a)) (q (w 0x199c2af85b3025e 0x1c00284f109fa 0xe4c21740258452 0x21442548311006e) (w 0x3742a983390c8a 0x9e404080bb0186 0x9401181b307c6 0x17d432e87cf009e))) (q (q (w 0x157c05b86650c46 0x199c2e982290d4e 0x1c00284f109fa 0x1974315802f0066) (w 0x1c00284f109fa 0x64c0b281448047 0x1bcc0058025876a 0x2c011804500aa)) (q (w 0x1d24011c0170042 0x22404e8018804f 0x354004803d002a 0x1a1c0c781e50d86) (w 0x1d3402080570016 0x157c0d881330046 0x199c2d5862b004e 0x13c427e865d0f9e)))) (q (q (q (w 0x1440108007000a 0x1994311840b0d12 0x8400284f109fa 0x1c00580450e8a) (w 0x8c37080170046 0x8c0058751004a 0x962003c0070912 0xc4a004c1231122)) (q (w 0x2442005c00500b6 0x5fc005833b08a2 0x13b428e83e30fe6 0x1412005c005009e) (w 0x1c00d4015800e 0x66003824c802f 0x98a00dc00702d5 0x1c0fb4021800e))) (q (q (w 0x9600383508047 0xb2001c0070005 0x1c0694027800e 0xb600381a48053) (w 0x1bda003c0070061 0x11c43c2402f8216 0x12c01a87928063 0x8c13340338d5a)) (q (w 0x9c35b403586f6 0x106013869c806f 0x1c00c8205036d 0x84274801b02c2) (w 0xe00183f3031a 0x1e3a484050f2d 0xcc00e81210081 0xa401684f9001e))))) (q (q (q (q (w 0x234c1cc80408033 0x12435681c3002a 0xa400c8037110a 0x2241db4019805a) (w 0x19fc0b886bb007a 0x255442a800b016a 0x1b840b386f70e0e 0xeec0118039001e)) (q (w 0xec087800f09f2 0x19743e786670b1a 0x1994311865b0f92 0x2e24480050a06) (w 0x2c3a38067003d 0x472005c00f003a 0x3e0bc840b110e 0xe440b387530dea))) (q (q (w 0x11c400786ec8037 0x59c2ac800100de 0x1bc00d80010722 0x72007c00b004a) (w 0x543c583a908e2 0x3c3a3879300ce 0x92005c0190016 0x484379400f88e2)) (q (w 0x3c3d380010f72 0x1e4401386b5004a 0x2c3a8800b0f3a 0x17ac27180088017) (w 0x3401b4009897a 0x22006c01d008e 0x1ac41a789530806 0x196c2e9880d10c6)))) (q (q (q (w 0xe4424380430cce 0x5600b8872801f 0x9c006800f006e 0x360058029005a) (w 0x3e1d384190069 0x1b0a00bc7cb0011 0x218c376401980e2 0xc00c84df0dc2)) (q (w 0x199c2c6806f000e 0x1431f865b101a 0x2632c8008800f 0x122400480030d85) (w 0x3c0b3803b0eca 0xbcc2674009821e 0x534370802f0cfe 0x2426f817d029e))) (q (q (w 0x1bc0b382bb0236 0x1d94087800f0912 0x16342e9865b0076 0x18fc32e87cf0cce) (w 0x1e00384bd000a 0x543a980310f51 0x1b4c00b85828013 0x1b5c01e84b109be)) (q (w 0x3e400186f50992 0x11bc3a9803f0022 0x1c0048001097a 0x1bc087800f003a) (w 0x1bca000c00d0016 0x1ad436a806f09be 0x199c2c680270006 0x1ee400280130c7e)))))))) (w 0x580010056 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  intro h20 h28 h36 h42 h44 h56 h59 h63 h95 h96 h106 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733713 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),Z2379,Z3670⟩,⟨(R Z270 u5 5),(R u96 Z1538 96),(R u36 (R u20 Z2657 20) 36),Z3898⟩,⟨Z531,(R u101 Z1895 101),(R (R (R Z3076 u28 28) u44 44) u59 59),Z3990⟩,⟨Z792,(R u121 Z2102 121),Z3428,Z4128⟩⟩,⟨⟨(R u1 Z40 1),(R u96 Z1223 96),(R Z2430 u79 79),Z3760⟩,⟨Z402,(R (R u96 Z1658 96) u128 128),(R u101 (R u85 Z2746 85) 101),Z3921⟩,⟨Z596,(R u101 Z1936 101),Z3178,Z4011⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2220 u123 123),Z3501,(R Z4146 u114 114)⟩⟩,⟨⟨(R u1 Z102 1),Z1313,(R Z2482 u128 128),Z3814⟩,⟨Z473,(R (R Z1761 u100 100) u114 114),(R u127 Z2849 127),Z3944⟩,⟨(R Z640 u5 5),(R u101 Z1987 101),Z3317,(R Z4051 u91 91)⟩,⟨(R u20 Z944 20),(R u37 Z2285 37),Z3563,(R u20 Z944 20)⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1439 96),Z2594,Z3861⟩,⟨(R u106 Z504 106),(R u36 Z1841 36),(R (R u57 Z2929 57) u59 59),(R (R Z3965 u79 79) u91 91)⟩,⟨Z723,Z2046,Z3341,(R Z4088 u114 114)⟩,⟨(R u21 Z1050 21),Z2344,Z3613,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),Z2387,Z3721⟩,⟨Z287,(R u96 Z1542 96),(R u36 (R u20 Z2667 20) 36),Z3904⟩,⟨Z547,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3100 u122 122) u123 123) u128 128),Z3998⟩,⟨(R u96 Z817 96),(R (R u106 Z2166 106) u122 122),Z3436,(R Z4133 u114 114)⟩⟩,⟨⟨Z61,(R u57 Z1239 57),Z2445,Z3775⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1677 1) 37),(R Z2776 u56 56),Z3927⟩,⟨Z605,(R u101 Z1940 101),Z3182,(R Z4034 u91 91)⟩,⟨Z883,(R u106 Z2252 106),Z3512,Z4151⟩⟩,⟨⟨(R u65 Z116 65),(R Z1337 u122 122),(R Z2487 u128 128),Z3820⟩,⟨Z486,(R u36 Z1774 36),(R Z2909 u128 128),Z3951⟩,⟨Z672,(R u101 Z1997 101),Z3322,(R (R Z4057 u91 91) u114 114)⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R u37 Z2296 37),Z3570,(R (R (R Z983 u84 84) u87 87) u91 91)⟩⟩,⟨⟨(R u20 Z158 20),(R u21 Z1467 21),(R Z2618 u59 59),Z3866⟩,⟨Z513,(R u37 Z1874 37),(R u121 Z2944 121),(R Z3972 u79 79)⟩,⟨Z746,Z2053,Z3376,Z4093⟩,⟨(R u85 Z1061 85),Z2358,Z3644,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1132 21),(R Z2408 u63 63),Z3735⟩,⟨Z309,(R u96 (R u95 Z1634 95) 96),Z2700,Z3911⟩,⟨Z566,(R u37 Z1908 37),Z3105,(R Z4002 u114 114)⟩,⟨Z821,Z2170,Z3445,(R Z4137 u56 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),(R Z2457 u44 44),Z3783⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1703 65) 101),Z2795,Z3933⟩,⟨Z614,(R u37 Z1961 37),(R (R Z3206 u122 122) u128 128),Z4041⟩,⟨(R u20 Z898 20),Z2259,Z3521,Z4156⟩⟩,⟨⟨(R u65 Z128 65),Z1355,Z2547,Z3825⟩,⟨(R u106 Z495 106),Z1811,(R u57 Z2917 57),Z3955⟩,⟨Z689,Z2009,Z3326,(R (R Z4061 u56 56) u91 91)⟩,⟨(R u20 Z1001 20),(R u101 Z2310 101),Z3578,(R u20 Z1001 20)⟩⟩,⟨⟨Z172,Z1507,(R Z2645 u123 123),Z3876⟩,⟨Z518,(R u37 Z1880 37),(R u57 Z2950 57),(R Z3976 u79 79)⟩,⟨Z777,Z2064,Z3399,Z4097⟩,⟨(R u21 Z1077 21),(R u106 Z2367 106),Z3654,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u20 Z1188 20),(R u127 Z2414 127),Z3753⟩,⟨Z375,(R u96 (R u95 Z1640 95) 96),(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1915 37),(R u121 Z3137 121),Z4007⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2194 u44 44) u59 59),Z3460,(R Z4142 u114 114)⟩⟩,⟨⟨Z88,(R Z1309 u28 28),Z2465,Z3792⟩,⟨Z462,(R u36 Z1728 36),Z2806,Z3938⟩,⟨Z619,(R u37 Z1971 37),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z4045⟩,⟨(R (R Z933 u84 84) u114 114),Z2268,Z3546,(R Z4162 u56 56)⟩⟩,⟨⟨(R u20 Z147 20),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2562,Z3854⟩,⟨(R u106 Z500 106),(R u36 Z1822 36),(R u57 Z2925 57),Z3959⟩,⟨Z718,(R u36 Z2022 36),Z3335,Z4084⟩,⟨(R (R u20 Z1015 20) u28 28),Z2329,Z3599,(R (R u20 Z1015 20) u28 28)⟩⟩,⟨⟨Z247,Z1519,(R u36 Z2650 36),Z3892⟩,⟨Z522,(R u101 Z1889 101),Z3052,Z3983⟩,⟨Z784,(R Z2086 u42 42),Z3422,Z4124⟩,⟨(R u21 Z1085 21),(R u106 Z2372 106),Z3661,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1107 85),Z2382,Z3689⟩,⟨(R Z271 u5 5),(R u96 Z1539 96),(R u36 Z2661 36),Z3899⟩,⟨Z532,(R u101 Z1896 101),(R (R (R Z3077 u28 28) u44 44) u59 59),Z3991⟩,⟨Z795,(R u121 Z2106 121),Z3432,(R Z4129 u56 56)⟩⟩,⟨⟨(R u1 Z43 1),Z1224,Z2435,Z3762⟩,⟨Z403,Z1659,Z2753,Z3923⟩,⟨Z597,(R u101 Z1937 101),Z3179,Z4012⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2221 u123 123),Z3505,Z4148⟩⟩,⟨⟨(R u1 Z103 1),(R Z1314 u28 28),(R Z2484 u128 128),Z3816⟩,⟨Z476,Z1765,(R Z2855 u87 87),(R Z3945 u91 91)⟩,⟨(R Z644 u5 5),(R u101 Z1988 101),Z3318,(R Z4052 u91 91)⟩,⟨(R u20 Z945 20),(R u37 Z2287 37),Z3564,(R u20 Z945 20)⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1444 u84 84) u91 91),(R Z2615 u59 59),Z3862⟩,⟨(R u106 Z505 106),(R (R u36 Z1842 36) u44 44),(R u121 Z2939 121),(R Z3967 u79 79)⟩,⟨Z735,Z2047,Z3372,Z4089⟩,⟨(R u21 Z1052 21),Z2345,Z3620,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1112 85),Z2389,Z3722⟩,⟨Z288,Z1543,Z2678,Z3905⟩,⟨(R (R Z559 u79 79) u91 91),Z1905,(R (R (R Z3101 u122 122) u123 123) u128 128),Z3999⟩,⟨Z818,(R (R u106 Z2167 106) u122 122),Z3437,Z4134⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),Z2450,Z3776⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1678 1) 37),(R Z2777 u56 56),Z3930⟩,⟨Z611,(R u101 Z1941 101),Z3183,Z4036⟩,⟨(R u20 Z894 20),(R u106 Z2253 106),Z3515,Z4152⟩⟩,⟨⟨(R u65 Z117 65),(R Z1338 u122 122),Z2488,Z3821⟩,⟨Z488,Z1785,(R Z2910 u128 128),Z3952⟩,⟨Z677,(R u101 Z1998 101),Z3323,(R Z4058 u91 91)⟩,⟨(R u20 Z990 20),Z2299,Z3572,(R u20 Z990 20)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1470 u31 31),Z2626,Z3868⟩,⟨Z515,(R u37 Z1875 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z3973 u79 79) u114 114)⟩,⟨(R Z747 u31 31),Z2057,Z3386,Z4094⟩,⟨(R u85 Z1064 85),(R u106 Z2361 106),Z3645,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1133 21),Z2409,Z3746⟩,⟨(R Z326 u5 5),(R u96 (R u95 Z1635 95) 96),(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨Z567,(R u37 Z1910 37),(R u57 Z3111 57),Z4003⟩,⟨(R u96 Z822 96),Z2188,Z3446,Z4138⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),(R Z2458 u44 44),Z3784⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1704 65) 101),Z2799,Z3935⟩,⟨Z615,(R u37 Z1962 37),(R (R Z3207 u122 122) u128 128),(R Z4042 u114 114)⟩,⟨(R u20 Z899 20),(R u106 Z2261 106),Z3524,Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2548,Z3830⟩,⟨Z496,(R Z1813 u100 100),(R u57 Z2918 57),Z3956⟩,⟨Z694,Z2011,Z3327,(R Z4062 u91 91)⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z2311 101),Z3579,(R (R u20 Z1011 20) u28 28)⟩⟩,⟨⟨Z178,Z1510,(R Z2646 u123 123),Z3879⟩,⟨Z519,(R u37 Z1882 37),(R u57 Z2951 57),(R (R Z3977 u56 56) u79 79)⟩,⟨Z778,(R u57 Z2076 57),Z3412,Z4098⟩,⟨(R u21 Z1078 21),(R u106 Z2368 106),Z3656,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u20 Z1194 20),(R u127 Z2416 127),Z3754⟩,⟨Z378,(R u96 Z1643 96),(R u101 (R u85 Z2736 85) 101),Z3918⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1932 101),(R u127 (R u121 Z3143 121) 127),Z4008⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2195 u44 44) u59 59),Z3467,(R Z4143 u114 114)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1310 u28 28),Z2466,Z3810⟩,⟨Z465,Z1731,(R (R Z2830 u56 56) u63 63),(R Z3940 u79 79)⟩,⟨Z621,(R u37 Z1972 37),Z3276,(R Z4046 u56 56)⟩,⟨Z936,(R Z2274 u100 100),Z3547,(R Z4163 u56 56)⟩⟩,⟨⟨(R u20 Z149 20),(R u96 Z1432 96),Z2563,Z3858⟩,⟨(R u106 Z501 106),(R u36 Z1825 36),(R u57 Z2926 57),(R Z3961 u79 79)⟩,⟨Z719,(R u36 Z2029 36),Z3337,Z4085⟩,⟨(R u21 Z1046 21),Z2332,Z3601,(R u21 Z1046 21)⟩⟩,⟨⟨Z258,(R Z1521 u32 32),(R u20 Z2651 20),Z3895⟩,⟨Z524,(R u101 Z1891 101),(R (R Z3073 u44 44) u59 59),Z3984⟩,⟨Z786,(R u121 (R u106 Z2093 106) 121),Z3424,(R Z4125 u114 114)⟩,⟨(R u21 Z1086 21),(R u106 Z2373 106),Z3663,(R u21 Z1086 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),Z2383,Z3697⟩,⟨(R Z272 u5 5),(R u96 Z1540 96),(R u20 Z2662 20),Z3901⟩,⟨Z538,(R u101 Z1898 101),Z3098,Z3992⟩,⟨Z814,(R u106 Z2156 106),Z3433,Z4130⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1228 96),Z2437,Z3763⟩,⟨Z405,(R u37 (R u1 Z1666 1) 37),Z2770,(R Z3924 u91 91)⟩,⟨Z598,(R u101 Z1938 101),Z3180,Z4013⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2222 u123 123),Z3508,Z4149⟩⟩,⟨⟨(R u1 Z104 1),Z1322,(R Z2485 u128 128),Z3817⟩,⟨(R Z481 u42 42),(R u36 Z1770 36),(R Z2906 u128 128),Z3947⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),(R u101 Z1995 101),Z3319,(R Z4055 u91 91)⟩,⟨(R u20 Z946 20),(R u37 Z2290 37),Z3568,(R u20 Z946 20)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1452 21),(R Z2616 u59 59),Z3863⟩,⟨Z506,(R (R u36 Z1843 36) u44 44),(R u121 Z2940 121),(R Z3968 u79 79)⟩,⟨Z742,Z2051,Z3373,Z4090⟩,⟨(R u21 Z1057 21),(R Z2354 u42 42),Z3635,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,Z2391,Z3724⟩,⟨Z290,Z1544,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3908⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 Z1906 37),(R (R Z3102 u122 122) u123 123),Z4000⟩,⟨(R u96 Z819 96),(R (R u106 Z2168 106) u122 122),Z3439,Z4135⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2451,Z3780⟩,⟨(R u1 Z415 1),(R u101 (R u65 Z1692 65) 101),Z2793,Z3931⟩,⟨Z612,(R u37 Z1959 37),Z3184,Z4037⟩,⟨(R u20 Z896 20),Z2255,Z3517,(R Z4154 u56 56)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1339 u122 122),(R u57 Z2490 57),Z3822⟩,⟨(R u106 Z489 106),Z1791,(R Z2911 u128 128),(R Z3953 u114 114)⟩,⟨Z683,(R u101 Z1999 101),Z3324,(R Z4059 u91 91)⟩,⟨(R u20 Z992 20),(R u101 Z2304 101),Z3574,(R u20 Z992 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1500,(R Z2641 u123 123),Z3874⟩,⟨Z516,(R u37 Z1878 37),(R u57 Z2947 57),(R Z3974 u79 79)⟩,⟨(R Z748 u31 31),(R Z2059 u100 100),Z3390,(R Z4095 u56 56)⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93),(R u106 Z2362 106),Z3651,(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1142 21),(R u127 Z2411 127),Z3750⟩,⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R u96 (R u95 Z1637 95) 96),(R u37 (R u21 Z2716 21) 37),(R Z3914 u56 56)⟩,⟨Z570,(R u37 Z1911 37),(R u57 Z3112 57),Z4004⟩,⟨(R u96 Z823 96),(R (R Z2191 u44 44) u59 59),Z3456,Z4139⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1282 u91 91) u93 93),(R Z2460 u44 44),Z3786⟩,⟨Z459,Z1712,(R Z2802 u114 114),(R Z3936 u56 56)⟩,⟨Z616,(R u37 Z1969 37),(R (R Z3210 u122 122) u128 128),Z4043⟩,⟨Z903,(R u106 Z2262 106),Z3525,Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2551,Z3833⟩,⟨(R u106 Z498 106),(R Z1814 u100 100),(R u57 Z2923 57),(R Z3957 u56 56)⟩,⟨Z695,(R u36 Z2016 36),Z3328,(R Z4063 u91 91)⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z2317 101),Z3593,(R (R u20 Z1013 20) u28 28)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1517,Z2647,Z3881⟩,⟨Z520,(R u37 Z1885 37),(R u57 Z2953 57),(R Z3978 u79 79)⟩,⟨Z781,(R u57 Z2080 57),Z3413,Z4099⟩,⟨(R u21 Z1079 21),Z2369,Z3658,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1206 u32 32) u56 56),(R u127 Z2420 127),Z3756⟩,⟨Z400,(R u96 Z1644 96),(R u101 (R u85 Z2742 85) 101),(R Z3919 u79 79)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1933 101),Z3158,(R Z4009 u56 56)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2217 u123 123),Z3498,(R (R Z4144 u56 56) u114 114)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1311 u28 28),Z2472,Z3811⟩,⟨Z470,(R Z1737 u42 42),(R u127 Z2837 127),Z3941⟩,⟨Z622,(R u101 Z1985 101),(R (R (R Z3288 u32 32) u56 56) u63 63),Z4047⟩,⟨(R u20 Z941 20),Z2276,Z3548,Z4165⟩⟩,⟨⟨(R u36 Z150 36),(R u96 Z1433 96),Z2565,Z3859⟩,⟨Z502,(R u36 Z1831 36),(R u57 Z2927 57),(R Z3962 u79 79)⟩,⟨Z721,(R Z2035 u56 56),Z3338,Z4086⟩,⟨(R u21 Z1048 21),Z2333,Z3602,(R u21 Z1048 21)⟩⟩,⟨⟨Z261,(R Z1526 u32 32),(R u36 Z2655 36),Z3896⟩,⟨Z528,(R u101 Z1892 101),(R (R Z3074 u28 28) u59 59),(R Z3985 u91 91)⟩,⟨Z788,(R u121 (R u106 Z2096 106) 121),Z3425,Z4126⟩,⟨(R u85 Z1103 85),(R u106 Z2374 106),Z3665,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),Z2386,Z3716⟩,⟨Z285,(R u96 Z1541 96),(R u36 (R u20 Z2663 20) 36),(R Z3902 u91 91)⟩,⟨Z542,(R u101 Z1901 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3997⟩,⟨(R u96 Z815 96),(R (R u106 Z2164 106) u122 122),Z3434,Z4131⟩⟩,⟨⟨(R u1 Z45 1),Z1235,Z2443,Z3764⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1672 1) 37),Z2771,Z3926⟩,⟨Z603,(R u101 Z1939 101),Z3181,Z4014⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z2250 106),Z3509,(R Z4150 u56 56)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1336 u122 122),(R Z2486 u128 128),Z3818⟩,⟨(R Z484 u42 42),(R u36 Z1773 36),(R Z2907 u128 128),Z3948⟩,⟨Z671,(R u101 Z1996 101),Z3321,(R Z4056 u91 91)⟩,⟨Z962,(R u37 Z2291 37),Z3569,Z962⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u21 Z1456 21),Z2617,Z3864⟩,⟨Z512,(R (R u36 Z1844 36) u44 44),(R u121 Z2941 121),(R Z3971 u79 79)⟩,⟨(R Z745 u31 31),Z2052,Z3375,Z4092⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2356 106),Z3642,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),Z2395,Z3733⟩,⟨Z300,(R u96 (R u95 Z1633 95) 96),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3909⟩,⟨Z565,(R u37 Z1907 37),(R (R Z3103 u123 123) u128 128),(R Z4001 u114 114)⟩,⟨(R u96 Z820 96),(R (R u106 Z2169 106) u122 122),Z3443,Z4136⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1248 57),(R Z2456 u44 44),Z3782⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),Z2794,(R Z3932 u114 114)⟩,⟨Z613,(R u37 Z1960 37),(R (R Z3205 u122 122) u128 128),Z4040⟩,⟨(R u20 Z897 20),Z2256,Z3519,(R Z4155 u56 56)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1340 u122 122),(R Z2537 u114 114),Z3823⟩,⟨(R u106 Z492 106),Z1808,(R u57 Z2915 57),Z3954⟩,⟨Z684,(R u101 Z2000 101),Z3325,(R Z4060 u91 91)⟩,⟨(R u20 Z995 20),(R u101 Z2307 101),Z3577,(R u20 Z995 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1506,(R Z2642 u123 123),Z3875⟩,⟨Z517,(R u37 Z1879 37),(R u57 Z2948 57),(R Z3975 u79 79)⟩,⟨(R Z749 u31 31),(R Z2060 u100 100),Z3395,(R Z4096 u56 56)⟩,⟨Z1076,(R u106 Z2366 106),Z3652,Z1076⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2413,Z3752⟩,⟨Z369,(R u96 (R u95 Z1638 95) 96),(R u37 (R u21 Z2719 21) 37),Z3915⟩,⟨(R Z586 u28 28),(R u37 Z1913 37),(R u127 (R u121 Z3132 121) 127),Z4006⟩,⟨Z830,(R (R Z2193 u44 44) u59 59),Z3458,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R Z2461 u44 44),Z3789⟩,⟨Z460,(R u36 Z1724 36),(R Z2804 u114 114),Z3937⟩,⟨Z617,(R u37 Z1970 37),(R u127 (R u95 Z3257 95) 127),Z4044⟩,⟨(R (R Z932 u84 84) u114 114),(R u106 Z2265 106),Z3545,Z4159⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),Z2560,Z3835⟩,⟨Z499,(R u36 Z1819 36),(R u57 Z2924 57),Z3958⟩,⟨Z697,Z2020,Z3331,Z4083⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z2322 101),Z3598,(R (R u20 Z1014 20) u28 28)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1518,Z2649,Z3888⟩,⟨Z521,(R u37 (R Z1888 u5 5) 37),(R u57 Z2955 57),(R Z3979 u79 79)⟩,⟨Z782,(R u57 Z2083 57),Z3417,Z4100⟩,⟨(R u21 Z1080 21),Z2370,Z3660,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1222 96),(R u127 Z2425 127),Z3758⟩,⟨Z401,(R u96 Z1646 96),(R u101 (R u85 Z2745 85) 101),Z3920⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1934 101),Z3166,(R Z4010 u56 56)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2219 u123 123),Z3500,(R Z4145 u114 114)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1312 u28 28),Z2476,Z3813⟩,⟨Z471,(R u106 Z1756 106),(R u127 Z2840 127),Z3942⟩,⟨Z634,(R u101 Z1986 101),(R (R Z3290 u32 32) u56 56),Z4048⟩,⟨(R u20 Z943 20),(R u37 Z2284 37),Z3551,(R u20 Z943 20)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1436,Z2567,Z3860⟩,⟨(R u106 Z503 106),(R (R u36 Z1839 36) u44 44),(R u57 Z2928 57),(R Z3964 u79 79)⟩,⟨Z722,Z2045,Z3339,(R Z4087 u114 114)⟩,⟨(R u21 Z1049 21),Z2343,Z3604,(R u21 Z1049 21)⟩⟩,⟨⟨Z262,(R u96 Z1537 96),(R u20 Z2656 20),(R Z3897 u79 79)⟩,⟨Z529,(R u101 Z1894 101),(R (R (R Z3075 u28 28) u44 44) u59 59),(R Z3986 u91 91)⟩,⟨Z790,(R u121 (R u106 Z2100 106) 121),Z3427,Z4127⟩,⟨(R u85 Z1105 85),Z2375,Z3668,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
