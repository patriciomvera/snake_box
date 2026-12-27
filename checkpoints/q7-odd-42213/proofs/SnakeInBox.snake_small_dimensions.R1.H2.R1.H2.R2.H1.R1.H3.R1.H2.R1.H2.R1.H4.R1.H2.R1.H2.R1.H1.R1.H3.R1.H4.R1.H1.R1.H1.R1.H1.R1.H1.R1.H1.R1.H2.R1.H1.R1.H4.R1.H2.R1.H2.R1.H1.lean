import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2752651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 92918464454791) (lf 15771828248) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 53331750412361) (lf 2023651)) (node (node (lf 10403111059) (lf 1474627) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711958) (lf 9076798002144061571270) (lf 3522821)) (node (node (lf 102814874558611) (lf 14362173526) (lf 102814874558611) (lf 102814874558611)) (lf 46734412161093) (lf 69825364418639) (lf 3211591))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 30239724199943) (lf 745551) (lf 909419)) (node (node (lf 7379454313395251101828) (lf 1278059) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243471) (lf 15101206733) (lf 17114783927)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 123709622493385) (lf 3277079)) (node (node (lf 14966595739) (lf 15772467302) (lf 14966595739) (lf 14966595739)) (lf 117111747289221) (lf 9371954918371161194702) (lf 3244369))) (node (node (node (lf 4764803079) (lf 9663963152) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 5436448781) (lf 69826438291535)) (node (node (lf 1216014783430647814) (lf 14227767331) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719377) (lf 14698602707) (lf 25502367852)) (node (node (lf 14429642899) (lf 15301640259) (lf 14429642899) (lf 14429642899)) (lf 16845889723) (lf 1794139) (lf 3375401)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 8634112179769926238370) (lf 3440987))) (node (node (node (lf 13745036271623) (lf 139647641436176) (lf 13745036271623) (lf 13745036271623)) (lf 92919941079177) (lf 7449747535) (lf 1958125)) (node (node (lf 114908697059465) (lf 17046986878) (lf 114908697059465) (lf 114908697059465)) (lf 12148170899) (lf 118761551708356) (lf 17047683296)) (node (node (lf 119307280507017) (lf 126457259802696) (lf 119307280507017) (lf 119307280507017)) (lf 17114325167) (lf 121510733455517) (lf 3359031)) (node (lf 319523) (lf 8486466157489704943750) (lf 1062975421309026468) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 114912455598217) (lf 1108012517094375590)) (node (node (lf 110512261111943) (lf 1335452) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 53331750363153) (lf 2056403)) (node (node (lf 14161240211) (lf 14362771542) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 9076798002144061472918) (lf 3326217)) (node (node (lf 14698111123) (lf 125359358771296) (lf 14698111123) (lf 14698111123)) (lf 46734143692805) (lf 123710025195735) (lf 3408201))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 1679555) (lf 1958123)) (node (node (lf 147339658526733) (lf 11274616867) (lf 147339658526733) (lf 147339658526733)) (lf 12819243183) (lf 14027399313) (lf 16712130777)) (node (node (lf 10256777027746147745798) (lf 12214689846) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101717107875993) (lf 119311307448473) (lf 3408153)) (node (node (lf 12819062935) (lf 2031851) (lf 12819062935) (lf 12819062935)) (lf 8412634141899923931268) (lf 1585320401457250336) (lf 3424597))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 13892722831) (lf 15033172003) (lf 13892722831) (lf 13892722831)) (lf 11879702697) (lf 1744981) (lf 1720444884831944766)) (node (node (lf 14429905047) (lf 876611) (lf 14429905047) (lf 14429905047)) (lf 1564735) (lf 14967087323) (lf 3506473)) (node (lf 10805813401) (lf 127007486189767) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 40134925950983) (lf 92369177608216) (lf 40134925950983) (lf 40134925950983)) (lf 828759099802173604) (lf 14027448519) (lf 1941713)) (node (node (lf 114910844559501) (lf 13087604776) (lf 114910844559501) (lf 114910844559501)) (lf 6863008549520194945170) (lf 52232641372183) (lf 3219847)) (node (node (lf 119309428007049) (lf 139651399532616) (lf 119309428007049) (lf 119309428007049)) (lf 401441) (lf 121510330736797) (lf 3506487)) (node (lf 1368227) (lf 57729796874311) (lf 61029942616103) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 57731273498665)) (node (node (lf 92919001325701) (lf 1278019) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 14027448521) (lf 1728691)) (node (node (lf 1243006692703223812) (lf 1474667) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 135802102669463) (lf 136903762043093) (lf 3457297)) (node (node (lf 121506572230797) (lf 16644833376) (lf 121506572230797) (lf 121506572230797)) (lf 97926681079912863791333380) (lf 15101321423) (lf 3539273))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 1794255) (lf 7315693645)) (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 5839167571) (lf 2056315)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280873) (lf 136904298930329) (lf 3522841)) (node (lf 14966841495) (lf 47834058006599) (lf 15101321437) (lf 3359063))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (lf 57727649128457) (lf 13758931085) (lf 16040911023)) (node (node (lf 13892968591) (lf 15435874339) (lf 13892968591) (lf 13892968591)) (lf 11879686289) (lf 1531270608053633044) (lf 17114718431)) (node (node (lf 18143619768341) (lf 2031683) (lf 18143619768341) (lf 18143619768341)) (lf 69823216672815) (lf 14967070931) (lf 3244331)) (node (lf 15100813465) (lf 127007083520135) (lf 13134568224772871192612) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 828759099802157192) (lf 14966972615) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 123156577386536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167217918116) (lf 1540282755446259734) (lf 3293443)) (node (node (lf 972878684850667656) (lf 126458065109076) (lf 972878684850667656) (lf 972878684850667656)) (lf 581699) (lf 1008927826794610844) (lf 3375425)) (node (lf 55528088969221) (lf 57729259970569) (lf 61029808136231) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 972891882211803272) (lf 1621353597059530792)) (node (node (lf 110511187435657) (lf 14362574934) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 14027448465) (lf 16712130775)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925158) (lf 123709622509721) (lf 3277077)) (node (node (lf 990879889489084556) (lf 15772450916) (lf 990879889489084556) (lf 990879889489084556)) (lf 125908377215173) (lf 140202699579599) (lf 3293515))) (node (node (node (lf 882795696314450053) (lf 3506559) (lf 882795696314450053) (lf 882795696314450053)) (lf 127005875364007) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 1335363) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 5839151123) (lf 17114816731)) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424628641944) (lf 9150593986187843240088) (lf 3227941)) (node (lf 999903581619568782) (lf 56629748359175) (lf 1859683) (lf 3490135))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929608) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 82208726765350394861289480) (lf 1925283) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3691405331) (lf 121510330785989) (lf 9408965512754617893054)) (node (node (lf 1261021641035644936) (lf 116561655005256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 17114325179) (lf 16846119067) (lf 3359023)) (node (lf 123705863938193) (lf 127008023044231) (lf 130307497435301) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 123155503644696) (lf 40134926016521) (lf 40134926016521)) (lf 1417379) (lf 14966972559) (lf 811059)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 34638307680279) (lf 135804250415303) (lf 3416479)) (node (node (lf 18924920850) (lf 139652204838996) (lf 18924920850) (lf 18924920850)) (lf 1630403) (lf 53332690001999) (lf 3506497)) (node (lf 95119098552453) (lf 12101532530700077023240) (lf 13208364209916567142438) (lf 3228009))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (lf 99517413499013) (lf 119311039013063) (lf 1108016365720846534)) (node (node (lf 110510650499207) (lf 16644243480) (lf 110510650499207) (lf 110510650499207)) (lf 1925295) (lf 53331750412305) (lf 2023635)) (node (node (lf 12013723795) (lf 1597620) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 8191327264458147414166) (lf 3547567)) (node (node (lf 120407060603027) (lf 15772336214) (lf 120407060603027) (lf 120407060603027)) (lf 55530505183301) (lf 12913153249393756520526) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 876623) (lf 876643)) (node (node (lf 7379454317793297612932) (lf 1925276) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449600047) (lf 123709085556881) (lf 16577781975)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 136904298930389) (lf 3293463)) (node (node (lf 10805764239) (lf 16644882534) (lf 10805764239) (lf 10805764239)) (lf 125907840311429) (lf 1843297) (lf 3342673))) (node (node (node (lf 1543626759) (lf 10939924496) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 7315497029) (lf 69826438291503)) (node (node (lf 9731956871) (lf 14228414548) (lf 9731956871) (lf 9731956871)) (lf 3288670225) (lf 14430134419) (lf 2089087)) (node (node (lf 118209782145171) (lf 15302418532) (lf 118209782145171) (lf 118209782145171)) (lf 12550824091) (lf 6376087635) (lf 3408169)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 1876069) (lf 3490139))) (node (node (node (lf 22541129293831) (lf 10470227992) (lf 22541129293831) (lf 22541129293831)) (lf 101716705222823) (lf 6375989319) (lf 1958097)) (node (node (lf 114909770817679) (lf 12080971816) (lf 114909770817679) (lf 114909770817679)) (lf 12550856883) (lf 120960574963908) (lf 3162371)) (node (node (lf 119309428007063) (lf 13422649416) (lf 119309428007063) (lf 119309428007063)) (lf 1144019321196298414) (lf 123709890928845) (lf 3408183)) (node (lf 417827) (lf 1646665) (lf 129757741613220) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 119310502109321) (lf 1108016365720617126)) (node (node (lf 84122371432581) (lf 11275567144) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 945853788618670227) (lf 15033860192) (lf 945853788618670227) (lf 945853788618670227)) (lf 105015777091751) (lf 9076798001593970114710) (lf 3293453)) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (lf 55530236715013) (lf 15101321435) (lf 3424585))) (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100617059377319) (lf 1794253) (lf 1925347)) (node (node (lf 147339658502148) (lf 11275624488) (lf 147339658502148) (lf 147339658502148)) (lf 11879702671) (lf 15101206673) (lf 16712130745)) (node (node (lf 10256777044238822162438) (lf 15772074038) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136901614297257) (lf 136903762026649) (lf 3424537)) (node (node (lf 12819062927) (lf 17046683755) (lf 12819062927) (lf 12819062927)) (lf 8412670170696942895236) (lf 193520556818464) (lf 3473749))) (node (node (node (lf 79187223900077411688054791) (lf 9664225296) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 22542605918217) (lf 15906513101) (lf 13503584176538449985582)) (node (node (lf 113811198713999) (lf 15033720928) (lf 113811198713999) (lf 113811198713999)) (lf 11879702673) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 118209782145159) (lf 1925187) (lf 118209782145159) (lf 118209782145159)) (lf 4228309039) (lf 14832853203) (lf 3522857)) (node (lf 10805813393) (lf 113812943986823) (lf 13134568226422340206660) (lf 3342687))) (node (node (node (lf 13745036271621) (lf 12080840728) (lf 13745036271621) (lf 13745036271621)) (lf 792726454291169416) (lf 14966989007) (lf 1941681)) (node (node (lf 97317584773257) (lf 109962437656616) (lf 97317584773257) (lf 97317584773257)) (lf 101716973740197) (lf 1540282755446358086) (lf 3227907)) (node (node (lf 828750302635278472) (lf 117661971955796) (lf 828750302635278472) (lf 828750302635278472)) (lf 175926021586976) (lf 1008927827197329612) (lf 3522871)) (node (lf 1466531) (lf 44535120453641) (lf 57731273252903) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 936859236700815496) (lf 57731273269289)) (node (node (lf 110511187370117) (lf 1597596) (lf 110511187370117) (lf 110511187370117)) (lf 1062946280693858444) (lf 114912858284177) (lf 1126035161941164210)) (node (node (lf 1243039678253408274) (lf 1925300) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 105015642841255) (lf 119311441764505) (lf 3522833)) (node (node (lf 87971467575436) (lf 139653010145376) (lf 87971467575436) (lf 87971467575436)) (lf 117111747322053) (lf 140202699612375) (lf 3162443))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 1925327) (lf 1639370194860933196)) (node (node (lf 95118293049477) (lf 12215148598) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 6107603027) (lf 1040507)) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (lf 136901614280857) (lf 136903761928345) (lf 3162395)) (node (lf 855771900466610318) (lf 56630151028807) (lf 15101305049) (lf 3408215))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 10920688686960707141640) (lf 15906611405) (lf 17114718415)) (node (node (lf 927837190414786694) (lf 15436374118) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 186922681532436) (lf 17114718399)) (node (node (lf 13745439023113) (lf 2031811) (lf 13745439023113) (lf 13745439023113)) (lf 1432213954964668462) (lf 16846151899) (lf 3260715)) (node (lf 15100813457) (lf 127008023109831) (lf 13134568226422339960868) (lf 3473761))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 876591) (lf 16040714439) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 125355600674856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148162724) (lf 12617996332616565440534) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 14227955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 680003) (lf 1826911) (lf 3408193)) (node (lf 1315073083908046852) (lf 12101532530700077023300) (lf 13208364209916567371846) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 647245) (lf 1621353596925313064)) (node (node (lf 110512261177481) (lf 15033663584) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 123709085556937) (lf 16712130743)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 9076653869361651925142) (lf 136903762043081) (lf 3293461)) (node (node (lf 120956816408716) (lf 16644866148) (lf 120956816408716) (lf 120956816408716)) (lf 117111478853765) (lf 14967038159) (lf 3342667))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 1679437) (lf 130307497500845)) (node (node (lf 918828892453707908) (lf 1597603) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 14430150867) (lf 17114816699)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 1116994424494424216) (lf 9150562459341049888920) (lf 3309861)) (node (lf 999903581619536014) (lf 56630687948871) (lf 6913040483) (lf 3539287))) (node (node (node (lf 13356032135) (lf 9664552976) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331913224) (lf 1695823) (lf 131407143362735)) (node (node (lf 82209907429036952849072140) (lf 2031651) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1378131176212152338) (lf 121510599237829) (lf 2089209)) (node (node (lf 1261025489527685128) (lf 117661166649416) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819292335) (lf 9224371956933029675162) (lf 3178801)) (node (lf 1008894837687255184) (lf 8486466157489772093634) (lf 129757741859012) (lf 3228003))) (node (node (node (lf 40134926082057) (lf 125354526933016) (lf 40134926082057) (lf 40134926082057)) (lf 1532077) (lf 16040714383) (lf 679987)) (node (node (lf 1812111379) (lf 16644374568) (lf 1812111379) (lf 1812111379)) (lf 30239992635415) (lf 119311441649815) (lf 3449251)) (node (node (lf 10537361555) (lf 123159664394326) (lf 10537361555) (lf 10537361555)) (lf 1728707) (lf 69825498701911) (lf 3522881)) (node (lf 125905692598437) (lf 12101532530700077006856) (lf 13208364209366475784230) (lf 3342697))))) (node (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (lf 125906229502117) (lf 119310502125705) (lf 1108016365720846502)) (node (node (lf 92919001325703) (lf 139648178307096) (lf 92919001325703) (lf 92919001325703)) (lf 1532067) (lf 53331750395977) (lf 2023603)) (node (node (lf 14161207443) (lf 13423247432) (lf 14161207443) (lf 14161207443)) (lf 1396149973036613654) (lf 9076798002144061571222) (lf 3358983)) (node (node (lf 120409073885339) (lf 16644751446) (lf 120409073885339) (lf 120409073885339)) (lf 42336097181701) (lf 12913288357932669026382) (lf 3342663))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 7379454317793767399558) (lf 2031772) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 91277957943850287122137102) (lf 14027432081) (lf 16577781943)) (node (node (lf 47832446984199) (lf 125356540198966) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974297) (lf 123709622493337) (lf 3326231)) (node (node (lf 12819112087) (lf 139653412798566) (lf 12819112087) (lf 12819112087)) (lf 125908377182341) (lf 53332689952801) (lf 3375445))) (node (node (node (lf 2617434119) (lf 92368640737296) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 5167947789) (lf 69826438094895)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 1369121227842846736) (lf 14698569875) (lf 1720444884832075870)) (node (node (lf 12282159239) (lf 15435874371) (lf 12282159239) (lf 12282159239)) (lf 16845856923) (lf 8255168603) (lf 3424553)) (node (lf 6509830169) (lf 98531217821735768159698950) (lf 59930430971973) (lf 3211615))) (node (node (node (lf 22541666164743) (lf 10200834072) (lf 22541666164743) (lf 22541666164743)) (lf 101716168335497) (lf 7449731143) (lf 1958065)) (node (node (lf 97316510998665) (lf 100066832859176) (lf 97316510998665) (lf 97316510998665)) (lf 12282388627) (lf 120960776315076) (lf 3187075)) (node (node (lf 101715631349897) (lf 15772221512) (lf 101715631349897) (lf 101715631349897)) (lf 516145) (lf 123709890928797) (lf 3424567)) (node (lf 811043) (lf 44535120453701) (lf 1892455) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 8412526040113757855906) (lf 119311039013001) (lf 9076870067985174806694)) (node (node (lf 92918464454789) (lf 1474716) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 46730922074131) (lf 15302295652) (lf 46730922074131) (lf 46730922074131)) (lf 135802505339063) (lf 123709622509781) (lf 3326221)) (node (node (lf 88521223397517) (lf 15033262176) (lf 88521223397517) (lf 88521223397517)) (lf 55531042086981) (lf 123710025162959) (lf 3457353))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 1925325) (lf 2056427)) (node (node (lf 86321394720901) (lf 1474595) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 8265082710607389065360) (lf 16711884985)) (node (node (lf 10268893331) (lf 16644489270) (lf 10268893331) (lf 10268893331)) (lf 136901614297241) (lf 136904298930377) (lf 3473689)) (node (node (lf 14966546575) (lf 17047576702) (lf 14966546575) (lf 14966546575)) (lf 8412670172895966150788) (lf 1585320401457250336) (lf 3490133))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (lf 57727649128487) (lf 14832738501) (lf 17114718439)) (node (node (lf 11745222791) (lf 15301640227) (lf 11745222791) (lf 11745222791)) (lf 97318390276241) (lf 186922681647172) (lf 17114816735)) (node (node (lf 7896026202252887867526) (lf 1597547) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8523341879) (lf 16846135515) (lf 3162411)) (node (lf 15100813469) (lf 127008023060679) (lf 13134568226422340206628) (lf 3375457))) (node (node (node (lf 22541129293829) (lf 100065759117336) (lf 22541129293829) (lf 22541129293829)) (lf 828755251310133384) (lf 16040730831) (lf 1712305)) (node (node (lf 6493974569610265067656) (lf 116559507521576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101167217918116) (lf 1540282755446358038) (lf 3252619)) (node (node (lf 972865490711134344) (lf 123159530176596) (lf 972865490711134344) (lf 972865490711134344)) (lf 1597507) (lf 1008927827197329564) (lf 3277119)) (node (lf 1859747) (lf 57729796874309) (lf 61029808365639) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 972888033719779464) (lf 57731139051561)) (node (node (lf 110512261111941) (lf 13423050824) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 15101206735) (lf 17114800375)) (node (node (lf 1243039678052057092) (lf 2031796) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 105015642742935) (lf 123709622509769) (lf 3178773)) (node (node (lf 990879889489084556) (lf 126459138850916) (lf 990879889489084556) (lf 990879889489084556)) (lf 125907840344261) (lf 14967070935) (lf 3195211))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 1794243) (lf 15906676941)) (node (node (lf 112710479093893) (lf 548899) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 5704933395) (lf 1007707)) (node (node (lf 12282175639) (lf 14227767363) (lf 12282175639) (lf 12282175639)) (lf 136901614182553) (lf 9150593986187843240136) (lf 3293467)) (node (lf 999887088542466190) (lf 56630687899719) (lf 15101305041) (lf 3424599))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929636) (lf 14832738445) (lf 17114718383)) (node (node (lf 1187857) (lf 1925155) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 121510599237843) (lf 140204578824415)) (node (node (lf 18143619751945) (lf 17046683715) (lf 18143619751945) (lf 18143619751945)) (lf 12819325111) (lf 14967070875) (lf 3309867)) (node (lf 88521223381137) (lf 118211393151111) (lf 130307497681061) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 116558433779736) (lf 22541666230281) (lf 22541666230281)) (lf 163834346455074) (lf 13893165199) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 126455112319016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12349513892) (lf 119311441748167) (lf 3326211)) (node (node (lf 972878685320454280) (lf 15772319828) (lf 972878685320454280) (lf 972878685320454280)) (lf 811075) (lf 53332690034775) (lf 3440961)) (node (lf 1315106069256880132) (lf 12101424440460528091144) (lf 13208364209916567371814) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 745549) (lf 1925227)) (node (node (lf 110512261243017) (lf 15302099044) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 14027432137) (lf 17114783975)) (node (node (lf 30238247673863) (lf 109963377180726) (lf 30238247673863) (lf 30238247673863)) (lf 9076626847213796245654) (lf 119311441666201) (lf 3211543)) (node (node (lf 120957017759884) (lf 139653278580836) (lf 120957017759884) (lf 120957017759884)) (lf 125907571875973) (lf 17114587351) (lf 3178833))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 6715398561535624495238) (lf 5436448837) (lf 1067481769849749676)) (node (node (lf 1171471) (lf 13422362659) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 14698586323) (lf 16846119099)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 12819325107) (lf 9150593986187843141784) (lf 3326245)) (node (lf 999903581216882830) (lf 56630151012359) (lf 106993846205060452603936802) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 15771762704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 5436465223) (lf 140203773255855)) (node (node (lf 82209907429036952849072136) (lf 2031779) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282405043) (lf 990910679573217476) (lf 2089185)) (node (node (lf 1261025489527668744) (lf 123158724870216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 140200551833775) (lf 123709890978005) (lf 3227955)) (node (lf 1335331) (lf 7896134315035445444742) (lf 129757741858980) (lf 3342691))) (node (node (node (lf 79791760605864921497911300) (lf 126454038577176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925293) (lf 8781650092566125265038) (lf 1666398938913718322)) (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 34638307581975) (lf 122609976631495) (lf 3457285)) (node (node (lf 12550643867) (lf 125358687682646) (lf 12550643867) (lf 12550643867)) (lf 1859779) (lf 69825498701903) (lf 3547567)) (node (lf 99517145063557) (lf 114912455614661) (lf 131407143526599) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 119311039013061) (lf 1071983720075411622)) (node (node (lf 110511187370119) (lf 1277987) (lf 110511187370119) (lf 110511187370119)) (lf 1925307) (lf 53331750395921) (lf 2056419)) (node (node (lf 12013756563) (lf 14228553812) (lf 12013756563) (lf 12013756563)) (lf 11437260579116744491030) (lf 9076770979996205891734) (lf 3383707)) (node (node (lf 12550627475) (lf 139652339056726) (lf 12550627475) (lf 12550627475)) (lf 55531042054213) (lf 12913288357382577635406) (lf 3375433))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 1695949) (lf 1941739)) (node (node (lf 7379454317793767399556) (lf 17046929534) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879702695) (lf 15101206729) (lf 16577650871)) (node (node (lf 10256632912558071889926) (lf 126456051843126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614297269) (lf 136903762026697) (lf 3375385)) (node (node (lf 10403111055) (lf 2031723) (lf 10403111055) (lf 10403111055)) (lf 7822338331541218279556) (lf 193520556818512) (lf 3391829))) (node (node (node (lf 4764917767) (lf 12080775184) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 14027432133) (lf 13503584176538450182222)) (node (node (lf 11745239183) (lf 14362632278) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 8043744303020015894674) (lf 1720444884832075838)) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (lf 1126004372998078618) (lf 12765696389844703002650) (lf 3457321)) (node (lf 6509830161) (lf 118211393167559) (lf 59930430971941) (lf 3293535))) (node (node (node (lf 40133852209159) (lf 10939990040) (lf 40133852209159) (lf 40133852209159)) (lf 101716168319113) (lf 7449862223) (lf 16040730801)) (node (node (lf 114908697043081) (lf 11274838056) (lf 114908697043081) (lf 114908697043081)) (lf 12550824083) (lf 1761367) (lf 3195139)) (node (node (lf 119309428072601) (lf 16644636744) (lf 119309428072601) (lf 119309428072601)) (lf 516129) (lf 123709890863261) (lf 3473719)) (node (lf 1351843) (lf 57729259987013) (lf 61029942616135) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 8412490009117514285188) (lf 972891882211819716) (lf 57731273498697)) (node (node (lf 110510650499205) (lf 12215091254) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 123709085573321) (lf 1859763)) (node (node (lf 46730922074117) (lf 15436513382) (lf 46730922074117) (lf 46730922074117)) (lf 101717107859607) (lf 119311441764553) (lf 3293455)) (node (node (lf 121506840682651) (lf 15772418144) (lf 121506840682651) (lf 121506840682651)) (lf 55531042021381) (lf 15101321431) (lf 3490121))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 1695939) (lf 1941613)) (node (node (lf 95118293082253) (lf 1474723) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 1728595) (lf 136905708208312)) (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (lf 101716973658265) (lf 123709622395033) (lf 3490073)) (node (node (lf 12819030159) (lf 17047683198) (lf 12819030159) (lf 12819030159)) (lf 1630279) (lf 193520556703776) (lf 3539285))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (lf 57727112241161) (lf 15906480325) (lf 16040911055)) (node (node (lf 13892706439) (lf 15302156388) (lf 13892706439) (lf 13892706439)) (lf 11879686313) (lf 186922681647124) (lf 17114816703)) (node (node (lf 1253401) (lf 1925315) (lf 1253401) (lf 1253401)) (lf 8523341871) (lf 14832853147) (lf 3195179)) (node (lf 10805780625) (lf 118210990497927) (lf 13134550210374361710628) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173576) (lf 14027448463) (lf 130857723101360)) (node (node (lf 7674566190327676371080) (lf 117659019165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12349513906) (lf 1540278906820018198) (lf 3260675)) (node (node (lf 972878685320454294) (lf 125358553464916) (lf 972878685320454294) (lf 972878685320454294)) (lf 565315) (lf 1008927827197264028) (lf 3350935)) (node (lf 1351717) (lf 44535120437257) (lf 61029808365607) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 25841275035655) (lf 972891882211819656) (lf 1621353597059760200)) (node (node (lf 92919001391241) (lf 14228357204) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 123709085573265) (lf 16712130791)) (node (node (lf 1237015) (lf 17047126142) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 136904298930391) (lf 3227925)) (node (node (lf 120957017759898) (lf 15301697636) (lf 120957017759898) (lf 120957017759898)) (lf 112713432342661) (lf 17114587355) (lf 3244363))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 1925339) (lf 15906676909)) (node (node (lf 112711552966797) (lf 1597475) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 6107619411) (lf 8523833435)) (node (node (lf 14429659287) (lf 14228676692) (lf 14429659287) (lf 14429659287)) (lf 833265998702641304) (lf 8265118743802991411352) (lf 3178789)) (node (lf 999903581619568790) (lf 47833655336967) (lf 8302034753247350751392) (lf 3473751))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 10920940888539839889416) (lf 15906480269) (lf 140203773452495)) (node (node (lf 44533509398537) (lf 1335403) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 119311307530437) (lf 140204578824383)) (node (node (lf 1261025489527685140) (lf 17047249022) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 140200551866551) (lf 14698569883) (lf 3326251)) (node (lf 123705863938201) (lf 127007486173319) (lf 125909316706469) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 16040845519) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 11275165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 122610110881991) (lf 3350935)) (node (node (lf 1269787) (lf 16644735060) (lf 1269787) (lf 1269787)) (lf 1614019) (lf 69825498701915) (lf 3473729)) (node (lf 99517413531813) (lf 12101532526851584983048) (lf 13208337187768711561254) (lf 3211625)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 647235) (lf 893035)) (node (node (lf 6198790635083801870468) (lf 15436316774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 114912724066449) (lf 17114783959)) (node (node (lf 47830433718279) (lf 116560447045686) (lf 47830433718279) (lf 47830433718279)) (lf 9076653869361651826838) (lf 136903762043033) (lf 3227927)) (node (node (lf 10805797015) (lf 15435915366) (lf 10805797015) (lf 10805797015)) (lf 125908377247941) (lf 17114587343) (lf 3211601))) (node (node (node (lf 2617319431) (lf 10470162448) (lf 2617319431) (lf 2617319431)) (lf 8486322024707362447522) (lf 7315529805) (lf 1957999)) (node (node (lf 25839664226311) (lf 13423108168) (lf 25839664226311) (lf 25839664226311)) (lf 3288719401) (lf 14295916691) (lf 1144052309766652090)) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (lf 12819325083) (lf 9150593986187708924056) (lf 3309863)) (node (lf 1318945) (lf 56630687883271) (lf 15504023779) (lf 3391835))) (node (node (node (lf 1122313) (lf 16644177936) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 82209907429036952849055752) (lf 17046683683) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 120960776315090) (lf 2040033)) (node (node (lf 101715094462601) (lf 125357748158536) (lf 101715094462601) (lf 101715094462601)) (lf 17114325175) (lf 123709890977949) (lf 3309875)) (node (lf 303139) (lf 8486430125394151096454) (lf 125909249589412) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 10201423896) (lf 84122371432583) (lf 84122371432583)) (lf 1433763) (lf 1712209) (lf 2056439)) (node (node (lf 5570224147) (lf 12215287862) (lf 5570224147) (lf 5570224147)) (lf 1396149973036711974) (lf 122609976533143) (lf 3514795)) (node (node (lf 14698127515) (lf 126458199326806) (lf 14698127515) (lf 14698127515)) (lf 1613893) (lf 69825364451415) (lf 3178821)) (node (lf 125906229469349) (lf 119310502125765) (lf 127008828350631) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa4d8c3b509d5 0x1a4d9c3bb0af2 0xc7a4dac123024a 0x1f4218bc3170d0a) (w 0x26de395831f9036 0x80c17a49b98b56 0x26f616e831a9377 0x1b224dfc1fd05e9)) (q (w 0x12c427649c18d66 0x1b0433984cc9387 0x271e33986c8938b 0x16440dd805908f9) (w 0x1f82156c2a9055a 0x1ec427849c9904a 0x272e0ad87270e0e 0x273634f85990a01))) (q (q (w 0x1e1c4e7c8310f61 0x274e418876093a3 0x209441149d58e4e 0x16ac36087cf13af) (w 0x66a4edc63113b3 0x1a4eec451089a 0x34a4efc06500de 0x1a3c30242b98572)) (q (w 0x4840ab49e18d0a 0x27964e7872693c7 0x1b244f3c6750601 0x1bfc41a876913d3) (w 0x27ae3da87b90df6 0x137a4f6c67b09d9 0x12c426749ef8d12 0x27ce34f850493e3)))) (q (q (q (w 0x1a8c1ef49f5826e 0x20ba4fbc5030a0a 0x27ee41089f99062 0x99e179826705dd) (w 0x6a4fec17b0325 0x14224ffc12d0266 0xf1c281c5030d06 0xe6c27045098b1a)) (q (w 0xb94171818a9403 0x281619886ae9407 0x241a503c5bb0be5 0x282648a89050a4e) (w 0x282e295853312b1 0x282c4b3852912ed 0x21cc29388749417 0x2572505ca0b1106))) (q (q (w 0x259a506c5330a62 0x283650689910a5e 0x220c439852d10f1 0x20c43d24a0d941a) (w 0x207c3ca4a0f8f62 0x284e41887cc9423 0x285e2d68a15905e 0x203e383880f0cf9)) (q (w 0x2866197833311f5 0x286e3f8880d0f6d 0x173a50ec35f062d 0xd7c18d4a1f8cee) (w 0x20943d34a218d42 0x1ec2512c7cf1447 0x1f5c3ea4a139426 0x141a514c779144f))))) (q (q (q (q (w 0x206c3d44a2b879a 0x28be33986c4945b 0x286447183351229 0x7fc4cc82889433) (w 0x140a518c1e703ee 0xd343644a33879e 0x28de4188770946b 0x1dc2093c71d024d)) (q (w 0x7240d9471d93a6 0x28ee34282ee9473 0x245251ec1c902d5 0x139251fc9050a66) (w 0x1a644c34a418726 0x1a6c3574a438d2a 0x1bce3798722948b 0x1e62391c71d06d5))) (q (q (w 0x9d421287550f92 0x18a432a8288948f 0x292e17082ee9493 0x1d5a526c3cf0035) (w 0x1aba3abc2750dee 0x12ec26f4a4f8d32 0x294e4e384ea94a3 0x27d252ac7cf0b5d)) (q (w 0x7240b649f58b3a 0x1c7e40c871e94af 0x29662b085690871 0x105a52dc2dd05dd) (w 0x1c9252ec415088e 0x254c00d47258dee 0x14cc4c2495391ba 0x147c4ad4a5f8a3a)))) (q (q (q (w 0x1eaa52fca5f12ce 0x16ba530c7e5101a 0xf3c2834a63944a 0x8cc352860a94cb) (w 0x29a6115831694cf 0x20ba1abc3570511 0x29ae1b58a37946e 0x1eb2531ca6309a5)) (q (w 0xde452647ad8fae 0x29b62c48a32949b 0x1faa537c58f0a05 0x1adc3644a719062) (w 0x1d563aa82748d6f 0x10e2539c23504dd 0x27fa53ac549089a 0x27fe09b88c71276))) (q (q (w 0x6a53bc6a70639 0x255c4978139025e 0xf4c1e4895a94f3 0x29f62b0889494f7) (w 0x25a252cca5909bd 0x206c4134a7f8b3a 0x12ec52c88949503 0xde44b283dd12b2)) (q (w 0x1b6c4c34a8380b6 0x106401782f2950b 0x6c1c984e50892 0x1a4425e84bf0872) (w 0x2a262a68692950f 0xe4c00d843905c2 0x2a1c27084df0736 0x2a2e2b48a40950f)))))) (q (q (q (q (q (w 0x2a3652c84bd0872 0x5b2547c63d0cdd 0x1acc5424a918132 0x2a4e317866e950b) (w 0x29d62708a7509bd 0xa042a986cd0d7d 0xe8454746cd8506 0x50400d84e1074a)) (q (w 0x218a54ac4bb06f2 0xa0c43a84bb14b2 0x2a6636d8978952f 0x2a6e25d8a750a09) (w 0x2a7643a8333120d 0x21b254fc6db1109 0x23fa550c86b064e 0x2a86550832d0666))) (q (q (w 0x1dd2551c34d05fd 0x1682552c7451036 0x6cc2388aa78aaa 0xe642ef4aa98376) (w 0x2ab635e86929557 0x2a1a557c49d0831 0x218a543c52703d2 0xde41e48527151a)) (q (w 0x1f342d54ab19102 0x1ec455ac7071567 0x15ec55cc4eb156f 0x45c0df81ba9577) (w 0x10945088802957b 0x12ec52c4abf8c92 0x2b0602d837907ba 0x294a561c3370d5d)))) (q (q (q (w 0x1bec37f88350f72 0x15ec17f87650ed2 0x206c3da4a53869a 0x13ac563c835158b) (w 0x19d433d8a351593 0x2a5a529c57b14a6 0x2214529887707a6 0xc9c550823d0db6)) (q (w 0xde4357886b0662 0x84c0f48697075e 0x1e2a54bc4c900b6 0x2b363e88acb9036) (w 0x2b462d68acf87f2 0x1d92569c1c700f2 0x2b5e41a8ad59036 0x1baa56cc6c905fe))) (q (q (w 0x1c3a88adb9032 0x2b7e2ed887a95bb 0x1d12570c6bf0d25 0x6fc5544ae39036) (w 0x27042d681170692 0x1ec441787d109e2 0x1e1c3c587070df6 0x1b0c2d183af07e6)) (q (w 0x6e2572c8770af6 0x151c2d58177037e 0x1ba43ca8425096e 0xd241a786491006) (w 0x1f4441a89c10d8a 0x15ec437887f0f82 0x2b6c3cb41778d66 0x3fc3e0c425000e))))) (q (q (q (q (w 0x13c40348073096e 0x1e2c3da83f709d6 0x2b9424281770df6 0x21bc43f8865075e) (w 0x192256dc8770af6 0x1acc4e086c5069e 0x6f40e58a0295cb 0x2b82501c31b0376)) (q (w 0x21b4501831306aa 0x21bc4328881136a 0xa412b49b5822e 0x1e5c37686eb136a) (w 0x13c425784b7084a 0x1bec3a287b509d6 0x12241f78177107a 0x21bc43f8213090a))) (q (q (w 0x5da501c57b0d86 0x8c1c283f91596 0x1c1c41086c0870b 0x2b94212882f0886) (w 0x1ba437688030f2e 0x12dc4da86e70dd6 0x1b0c437887f095e 0x1f342d34ae18d66)) (q (w 0x2b962bd87b10e0e 0x2b4c2788ae11079 0x280c1c28ae509d6 0x21dc2bd83af15b6) (w 0x1bec3a28252870b 0xb0c0e385ad0fa2 0x2ec0c6810a9407 0x82c07a80f105c2)))) (q (q (q (w 0x2b8400e801b0146 0x12bc08b8a03107a 0x13c431b866b03de 0x2b942ed85df09d6) (w 0xebc1bc837f07e2 0x15ec02d821303d2 0x21cc434861510f6 0x15ec3e885a6831b)) (q (w 0x1b9c374812687e3 0x3fc2754127800e 0x1a40398a53024e 0x1e2c3da83f509e2) (w 0xebc0c683f10df6 0x21cc43788650426 0x1afa093c8690af6 0xb94349831b0682))) (q (q (w 0xfc6529886c831b 0x26d400e801b031a 0x10943cb86ed0dd6 0x13c425784b7022e) (w 0x20f437d87b509d6 0x49c242848902ee 0x7a41d78869070a 0x21bc43f88810426)) (q (w 0x116c218842710e6 0xf74238846908ea 0x15ec361805b06f2 0xd1435f412790ee) (w 0x5de17086930216 0x1794093823307e1 0x144443b86ad0426 0xebc2ff8ab1152e))))))) (q (q (q (q (q (q (w 0xb7417841278d2e 0x49e0938a9e870b 0x2b7a1f8c57b09d5 0x1b041bf83870c5e) (w 0x1c1c3d28821099a 0x15ec35984eb0f62 0x20943c449b58962 0x26d454f4a038f4e)) (q (w 0x49c2ff83af10ea 0x2a5e51284cc936b 0xdaa558c08d04e1 0x72c0dd4ad3869a) (w 0x2b7e50a86c895b7 0x6ec0da833f06c5 0x2b964e9878695c3 0x42a37ac6f70de9))) (q (q (w 0x19ac13846f785c2 0x2b9e19881ff0bba 0x7dc14486bd02ed 0xb84349888103d2) (w 0xa2416f82ec82ef 0x6a574c271059e 0x13ec57481fd02ee 0x21ac19886af09ea)) (q (w 0x16c0f483790db6 0xbd443541779102 0x5de0bb826504c2 0x2ba626686770b95) (w 0x2bae37c87a70fc2 0x17fc34b822f02ed 0x2a8452d417790ee 0x1a4a576c2f710d6)))) (q (q (q (w 0x2bb411e4aef85c6 0x5dc02d81e915e3 0x2af42d749b5936a 0x2af63b187cf060a) (w 0x1bec41a86490d8d 0x2b6417f857d0eca 0x133c1c481108ecb 0x1d9433d82d9099a)) (q (w 0x1b9437487151006 0x1e9c13a874d0e9e 0x2afa579c34d0d66 0x1b1c24284810aee) (w 0x1be44198abd1382 0x8e4436834d15e6 0x26d414a82b1055e 0x179436d88850d66))) (q (q (w 0x21bc43f88650426 0x169a4dac12710ea 0x16aa55ec839144e 0x273c4104af58f9e) (w 0x2be63eb87b895ef 0x292c00d4afb8ed2 0x1a4a57fc9bf15fb 0xb8c1444b018aae)) (q (w 0x16ac1b389c09607 0x1c1c37d87cd106a 0x2c1627587b10f6a 0x12c436d88850af6) (w 0x26d443983cd10ee 0x26d60938875075e 0x2bc2582c4b11609 0x11fc317866f054e))))) (q (q (q (q (w 0x1f3441085a70d82 0x3ec0bc4af183d2 0x28d4576886c960f 0x1c1c41786b30ae6) (w 0x1acc582817715e2 0x16c1d786db110a 0x15cc09388750c02 0xd3456c4127936a)) (q (w 0x26d633d84cc82ef 0x13aa576c6350bb5 0x98c11e4af18962 0x1aec1444b09854e) (w 0x2c3657d83029617 0x1d243c7c7d70f1d 0x2c4612c83f9161f 0x1412398c7030e61))) (q (q (w 0x45c0ad4b138b2a 0x24841e6891c962b 0x133c26984b1070e 0x2c661c384cc962f) (w 0x209a58dc47f0b5d 0x1b042698b1d945a 0x17742ef862f06fe 0x2c5e58b8924963f)) (q (w 0x2c8637686eb000d 0x2c8e2698a0307e9 0x42a4dcc9b902b9 0x1a4c00d86bf0ab2) (w 0xa0c14082eb0412 0x2c9e30a83f6964b 0xc0a594c17d036d 0x1d40ad4b2b8cea)))) (q (q (q (w 0x1ea44da82fe965b 0x209c38386fb0ec2 0x111c1d349b59042 0x17743378209165f) (w 0x26d4598c6c10c5e 0xc12599c4c906fe 0x1c1c5928761022e 0x1b0421c88210982)) (q (w 0x176c2ef862f0c6a 0x1acc361834d1666 0x1ca458a4b338506 0x208c26086f9164a) (w 0x18bc31a86c10872 0x1acc36185db0bbe 0x12bc4fb4b158506 0x16ac26681170ae6))) (q (q (w 0x1ca43e787a902b6 0x208c41386f90df6 0x2c541bf8b31164b 0x2ccc472891d00f6) (w 0x84c0f4823d066e 0x2c560e284c90d66 0x17743378037165d 0x2cc62608aac965f)) (q (w 0x18dc31a82890872 0x2cbc2ed4b338c4e 0x8e41848b33166b 0xc2626481e9162a) (w 0xc9c14580370415 0x19ac11e85dd0bb6 0x7a434b8309054e 0x1ec59343098d5a)))))) (q (q (q (q (q (w 0x238c482890d162b 0x13343d386f90f12 0x24141c3890c964f 0x15cc3e885aa966f) (w 0x12bc3c589f70df6 0x1ec30a8b2707ee 0x24144868b37061e 0xebc1bc833711c6)) (q (w 0x2c6a4fbc1c500b6 0x18bc37d866f0fa2 0x2c941fb86c10f16 0xebc1bc807b0c2a) (w 0x2ce63ab880a964b 0x23943b2c34d0eca 0x2cee35988a911ee 0x23344cb87651249))) (q (q (w 0x7143598b3b164a 0x2a4e23f8a92967b 0x209c59fc5af0d82 0x1ea437c86fb0f9e) (w 0x1d9448e47a98f4e 0x19ec59e8963117a 0x1acc0e287a9099a 0x1c9c08b81568ecb)) (q (w 0x1d842b987070a0a 0x2c5c1a682ff15b2 0x132e257867b0996 0x2c5e3e68821167d) (w 0x1c401881f0dcd 0x4742be86210c92 0xc1451a86c703c6 0xe1c48e46e785fe)))) (q (q (q (w 0xd343734b3d924a 0x1c1c3b0882f167a 0x133c086810f162e 0x1ea43b2836f0996) (w 0xc9c11e8295054e 0x17941bc830913ee 0x16c10981e90d2e 0xf3435985ff0c02)) (q (w 0x1ab409381c507a6 0xdfc2ef8b368613 0x1d8417f867b099a 0x1ea458b834d0e0e) (w 0xcc412f826311fe 0x180410983090466 0x7141e686b30bfe 0x110c3604309824e))) (q (q (w 0x1be421288230997 0xdac37687730f2e 0xa6c32286eb0aee 0x1c36386c904e6) (w 0x1c1c087882f0dce 0x1acc3d48b17099e 0x46408e836f038a 0xbfc33d81e3060a)) (q (w 0x178c1778b368c8b 0xa9c335823d04ba 0x7a417f82d70c8a 0x191617b837f0426) (w 0x1dc458b82bd06d5 0x2cdc52d8b3c8dcf 0x27de1bf85db0ecb 0x238a57ec20915f9))))) (q (q (q (q (w 0x8cc1f683ef04ae 0x7bc57e88ff120a 0x1f3c2d787650bbe 0x1b0441186f90e86) (w 0x1d8432289f70c5e 0x7a42f286e70e0e 0x1acc1bf81c50426 0x8e4581831a8c8b)) (q (w 0x95c472476583d2 0x24740ff83ed07de 0x1f3c2d7876511fe 0x1b0441186f90e86) (w 0x189c31784fb03de 0x176c31b86af0bbe 0xf342ff82130d2e 0x13ec35743ef86fe))) (q (q (w 0xfbc59b8b3d137a 0xde43228349069a 0x17fc300805b0d2e 0xfbe0e283cd0d66) (w 0x8e43b283131665 0xc4e313863703d2 0x2ccc14482df11fd 0x2cba322c92b0c6e)) (q (w 0x19142ed85dd04ba 0x13240f48697045e 0x122456d88488c8b 0x208c37c878907ea) (w 0x223c59a862f0d82 0xac415782a700f6 0x2474322823d11ca 0x16c0f483af06f2)))) (q (q (q (w 0xf3435985ff0c02 0x8f2322c4c907a6 0x177459a82a704ba 0xd344da86c10c5e) (w 0x84c0f483790c8a 0x1acc2ff860100b6 0x632322c4c9079a 0x6c1d3842b085a)) (q (w 0x6362ed85dd006e 0x13ec27a86450626 0x1a5c1bc86af09ee 0xf342ff805b03d2) (w 0xfbc36184c907a6 0x238c30a83f28627 0x1e2c52d8905121a 0x11fc2d787d10df6))) (q (q (w 0xd0414446458cde 0xb7434989bd0c5a 0x1d12106c28b041a 0x9642d7831f863e) (w 0x211c30a807b0912 0xe14482890d11c6 0x1d1615e81c505a2 0x1d9417183410d25)) (q (w 0x27de11c81e90512 0x1a4c56dc2dd1225 0x8343a289f70c5a 0xebc27d84f50c8a) (w 0x180410981e90d2e 0x8cc0e283cd0bfe 0x1c0c3a5420d8472 0xaf43c882590c8b)))))))) (q (q (q (q (q (q (q (w 0x185403d8b2507ee 0xebc482890d11c6 0x1c0c3b54745838a 0xd343c882ff0e07) (w 0x1ec30a88ff07ee 0x1d14471867b041a 0x16c10983af164e 0x24141f783d30c02)) (q (w 0x1acc189890d079a 0xaf43b9836a8e8b 0x13343d387a90df2 0x1c1c3b082ff0cf6) (w 0x8cc47f834d0dce 0x71430082130e8a 0xfd23a2c6b307de 0x2bfa3a5c5af159a))) (q (q (w 0x1ec1fa476b83d2 0x1bec3c58aa3123a 0x1d842d78b3b0fa2 0x1334383847f0cf6) (w 0xa9c3d48b170cde 0x8343b5823d052a 0xebc1bc87450d5e 0x84c0f486970bca)) (q (w 0xf34359860100b6 0x83618983ef038a 0xbd23a2c22f0511 0x296c49285d103de) (w 0x172c30a88e28ed7 0x23fc482890d0466 0x1d843f18aa30ed6 0x1c1c37d86770cf6)))) (q (q (q (w 0x1ea458b8827099a 0x834317866b0d82 0x71418483ef0626 0x1acc09386010426) (w 0x13d40c6420d879a 0x6361bc86af09f6 0x257a184c17d0511 0x9d2189c38f0712)) (q (w 0x18bc36043ef95ba 0x1e2e10283848ed7 0x177c018844f074d 0x27de0ff8ae70bba) (w 0xa0411e83270319 0xb8421586930d7e 0xdc00d83a70986 0x7a41bc85db0bba))) (q (q (w 0xc9c1c2418d80b6 0x2bf656685ae95bb 0xe9c21686db0319 0x176c2ee803703fe) (w 0x45c085418d86f2 0x10e40e2855902b6 0x25a447e807b0c6a 0x208c37c87290db6)) (q (w 0xb8434986b10d82 0xde4104801b0986 0x18bc313805b03d2 0x2184244874a964f) (w 0x23f407881c500f6 0xa9c36d866912d2 0xd456e823d0562 0xdfc22783a70062))))) (q (q (q (q (w 0x6344fb8b270bbe 0x16c0f483af06f2 0x1d2e36d8916831b 0x17fc34b820d031a) (w 0xf4c1e684c9024e 0x27de3a88274831b 0x133a593c67905fd 0x19ec597c6c1163a)) (q (w 0x19c42e54b338cea 0x2cee03d83f6966b 0x2bfa3cbc7970849 0x1b6c4534b3f8662) (w 0x7a41bc8b3e9683 0x2b341f94b4380b6 0xa9c5924b458b5e 0x2b74356823d038a))) (q (q (w 0x19dc2e781ef05ea 0x1e9c3f084cd0ce6 0x1ec1fb87890df2 0x267447e83870c2a) (w 0xebc5a186db12d2 0xf34300805b03d2 0x634106874b07a6 0x5fc2ad418d824e)) (q (w 0x1e22106c6b90b2e 0x72c07b47e19392 0x2d1e4e48742964b 0x2a8a5a4c02f0145) (w 0x1e32391c34d0e46 0x2d2e396878d901a 0xa4a083c10705d1 0x280c2684b4d815e)))) (q (q (q (w 0x2a8c33a8a34969f 0x1c1c5a8c761105e 0x7142d687cd16a7 0x2d5e056819c96ab) (w 0xdaa5acc2d705e5 0x1dc4224b5b8eea 0x26dc2d74b5d80f6 0x26f25b0c15d16bf)) (q (w 0x19d43644b63864e 0x27540ad4b659546 0x2da6511872896cf 0x1b8c0034b6b89a2) (w 0xc9c17746e38dca 0x20343a346e585ba 0x13ba5b6c72d0e8f 0x2c342774b6f93ca))) (q (q (w 0x2c162bd8b04961b 0x1b625b8c11709e1 0x294c3a54b7386be 0x1b0430f8a4696eb) (w 0x10f40f186750696 0xc141b785790aea 0x13342d585af0606 0x1e943e688210ed2)) (q (w 0x1ec43dc87070dfe 0x714258812109de 0x2c2e3168b0a8dff 0x2dde48b86e5125d) (w 0x84c1d786ff0db6 0x133c5b481568dff 0xebc58286fe96f3 0x2dee2cb86d88dff)))))) (q (q (q (q (q (w 0x274c3734b7d8d72 0x1b6c4c3834d1546 0x1dcc56946e7838a 0x1b6c37c82bd130e) (w 0x133c31787a70cde 0x2a14373867b1666 0x1abc29b8403038a 0x84c2d186970662)) (q (w 0x1bfc48484c90c02 0x133a201c127031a 0x71433a867b0f52 0x1be42b98af48f53) (w 0x133c4c387a70db2 0x1b9c33986b10d66 0xabc15381c50f52 0x1a5c4908403047a))) (q (q (w 0x180402d821303d2 0x1b94093818d0dfe 0x49c0c686ff1212 0x7a459f823c8807) (w 0x2a4c59586c08dcf 0x1bec3b087d10b5e 0x56c393872b0e0e 0x1bac4ef8007023a)) (q (w 0x208c13a87510dda 0x7144c088c51272 0x1e9e08e815a8ec3 0x1bb437589df000e) (w 0x1ca413a87510dd7 0x23bc0e287610df2 0x1b9c14a82a7045e 0x43408786e51242)))) (q (q (q (w 0x23144c089090806 0x84c1bc86ff1272 0x634093860100b6 0x100e40d872a831b) (w 0x7a458446e78eea 0x1be625883f08ddb 0xa8c37fcb390c91 0x56a3a8c6c50d92)) (q (w 0xf24543476193ca 0x17fc02d869706f2 0x208e29386ae8f53 0x16c0f48a5b0479) (w 0x1bec41a8a3493bf 0x1acc2bd87b58f6a 0x1ed42784a8587e2 0x2ad23dac6b30af6))) (q (q (w 0x13c442287b10386 0x23f4019857b01e2 0xb845a486d90036 0x48417782f50d16) (w 0xabc153823911ca 0x11d4234847113be 0x1abc28888ef07ba 0x49c3008697075e)) (q (w 0x1ea41bc81e900b6 0x23f24efcb4311f2 0x23bc5298a878db6 0x29644454ab5875e) (w 0x23e41bc83d30976 0x1ab419388e5156a 0x277e5a1821313be 0x2a3c52cc3a50bbd))))) (q (q (q (q (w 0x2a3a55ac2e10036 0x2bd600d8a8f8412 0x2a52584c67b09dd 0x1bec3e885af08fe) (w 0x45c0e2815b0e56 0x29d4541850500f6 0x1a5c1e985110976 0x16c0c681270c02)) (q (w 0x9dc4ef837903d2 0x1bee14187a9054e 0xbbc17a82e115e9 0x277e1758ab48e57) (w 0x13842ecc5d90cdd 0x2a3c00d820f097e 0x1cac35689df05e6 0x2d0c0f485ff0c02))) (q (q (w 0x11a421382a704ee 0x1ea41bc86fb07ba 0x94a37dc05b0506 0x1ec0ad47a9954a) (w 0x1bec372823c93bf 0x1bee02d81e91686 0x192253ac1e9167d 0x20bc5a886c70afa)) (q (w 0x1ba44018b170e0e 0x1acc1a682750e9e 0x84c2f286db12f2 0x6344b988c10c02) (w 0xa541538127038a 0x247c53a81e9047a 0x6341bc805b0dca 0xaf454946e98df6)))) (q (q (q (w 0x1ba40c689068df7 0x1c1e0bd8196831b 0xde41ee85271519 0x2bc0794a7580b6) (w 0x1cce40e87329507 0x29d41e685111581 0x2a3636d892e94eb 0x2a3e2788a130b59)) (q (w 0x3ca549cb4b02b5 0x63c0dd4a9585a2 0x15ec47e418f837a 0x20e43a84ab591de) (w 0x1acc2d587d50fae 0x5ec0854ac18af6 0x1b6c560891695eb 0x71448488ad1222))) (q (q (w 0x116c37481270bca 0xd6436c412787a6 0x244c53a888c9583 0x49e0c681270dd2) (w 0x6361b58a290b5d 0x3ba374c51f0d5d 0x14ac3574a758116 0x2cae29986ae962f)) (q (w 0x65a59cc8310e81 0x4243494b3f82fe 0x7240b74b438316 0x2d0e35f8b429697) (w 0x7245a185591601 0x2d0e19a8b169603 0x2a6a5a8c4bb0a09 0x1a4a54dc37907a6))))))) (q (q (q (q (q (q (w 0x2caa1a1c3450686 0x1f542d74345866a 0x1a4a3eac7d70912 0x6ec08384fd0d9a) (w 0x41e14081370366 0x13f62128a110f89 0x2b453a46cd8b0e 0x29d635d8ac09423)) (q (w 0x5d2069c2b101a5 0x14cc19a8ac1813a 0x2bee57d84ee96ff 0xccc3574307860e) (w 0x6f458081069703 0x1b2416b81170ae6 0x1d8c4198aa3060a 0xac41578af3104a))) (q (q (w 0xd3411e8281052a 0x84c1968aa1066a 0x244c0a7805b03d2 0x245c3598911115a) (w 0x147c5c089050d5e 0x4dc54d41078db6 0x2e044898107120e 0x1a5c2f283cd0a3e)) (q (w 0x2422083c1270bfe 0x84c550833316ea 0x41c093814f075e 0x2a6e582874a8bff) (w 0x2c5c579c907075e 0x242434b81270bfe 0xa9c3954b01820e 0xb7400d823d0406)))) (q (q (q (w 0x2bfc17a82ef05c2 0x414263472b83d2 0x109c234872a820b 0x2e0429983dd0866) (w 0x1a5c08385ff1602 0x49c300805b06f2 0xdac38e8304820f 0x10ce2c785b6824f)) (q (w 0x177c2ffc44f0bb9 0x96458783f68e57 0x264a57fc07b070e 0x2c3e0838b018dbe) (w 0x13825bac02f0831 0x20c43ef4b838976 0x2e1e0e48b7e970b 0xc6a587c6db161d))) (q (q (w 0x1aba5c4c32d026a 0xf2429b4b8b8a22 0x1ec12c4b8d87a6 0x2e462808908971f) (w 0x18ac4a781050d25 0x6e2082c62d086e 0x31c07a494f81a2 0x20be5c2882e9727)) (q (w 0x18225cac81b1069 0xfea5cbc6970b7e 0x2a043f14b999406 0x13042c485009503) (w 0x50c26185069737 0x2ce43d84b9d8d4e 0x270c50784ce973f 0x1ec03a884e9743))))) (q (q (q (q (w 0x2e9650d84ee9747 0x2e9e02c805b0639 0x291a5d4c28d0339 0x17da5d5c6410c86) (w 0x27441fb4bad8cee 0x2ec62df8604975f 0xbc25d9c2130be9 0x13ca5dac175005e)) (q (w 0x1fcc2fb44f38cf6 0xc1c3dc86790fae 0x206c3f1430789de 0x1f8e53085ca8f73) (w 0x1fc2530cb950fdd 0x2ce43f547f1901a 0x2ce61d7860c8fd7 0x1f925cac3491381))) (q (q (w 0x1a5c35747e5901a 0x2ee606382ba976f 0x2eee10983af0c11 0xd1a5dec3af0bed) (w 0xdfc2084bbf82fa 0x2d462868b509783 0xabc18a80570479 0x173c5c287b0862b)) (q (w 0x16ec1da838709de 0x2e1602886088f63 0x2f0e2668b1d0d81 0x1a5e2c68f05d9) (w 0x1a7430246f58dea 0x16fc3518608978f 0x2f2e03c83fa9793 0x6ea5e6c3b5060d)))) (q (q (q (w 0x30c07a4bcf818e 0xd5e1ae835697a3 0x17d21aec20905e1 0x1b744d74bd38b76) (w 0x1dee3be877a97ab 0x6725ebc4ab01ed 0x16ec2fb4bd98066 0x32423e4bdb876a)) (q (w 0x2f7e253841697bb 0x2f86027805301d9 0x176a3f7c81b0fdd 0x180a5f1c635072a) (w 0x12c45d04be58b7e 0x2f9e01884e09743 0x1b1a5f4c13502dd 0xf445ef4beb8d66))) (q (q (w 0xb7409a8a2097bf 0xcc146820e97db 0xae623d82b897df 0xc52069c05301a5) (w 0x79c5f7431583d2 0x90e0f4824297df 0xba211fc1e9047d 0x18b435f42e983d6)) (q (w 0x197e314865e8d7f 0xf6a1f0c37907c1 0xde41ef43db86f2 0x17061be85c087bf) (w 0x131a1eec37907b9 0xddc1d644c786f6 0xe9e1bb83a6875b 0xeaa1d4c3770751)))))) (q (q (q (q (q (w 0x145428443ab86ee 0x8f60f4823c8a13 0x902122c1e90489 0x189c31e424183d2) (w 0x83e0f3820e8c7b 0x842105c1e70415 0x1a6c5b1421183ce 0x2e2e34c8b8a96c7)) (q (w 0x2e0a5f6c32517d9 0x187c3194bf18a26 0x89e0f082268c67 0xb6a114c1e10451) (w 0xdbc1c842db83c6 0xf061b883c08723 0xf0a1e2c3710789 0x77c0f943c386e2))) (q (q (w 0x192e310864a83e7 0x1922323c6210c8d 0x188c2de46498c42 0x7d60ef81f48b7b) (w 0x29e25f9c08914e5 0x1a6c5c44a7991c2 0x28460ea8a109713 0x29125edc60f17b5)) (q (w 0x146c5274a458656 0x1d96352876497eb 0x2eaa57fc61515fd 0xaac1564bab8c42) (w 0x1bc63788006855b 0xaa003c6ef000d 0x1c0401546ef8dfa 0x12e382804a8057)))) (q (q (q (w 0x9d237ec74d04e9 0x1d4c13a47018e9e 0xa963ac82a484eb 0xb6a382c75d05b5) (w 0x1e4c21242db8ebe 0x1d3e3ca84248e9b 0x10923a9c7990849 0x1ef42a344258f36)) (q (w 0x1d763df85468eb3 0x16f22a3c7c30a8d 0x1f742de475f8fb6 0x1e4e408867c8b7b) (w 0x19f23cac8130cf9 0x205433e4799902e 0x12e418804a8cfb 0x1d62152c8310549))) (q (q (w 0x20943ae47599062 0x1e4e41287928ebb 0x1bba388c80d0e21 0x206c3ca46ef901a) (w 0x1cbe3eb872e8f2b 0x1c4a2a3c7d70a8d 0x1df401547138efa 0x1bf640e86fc8057)) (q (w 0x1c023a6c81d0e99 0x207c3a74701903e 0x1c5e40c87168e9f 0x1e0a39cc8190e71) (w 0x20643fc477d9032 0x1c1640c87048f07 0x1a3afc8190ebd 0x201c13a4007900e))))) (q (q (q (q (w 0x1c2e3e4870a84eb 0x1c6a387c7c90e1d 0x1f2439a471b8f92 0x1e6e3e487c68e6b) (w 0x1d4a378c7c90de1 0x1dbc39e47538f92 0x1c263b787088e7b 0x6a386c76f0e19)) (q (w 0xdec00d442f885e 0xdde1bb801a86f7 0x6a3b7c8b70035 0xdb400d47bd929a) (w 0xde61bc801a86db 0x6a1bec37d0035 0x10d400d44298852 0x1efe474801a886b))) (q (q (w 0x6a3e1c9430035 0x24dc00d47c79266 0x1f5e4ab801a8f93 0x6a3edc93b0035) (w 0x251c00d47dd9236 0x201e438801a8ff3 0x6a406c93f0035 0x213400d48119206)) (q (w 0x6e449801a9027 0x10e200cc0190871 0x3c21c48159176 0x5600a8438801f) (w 0x170221cc8d91029 0x7743b745c183da 0x1dbe46b87bc83bb 0xdf21b6c8b906d9)))) (q (q (q (w 0x7942de437d83da 0x1d7e0f2875e8b7b 0x1f0a3dec8ab0f7d 0x22fc3e347bf919e) (w 0x1f1e46187c88f87 0x1f6a3e4c8e10fad 0x22cc3ee47d7918e 0x1f7646987f88fb7)) (q (w 0x20323fcc867100d 0x22bc40848079196 0x20464218812901b 0xc5a00dc8890035) (w 0x183c3d847658eca 0x204e0438bde8f63 0x254a40ac3990831 0x26a400780150032))) (q (q (w 0x129c1ce8418902f 0x206e35286089033 0x1c0c180481d8466 0x7fc17a481f9076) (w 0x20c634582ee904b 0x173c30f8443148d 0xed448748438b9a 0xedc590484d920a)) (q (w 0x21c627684f10972 0x22264ce838712d1 0x137c449c4bf06ed 0x27ac4e148b789ca) (w 0x4e4097880c9173 0x22ee16b8300825f 0x1b02461cbef0339 0x27244eb85cd0ce2))))))))) (q (q (q (q (q (q (q (q (w 0x12d425987c091af 0x23a65b484d28f83 0x2bf41fd490382ba 0x12cc14e8a469237) (w 0x1dd4267825906d6 0x1cb42018a230e8e 0x173a499c15d0e52 0x19dc17a893783de)) (q (w 0x288c4e4893b899a 0x250e2b9850a927f 0x86610c821f07dd 0xbba4a3c1491379) (w 0x464590494d85be 0x1ade2bb86b692af 0x2efa57ec21d17a5 0xbf412c4bdf85be))) (q (q (w 0x77c12a4bf782b6 0x5040854bf983c2 0x5ec1708bfb8986 0x19143988bf697fb) (w 0x4ac003872097ef 0x43c08680450e43 0x1cc40ae815b04b2 0x1bd25ffc64517f2)) (q (w 0x56c087810d023a 0x4340ab4c0182ba 0x19437a4c038232 0x300c6008c0580de) (w 0x302650a85aa980f 0x1d5a605c5770d6e 0xc02606c259042a 0x304608c8c0f85b2)))) (q (q (q (w 0x30166088c051819 0x133a606c5770b55 0x1f3451189f9138e 0x205a609c5ab0f9e) (w 0x19ec1804c158b26 0x96c0f782f2982f 0x1c38c4c1995c6 0x2ee22880ba800f)) (q (w 0x259a38cc21d0bed 0x273260dcbf700f6 0x165440b49cd878e 0x2b407b4c1d8b36) (w 0x308633a82fe983f 0x308e03d838707f5 0x1f22612c21b0605 0x309e4d6800f002a))) (q (q (w 0x30a6056808f01ed 0x255a5e8c08317a1 0xf3444f4957823a 0x51c5194c2b912a) (w 0x30b64fc87269467 0x1c0c4f4c9f913d1 0xa4a617c7d90f9a 0xd41d44c318406)) (q (w 0x30ce0ce84e308a2 0x137a61ac6250d81 0x51c5324c378a1e 0x30e62cd850294cb) (w 0x254a61dc69f0db1 0x205a61ecc2917a2 0x137c4e685610ad2 0x254a61fc4bb0a1e))))) (q (q (q (q (w 0x1b1a620c141028e 0x1332621c2990536 0xce2622c37306de 0x311e17a82f305ba) (w 0xa6414b8c211885 0x174e01385d29893 0x122c3cec74d0f39 0x1a8c1e685009897)) (q (w 0x12ec2878504989b 0x2ee61ad8bb8989f 0x2c52628c02702b9 0x27da629c37106de) (w 0x192436347058e0a 0x315e33c85f698ab 0xa6614c82970609 0x1e4a61ac61f1869))) (q (q (w 0x77c12b4c598b76 0xe345754c5b83c2 0x19343374aeb8c62 0x317e17d880e98bb) (w 0x18c421e8b350d81 0x1e0038114966b 0x2f4a630c0470bed 0x57214bc29b052e)) (q (w 0x31960378c63821e 0x133c269838d0f81 0x12c3934c67988a 0x118c23385f28097) (w 0x31460378c5098d3 0xc02630c04518c1 0x16ec2e54c6b8cf2 0x174e0f885d298db)))) (q (q (q (w 0x1086210841d0915 0x31be35381490641 0x31c631286210d89 0x1934639c3cd0c05) (w 0x31de2dd8c6098eb 0xfe263cc4bb09c5 0x11843624c7b80f6 0x30da63ec57d0b5a)) (q (w 0x16744974c378976 0x320607c800698ff 0x572641c03706ed 0x12241fd4c8580f6) (w 0x1e9e03287a6990f 0x133a644c02504ad 0x1efa07fc10d01fe 0x322e0078019002a))) (q (q (w 0x1b62646c6330d81 0x1bc12d4c8f8c9a 0x1146404c9183e2 0x2fe412c815b02ba) (w 0x1cb43a382589927 0x325e5b6825a992b 0x326634f864d0c15 0x320a461c8c3188d)) (q (w 0x2c843d04c8383ce 0x1d4633848b021a 0x1b023d0cc4500ca 0x1e5c26685450b92) (w 0x3fc0228b210f82 0x1e840ad825b04b2 0x117c6228c65186a 0x1e862be86c881ff)))))) (q (q (q (q (q (w 0xa744fb871f0255 0x2fe43bd836b17ee 0x191412c8045186a 0x1cc40ad815d01f2) (w 0x187c31185ca97f3 0x1384226856e9937 0x327e61483ac993b 0xb44165894d0511)) (q (w 0x328e0a083789943 0x12640da819101e5 0x51c06180150b36 0x32424c80f2994b) (w 0x193c1e9847c994f 0x32a62cd80c90932 0xde2655c1470f7d 0x10fc4e24cad8032))) (q (q (w 0x1ffc3194caf887a 0x202c3244cb18ea6 0x32d600787be9967 0x1b042d7843f148d) (w 0x32de60686b318fa 0x45c2d589b702b5 0x32e628085070ae6 0x291a65dc2bf0ea9)) (q (w 0x181265ec36b069e 0x1f5a65fc6510472 0x260c00c800f002a 0x16b456683fa9983) (w 0x330e0e58c3c959b 0x217c15e84a917fa 0x3e408a4cc58586 0x246c0ad815d18a2)))) (q (q (q (w 0x33144b3807b1846 0x1f4456587d90e62 0x269c2d78cbb0e36 0x33264528cc791b6) (w 0x2fbc07b8be11691 0x2bc31c829297c3 0x3245f08289102e 0xc840dd817d018e)) (q (w 0x5241af81cb036e 0x259c24286cd0a82 0x2374123814f198a 0x1a9c4a889a9134e) (w 0x15cc4d782dd130a 0x11fc161885f057a 0x261466488a508be 0xc225f0c92d1336))) (q (q (w 0x30f40db82d10596 0x1d442f84a90396 0x23745fc8bfd0292 0x1f3c4eb89851352) (w 0x1dec452836b0692 0x33362b98ccb8fb2 0x259c03d8c231925 0x19145658c91199a)) (q (w 0x16bc3ec87d10e62 0x1c043cf4ccd92a2 0xd4a667c0750916 0x9d41b583538eda) (w 0x333c12c87470eee 0x6dc16883088edb 0x26a446e81cb187a 0x142c34686028613))))) (q (q (q (q (w 0x56a61ec3cd0c9a 0x43c086872f0e42 0x1d412c89330e92 0xc24120885f0076) (w 0x25444d388db048e 0x84c49689850292 0x334414a876c99a3 0xd7c1908213187a)) (q (w 0x269c46d8bfd0292 0x11fc2b982dd0d4e 0x25dc4968ccd08be 0x26144b389af187e) (w 0xc2414a87008edb 0x161c5fe81490f8a 0x15cc4c289a711b6 0xdac1a4845f08fe))) (q (q (w 0x121c575885f0ee6 0x30fc4bb876d083a 0x24b44d78ccd130a 0x30c2184c8a512ce) (w 0xa24056863905a2 0x3240be8953102e 0x6ec0db80c3018e 0x5241af81cb0a82)) (q (w 0x269c46e86cd17fa 0x26bc4c289511352 0x24b4666845f0ae6 0x1214244885f114a) (w 0x266c5f08ccd0612 0x12cc08a4309925a 0x5e4095875d0002 0x5743a986b501f2)))) (q (q (q (w 0x2cd403d848102b6 0x22946628cc712ce 0x32ec38d86f30e6a 0x26144a889a711b6) (w 0x275c4e487d90e62 0x266c18485ab0f9e 0x26142ce8cca8003 0x1ec5fc412b8b56)) (q (w 0x275c000812b12ce 0xc242d587d90f9e 0x291a000c92d135e 0x2ba2095c7cf15d6) (w 0x1b044138a2d0f72 0x16bc6258631087a 0x259c62789770256 0x1acc4a889a711b6))) (q (q (w 0x246c1c18a468257 0x1ec24285770afa 0xb0c15f812b148e 0x15cc4a889a711b6) (w 0x962184c5770afa 0x85c3b6c36b154a 0x43c5908a47069e 0x312c03a8933021a)) (q (w 0xd3c09547c58f2e 0x121c575877306d6 0x313c2d789770f8a 0x269c46d89671996) (w 0x15dc2be857312a2 0x24b435381490612 0x1914649412b930a 0x1f641c583870e62))))))) (q (q (q (q (q (q (w 0x2a9603d85af1236 0x32f4574cc190ee9 0x4ac03d8aa5090a 0x15f42bb81490612) (w 0x1a9c4a889a711b6 0x4ae49682dd130a 0x64a184c3651381 0x307405880ef035a)) (q (w 0x217c66584a90396 0x17c03d807512ce 0x27e4452830917f2 0x1f643e787cd13ae) (w 0x24b4000812b0b56 0x2292000c99b130a 0x4ae4c28967198a 0x32945f78b4901ed))) (q (q (w 0x72c4618c470ad2 0x43439486ea8613 0x240c375c93f021e 0x22941848977070e) (w 0x1214366854113ee 0x1ec664847f08be 0xafc42f812b07c6 0x269c46d82bd0586)) (q (w 0xbdc19c89511352 0x2614000814f048e 0x300c378412b9336 0xd2c61f875512ee) (w 0xdac3d38c91114a 0x1f643bd87310c8a 0x230e4a889a711b6 0x1ca460387cb0b0d)))) (q (q (q (w 0x16bc22f86cd15d6 0x7bc64b87a68b0f 0x43408782f51642 0x2d264fb8ccf1266) (w 0x275c2018ae301fd 0xdac3b987751446 0x161c20e8b490696 0x117c4528c3f12ee)) (q (w 0x236c4b388c30b5e 0x26144d78951134e 0x8541a5876c81ff 0xc2665083088b0f) (w 0x25dc1c386eb1265 0x27dc36685410612 0x122442f88a50b0e 0x2a9423f845f090a))) (q (q (w 0x4ac07f83e300f6 0x26a44d388db11ba 0xce44cd898512a2 0x53c123800105ee) (w 0x314450f875c81ff 0x1ad4590817903e2 0x12040ad87530232 0x2294662896700f6)) (q (w 0x32ec4fb8b350e6a 0x269c46d82bf1992 0x1cc43d389c912a2 0x16ac3e789d70fb2) (w 0x230c60d836a8257 0x16ac3ec877b0256 0x26144cd89af01fe 0x174c37740ff8002))))) (q (q (q (q (w 0x10f422081f100de 0x30443d385af1642 0x1c0c39887b9144e 0x20b441388291056) (w 0x27dc52386310d82 0x18c4212412b857e 0x275c57186c1180a 0x1dc43b9877513a6)) (q (w 0x15f42bb812b06d6 0x28d2095c34d0d66 0x1acc09583099812 0x236c00080ff0883) (w 0x64cd8951134e 0xc5407fc6870db1 0x193464c8c3d0c06 0x26bc2ce83cd0d46))) (q (q (w 0x1b0c3704315848e 0x268c2d183150ba7 0x266c30a89670c22 0x1bae3818304862b) (w 0x64c283150001 0x205c24e83930821 0x14042838593009a 0xf3c25d869f139a)) (q (w 0x1bbe25d850a862b 0x17da3dccacf0b5d 0x12cc2664829843e 0x1b9e373815c9187) (w 0x3192499c9f90d95 0x1bc465d4aa58e62 0x27a64e989e8959f 0xfea3f5c7eb04b1)))) (q (q (q (w 0x122459ac72d0f1a 0xe2c1fb4b4982b6 0x173c5a3825697c3 0x95a5fcc5bb043a) (w 0x2d9c1824c05843a 0x1b0454085ca96cf 0x43c4814a81887a 0x2a063188a809833)) (q (w 0x184457e84650bed 0x313260dc21d0b76 0x3d2618c50f0976 0x1e141e040cb8196) (w 0x29c46038c1b0bee 0x16ec3ec87cd0e62 0x68c0784c1b843a 0x1cc43d341a381ee))) (q (q (w 0x306e2d587d91836 0x205a61ec3cd082d 0x261fc491093a 0x11341d44001838a) (w 0x2c623c4df09c2 0x15bc0e580ee989b 0x314621880c90932 0x168c6288a7d001d)) (q (w 0x1384226803512ca 0x16462687c309be 0x12ec28885050a02 0x18c43604a7d8d32) (w 0x13342e286c09927 0x19ec51189d7192f 0x93c1b587230ee6 0x93e359834d04a2)))))) (q (q (q (q (q (w 0x4ac128cc091381 0x16aa127c34d049e 0x1b6c4b44c9988be 0x258c45e824f1943) (w 0x3042652c07b1262 0x2c8460389d593aa 0x2562603c797084a 0x17c0008a7d194a)) (q (w 0x1ec48e895f1746 0xdac6088ace94fb 0x270441d877b0e06 0x16744b48acf869a) (w 0x1b9448e8a7d0ae6 0x22f4032806f0002 0x29f603d893112c6 0x182a5d1c6e51239))) (q (q (w 0x1b9c1b54ca58ca2 0x13841bf83f68dcf 0xebc0ad872d0f1a 0x14442828501022e) (w 0x303265ec6990976 0x121452384b3152e 0x24bc1a7891b0902 0x24a448c88b10db6)) (q (w 0x1d643e64a978c2a 0x15dc2598c0d02f2 0x12143aa8a470e6a 0x240c48d810d0902) (w 0x2662c6150d66 0x1402663c925152e 0x24ec34883af0d5a 0x1ebc3f48ae907ee)))) (q (q (q (w 0xafc5ff836b0f22 0x24644588699198a 0x962664c6151252 0x133457187c1042e) (w 0x2ffc1b587af0eea 0x33142408485057e 0x1854481891b021e 0x332e5b484cc998b)) (q (w 0x331c36d8cc9125d 0x185465e891f167a 0x29f45d186e5124a 0x546414cc78002) (w 0x333600783a89993 0x1384666844d09bd 0x16542cd892b199f 0x3312668c4bb0a22))) (q (q (w 0x24a448c88b1152e 0x334448f8b3d18fe 0x2e8c66386e5124a 0x32f254bca7d0002) (w 0x210a5d1c9690c2a 0x92463e85cf06de 0x19d433c8215049a 0xc1435b836b03c6)) (q (w 0x27245d1834d0602 0x1c9c4fc89d30e52 0x56c20187d10eea 0x1a642888505022e) (w 0x9341b548438976 0x267465e834d060a 0x1c9c4e9884312be 0x45c0ad84030eea))))) (q (q (q (q (w 0x12ec34c85110a0a 0x1c0c3fa48438db6 0x1d4a63fc2ff1747 0x4aa65ec57d0aee) (w 0x30243644cc58c2a 0x25cc4608cc5198f 0x2306359834d126a 0x1e5a2c3c2bf0b0d)) (q (w 0x56a662c57d0aee 0x27564ab8b2113aa 0x25bc36d88c112f1 0x29f4000884312b2) (w 0x27544fb4843952e 0x33465b3811d071e 0x334e1c7838d180d 0x1b040878631180d))) (q (q (w 0x334c3598903136a 0x33566058b67023a 0x335266bc43b180d 0x33664988963117a) (w 0x20ec3988c65159d 0x15f45aa84610d96 0x22f45b3811d19b2 0x25a41a6893112c6)) (q (w 0x43c5674cd98db6 0xd340958acf9826 0x275c5138cb68257 0x1dc43b9877913f2) (w 0x4ac66dc24d06d6 0xd3466c82150436 0x258c49886db12d2 0x43c1f7412b917a)))) (q (q (q (w 0x33661c38903021a 0x336266ec95702b5 0x230c3a94cdf8696 0x32ec240848519c3) (w 0x1d1c3c682591846 0x1854394872d1446 0x1e9c66f4ce3870e 0x1b6c4d54cdf99c6)) (q (w 0x1b6c46f4ce5869a 0x33a636d895499cf 0xd346728ce719be 0x18542c38cd899bf) (w 0x339e66f8b67023a 0x314c3c48a231889 0x1e145e983c499d7 0x29c43c78c0107ee))) (q (q (w 0x1fa43ef87e70e62 0x339c21186211936 0x2d9c08e83870c2a 0x173a211cceb19be) (w 0x79462d8b47968e 0x1c043c04c5b83be 0x308c1fb8481078a 0xbf40ad872d0f1a)) (q (w 0x87430a838718b6 0x336266fc21b042a 0x336630a838718b6 0x1204242810f180d) (w 0x339e605891b1206 0x33b64d68019184d 0x33be3d5878d1629 0x108c10d821519b1)))))))) (q (q (q (q (q (q (q (w 0x33c630a838718b6 0x27241b582490b9d 0x314c3c887890ef6 0x337c678824986ea) (w 0x18541c38c5b0846 0x27e436389aa8847 0x326c67287df0db6 0xe1c21186250c42)) (q (w 0x2672095c12b0c2a 0x314e1a684238db6 0x23344cb895713ed 0xe2460c4cdf9282) (w 0x161c6298b6719be 0x2d542be8c0698a7 0xd341f683130702 0x7d43d4836a87db))) (q (q (w 0x1b8c37887371976 0x47408c8903021e 0x32d23d4c34d16ce 0x1ea25aac999002a) (w 0x302c5b3811d07da 0x314c36d899d069a 0x257c4a088cd132e 0x119449987cc87db)) (q (w 0x33142408ad10b5a 0xc4c1c089d5180e 0x23344cb8ce71816 0xc4e1a6895f1282) (w 0x1b6c4ce834d19b6 0x25041f682150436 0x40958997119a 0x4ae54b8a7d1086)))) (q (q (q (w 0x12ec1f6c51109c1 0x210e2ce89788f53 0x24ce2ca859b199d 0x12ec288859d135a) (w 0x314e1a689d59086 0x26b42388595199d 0x12ec288859d0a0e 0x2d92421c6991086)) (q (w 0x137a5b2c9d313f2 0x2aca65ac4bb0a22 0x45c4218b6596ca 0x42b98c5316ce) (w 0x333e2ce899c9087 0x336e25d85111265 0x144425d89651265 0x337e4fc89c09267))) (q (q (w 0x20ec3654ce58f0e 0x20140ad87310c92 0xf14283877d022e 0x339458a4805875e) (w 0x18545668481100a 0x14443d4893306fe 0x15cc00086990976 0x20144608958900b)) (q (w 0x314c10a821b13aa 0x20160008843043a 0x20144cc8cdb12dd 0x4ac54b8a7d0002) (w 0x210e4e48c9a900b 0x2bfc58a8cbb0f12 0x30043788785078a 0x316c3d38c0318ca))))) (q (q (q (q (w 0x338a460c3870c2a 0x316c46087291086 0x26aa421c3870c2a 0x33744fb48c18b3a) (w 0xe1c30a8c5b19c6 0x210c5fc81f11182 0x185456685870902 0x15cc53f838719d6)) (q (w 0x33642ce89548b0f 0x86c10a8a7f1182 0x16a22c3cccf0b0e 0xd345b24843890a) (w 0x2b3a499c5731183 0x15cc1a689631262 0x92630a824893ab 0x336464d882f18e1))) (q (q (w 0x27541c386150492 0x8540f08573069a 0x120460342498436 0x289c63285ad1086) (w 0xdac3ba87790806 0x25044af8313049a 0x78410d8249132e 0x161c1a68c0b1266)) (q (w 0x2a5c09588050ae6 0x1fac2fb412b94fa 0x92630885bb043a 0x56a189c1491441) (w 0x1b622c3c25916da 0x121c2d7480588e6 0x7ac0f382ec905f 0x142c34686089087)))) (q (q (q (w 0x4ae0e2812a9267 0x27561e383cf1959 0x106253ec4bb1401 0x1ac43604a7f872e) (w 0x2bfe35a86c0952f 0x14025b2c6db0001 0x27525b6c3c70b36 0x313c28385550726)) (q (w 0xb840a0810b09c2 0xbca2aaca7d0976 0xb2c641828905be 0x23c614841905a2) (w 0x12a4459892b0fb6 0x300e04184169803 0x12a46008c07879e 0x29741d684149803))) (q (q (w 0x72c5fe8c00989f 0x4ac28d8849111e 0xdda600c001064e 0x50427083930872) (w 0x29f428085070b2a 0x10e2629c4bb16da 0x6e00d83790ac2 0x5c5fe88a30aa9)) (q (w 0x32d41c9801a8aab 0x2db453e8c5309c2 0x1a6428d85550976 0x1a6428d84bb14ca) (w 0x7a430488d28037 0x103c22083770c22 0x7741b6876f0952 0x1efc3e4881106fa)))))) (q (q (q (q (q (w 0x12a442e800e8aab 0x27a2451c41714ba 0x218439388d3869a 0x228c02f808f02b6) (w 0x141c2b98595022e 0x105a451cb6d0a02 0x8f24f4c4a9011e 0xace30486030566)) (q (w 0x314e220861110b1 0x2184425885b0566 0x1a344f4884110ae 0x155612385551146) (w 0x1f74451c6110881 0x1f240ee836d0ede 0x5fc0c949e98f7e 0x225c0078c5b8396))) (q (q (w 0x316c6134c9b92ea 0xaf41244cad914e 0x252c4d0866f049e 0x18a430e862711aa) (w 0x2d6e2018b5a999f 0x11045b3815b049a 0x1eba66cc34d049e 0x2514622821d0dd6)) (q (w 0x30d410e89b48dd7 0xaf461449b5933e 0x78c44387230396 0x26d466c4cdb83c2) (w 0x141408b834d0dd6 0xdfc667800f0b2a 0x336c0478419072e 0x316c5aa46eb8952)))) (q (q (q (w 0x326c65686eb113a 0x23c20c8397006a 0x216c62946eb8952 0x210442b88611096) (w 0x326a375c6eb136b 0x3c5aa8ced199e 0x23c20c8397006a 0x1bac26089b50952)) (q (w 0xebc1e683c713d2 0x228c61545558aaa 0x22844488887114e 0x5045fe8507113a) (w 0x1a641f185550986 0x155600d83270a36 0x309c375c08314b9 0x524dac01110c2))) (q (q (w 0x1bae4ba88510dd6 0x20c4f4c4a9082d 0x216c1a68ace984f 0xec61388411096) (w 0x15cc2cd89b50dd6 0x51c53285030982 0x155428d8699079e 0x4ac5b28c010036)) (q (w 0x18ac2e045558002 0x1bae04f8c4e8b83 0x212e20b8031081d 0x32da42dc3ad081d) (w 0x20b441d836b069e 0x18445ff8ae90fb2 0x240278c4e936b 0x26d449382b30c12))))) (q (q (q (q (w 0x91c65c86910d1a 0x4095851b0d32 0x22c44948919124a 0x121c3e249b5923e) (w 0x20ec60685af18fa 0x249c3088bff0fb2 0x24bc35989b5079a 0x4ac1f180010db6)) (q (w 0x24a448c892500ea 0x155448f82c31162 0x409583270036 0x234c3b8836a8f8b) (w 0x18443b649b5869a 0x25e44b8834d043a 0x252c45189a0959f 0x2d54007861d11aa))) (q (q (w 0x1a3426082b319da 0x2c03a82471972 0x1bac4258491093a 0x2e06a8247029e) (w 0x306a06acacf12dd 0x255446f89a50c22 0xdac66f87708c3b 0x2672451c34d0dd7)) (q (w 0xb0c06a88a30c3a 0x15cc304861d80ea 0x313c281868d009e 0x2c004814714ca) (w 0x9244d2400b87c6 0x334c26648a3933a 0x9244a2899f11a2 0x250466b8b5491ab)))) (q (q (q (w 0x130446a8997119a 0x45c28284af0986 0x100c0ad87a718ca 0xdac3b987751446) (w 0x228c1a6857d0aee 0xb0c30e80d50ae6 0xebc1e683c700ea 0xf8c34c86db0016)) (q (w 0xc7c12c400b8a36 0x6c00587c481ab 0x409583270aaa 0xc7e10e81268017) (w 0x1db22aac9d30609 0x2894267461d843a 0x27e436347c58b56 0x1a6400586ae9147))) (q (q (w 0x2e000812b0a36 0x140a095c54d0d7d 0xdea466c3cf0296 0x285436248d58986) (w 0x1acc3624acf8b56 0xc4e16e831295d3 0x672005c1c50015 0x31c0794b558162)) (q (w 0x18542204bff8596 0x1b944904c01838a 0x300460dc0010016 0x256c4c08939118a) (w 0x2c5b2898712fa 0x30ae34882f29803 0x67426f8c4f97de 0xdec1e58cc098a7))))))) (q (q (q (q (q (q (w 0x316e46384bf097a 0x33043088a7b12fd 0x316c26f85610882 0x106420b83930736) (w 0x17c03a88530952 0xf8c4c08939118a 0x2b3a62dc1c51132 0x324324847d0ae6)) (q (w 0x330422d8a7b0c9e 0x200c62985690ac2 0x214c38084a90396 0x231412382c3057e) (w 0x1acc44c83e31302 0x29ee4be861112fe 0x171c523821504a5 0x1adc3d086c10c62))) (q (q (w 0x1dd44fc89d715c6 0x29ec1b587710ee6 0x42938c5b0882 0x30044c08939118a) (w 0x7141a6897d0d66 0x1bc2000c00b1836 0x93465d8cd11832 0x9361a681c5057e)) (q (w 0x1e8465b821519a9 0x1de44fc89d7144e 0x9341b587710ee6 0x93c2208119023a) (w 0xd3435981c519b2 0x934000896a849b 0x24e44628b65130e 0x2c4be8c1b1302)))) (q (q (q (w 0x93617082f28003 0x56a127c077190d 0xa5c1b5444187d6 0xe0c31885ca852f) (w 0xb3c164828894f7 0xfca5b2c66f14ea 0xebc1fa4c01878a 0x306e63485ac9833)) (q (w 0xf025b2c64d16c9 0x1eb426643c18092 0xe344e24c538fce 0x316e4eb8a230c62) (w 0x318a634cc990b5d 0x88c17f406b80d6 0x8941814c638696 0x1d544fb86f112ae))) (q (q (w 0x118422e85f2990f 0xbba60dcc1b1933 0x200c3254c9b85ae 0x3d401680f2995b) (w 0x2f0e3188bc2996f 0xef61de82250bed 0x1efa65cc5930a01 0x1a7c63a4cc18282)) (q (w 0xe3c08784d298eb 0x2c3e5878604999f 0x334634a86c30c06 0x1b3e36783410d7d) (w 0x15b62b8842b0ad9 0x15c637e87fd0c65 0x16b2669c399041d 0xf8266ac1c30912))))) (q (q (q (q (w 0x24c0ba4cd788e2 0x4b409987bc99b3 0x337602883de99b7 0x178a5c2c04f1709) (w 0xed45684cdf8c6a 0x339633984ec99c7 0x284e2d58a1309d9 0xc72673c08b02e9)) (q (w 0x21c1bd4ceb820e 0x141423883de99e3 0x33ce34c84c30a0e 0x28ca67ac12d0f79) (w 0x45c0b84cf78ae6 0x1340ba4cf980be 0x4dc0b74cfb82de 0x334e1cd8cd299fb))) (q (q (w 0xe4267fcbc50bbd 0x3da1c8c6e30efe 0x2eb44d8477f815e 0x18dc10285dc975b) (w 0x180c08386049a03 0x26c45078b189a07 0x341e2df85dc9a0b 0x5aa684c3b51609)) (q (w 0x16fc2ed4d0b8116 0x4fc0a287bc9a1b 0x344625d85069a1f 0x1392689c51b11d5) (w 0x340a68ac52719a6 0x17da68bc6970b7e 0xf342074d199436 0x146c3574d1b8a36)))) (q (q (q (w 0x347e2868a509a3b 0x1b1a690c2a70481 0x52c6884d2394c2 0x349e1c384d29a4b) (w 0x34a62ba84b71425 0xbfa695c543099d 0x13ba696c1e103c6 0x16fc3494d2f8242)) (q (w 0x23a647481569a63 0x1412699ca230999 0x7140ab4d35826e 0x34e636f893c9a6f) (w 0x34ee2bd834d13d5 0x34ba69ec63f1a2d 0x137a69fc37306e2 0xe6c2724d418a4a))) (q (q (w 0x351604988189a87 0xbca647c69d191d 0xf243014d478412 0x352e34e86571a93) (w 0x20926a6c0d10375 0x144c4fa4d4f865e 0x1a8c6394d518976 0x2d9634e8b6498e7)) (q (w 0x141a6a9c4891235 0xa3c1054d558d46 0x28ae3518a2a9aaf 0x35661ba83710e31) (w 0x35326adc39909c1 0xf3420a4d4d8b22 0x216e425885a9abb 0x357e28284710a0d)))))) (q (q (q (w 0x358634c85110a09 0xbba548c1cf1521 0x1ab41774d638666 0x73c04b816a9acb) (w 0x137c22684e09acf 0x35ae169826e9ad3 0x356264ecc9d09bd 0x351c0004d598c26)) (q (w 0xccc198886f11ce 0xb0c1b54d6d85de 0x35c61e68a5c9adf 0x28d2557c397155d) (w 0x1b7c4a84d738d66 0x1fcc3c78b149aeb 0x35e62b184e49aef 0x35ee28080590a09))) (w 0x35f60a383d50a05 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,25389877335258875740340228),(5,68916704633190422705152025),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,1121514519011074229),(21,130868728892618215167950853),(37,84929621543246900267909127),(53,10330559504839539302405),(93,887303695062114436),(101,62871780364736985262334088),(105,113260906021007),(106,13023869716791220813832),(127,9408947493957323702462),(130,9076856547839504171159),(131,1121523314164293729),(147,2287643989510319243286),(149,139654822863034),(151,824257698124193924),(187,4686022485557503213606),(198,436893148481191968),(199,8191349768708831756430),(209,7674638251220450508936),(238,80273342496803),(249,160531382312964),(250,160535408844804),(261,810742502202318980),(262,1148538865957093533),(263,1026915284316102788),(264,1026919682362613892),(268,262474420603510581737004613636),(275,10846928735012546469894),(276,10847144907794660253702),(286,819750800968704134),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981128999046),(290,1035927981531652230),(292,31133566412661804285370376),(294,12148048019),(295,99135754568056224505602065),(296,572010485298741280),(307,99517749076105),(314,220459195285538),(331,886461786031288140784453672992),(332,1396146124343336982),(338,124825649438156246720233486),(342,68009752131199995640807559),(345,74357461319984127709347974),(348,131401304367238),(365,222104973107218),(372,837769598330101906),(387,2109625640725028670359478737354774),(388,4686022487209387941920),(393,1148536114828992693),(394,77078171558388901132968071),(395,855785096552431766),(399,31132127499066211769253910),(417,1108009767241474203),(418,1121531560635736217),(425,1801509124409049134),(427,9408893424920318804130),(430,1031425481885761669),(438,80273342496835),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(450,101167352160420),(456,2028429149014349121198275170451460),(467,954875284611965060),(468,1026932878649892996),(469,1026937276696404100),(470,1026937276964839556),(478,108202698242201285713911815),(480,12027664488512367419431),(481,12027736546106405347334),(482,12027736550504854511622),(493,1035945575865450695),(494,963883583378350214),(495,1035941177416278150),(496,1035945575865442438),(502,1121514519011147972),(503,32038969397189678555250692),(504,12618144956902162448454),(513,3449113),(528,1513259508011958288),(529,136904499511396),(530,15053020595190753755202),(532,923326993851793540),(535,932334193106534532),(537,8302025743849005645984),(538,986377388634980484),(540,119860593524899),(544,84627796074365790785314838),(611,981902380739747986),(613,208915397189701),(633,12617996332615759978518),(638,12950091770787864870978),(641,999917878962077846),(644,1013428127551529110),(675,15827855906080488570906),(682,1860020734655774742),(694,123160135106716),(696,4021867644609865564194),(707,257506036793998641153001570312),(734,1837524729771876418),(736,15436906723),(745,16644833407),(748,8781681617762845589669),(767,1031448573240713380),(782,257522660298858163390787092488),(793,200118431940684),(798,130307430383788),(802,3547433),(803,1648386740300070990),(804,1648378493358686254),(805,1648386740299874350),(815,1144045712428351662),(830,1927607717301207090),(859,1720444883154198590),(863,139654822838458),(870,311992929939422362203222278210),(871,16846110911),(881,14351864145614343290884),(882,16711606453),(883,2287612455515962114056),(884,1121531561575383193),(885,572008833883701280),(886,833265998501306502),(887,9076798001594171441302),(888,14942159955973048942596),(889,3318039),(890,15089733908562725355524),(891,945855437886111891),(892,12618144956902162473030),(893,130849199235121),(894,213862125518882),(895,4095654622004349616162),(896,216061148774434),(897,3547447),(898,3910952966046936743954),(899,120957017759891),(900,3350793),(901,3318029),(902,3350797),(903,3318031),(904,3481873),(905,3547409),(907,3252501),(908,108202698242201285109932073),(909,3318037),(910,2629943),(911,3252503),(912,212945636025510543657585917956),(913,4685720720192743718944),(914,3350807),(917,125909249663140),(919,3514649),(920,3547417),(921,3186971),(922,3318043),(924,3252517),(926,3350821),(930,70730683680981960566825122),(931,3481897),(933,16711581822),(934,14352044320389790793794),(935,14499618272979467206722),(936,945824577910286286126261583906),(937,14942340130748496445506),(938,222108462727202),(939,224857241796642),(940,15237560095721782919194),(942,15385134048311459332122),(943,1787985133870800962),(944,1544752266052026376),(946,70730683699002957085638806),(949,25503309946),(950,31434358922440823179313160),(951,80273342496875),(957,3547457),(958,3252551),(959,62870636653085369849487496),(961,3252585),(965,1031425482020004013),(966,3481929),(967,3514697),(969,1878068121400131634),(970,1896082519909613618),(971,14610298737421724516418),(972,1945622115810689074),(973,3318111),(974,12433582936723997425730),(976,14093884496543492988990),(979,10330424401798990340103),(980,136903627808964),(982,3514709),(984,255046176679849925894545375254),(986,4685909891719534927894),(988,31435650338658765257310216),(990,756685010740740136),(991,1026900988382969956),(992,2150145892881844370974053398265860),(993,900800198816596040),(994,3579091735399373209620),(995,954843394345042004),(996,1143994578694602878),(1002,1932097571355099153),(1003,963850593599782998),(1005,819735405523927094),(1006,1035908187637710950),(1008,2924873),(1009,12581165904211053658180),(1010,3481957),(1013,13245230645675735433224),(1015,3449191),(1016,3481959),(1020,684627416702812184),(1026,77078245480477032680317118),(1027,1008886589873487968),(1030,98965845491844),(1031,1860053722890649650),(1032,657604719426961424),(1033,8523409190730717143175),(1034,8449581680390435315848),(1035,136354073264332),(1036,8449622214435878797445),(1037,1040455772025577638),(1038,1040455772025577641),(1039,1724912745834758166),(1041,1121531561441304760),(1042,125906430894249),(1044,108202698242201285109817351),(1047,1585320400316006417),(1048,16845832373),(1057,12349513891),(1061,972891882211819653),(1062,1035937877538299975),(1069,68916741666351189388239046),(1080,8052963392049551181626759792738308),(1092,9371972920119111884869),(1097,7859263343234412232836),(1105,1860056473280561214),(1115,8117540287060575830148),(1116,38386863152510234679238678),(1117,1396214294936739862),(1120,4685909895566818852896),(1121,186923084324932),(1126,8191327264457543311495),(1129,1860056471401062422),(1130,968389929234120836),(1131,1878060425221546020),(1140,3136252754899148914708),(1153,3136252754899148898312),(1165,31435650338658765123092488),(1177,74357461301979076122427542),(1179,13134824931601100324932),(1181,881516073455075027047078862916),(1183,126037305911852930515509316),(1185,9076766473646993752159),(1187,9076766462650938220725),(1190,12550865077),(1191,8191286718315256610970),(1193,136349240836228),(1195,119988322814686348131360772),(1240,12618036868861838114889),(1241,12618036870511105556559),(1242,4685896363326990188566),(1243,2892057),(1244,3579091706258489769992),(1245,101167217877125),(1246,9076653869361651949718),(1247,101167217844357),(1248,210015244501054),(1249,1540282755446382614),(1250,1711554782625964100),(1251,1720444882952806462),(1252,3416421),(1253,28412966809682178847457288),(1254,9408812373322977894601),(1255,3383639),(1256,2810185),(1257,3383607),(1258,579421832775745762476176982148),(1259,3416445),(1260,549498534677430304),(1261,4501460470880117825568),(1262,112713163579546),(1263,10330505466592283009046),(1264,130857387319462),(1265,10330568524683647590420),(1266,2810137),(1267,1396183508611162134),(1268,972888033719361672),(1269,12655038443398636167190),(1270,1540282755446104086),(1271,138003475005653),(1272,186922815889428),(1273,9408839395470833500310),(1274,1148536666665402521),(1275,217710416216098),(1276,3383679),(1277,3137917),(1278,87971467518092),(1279,84122774044758),(1280,972894631594893445),(1281,2793801),(1282,1121531561642467497),(1283,13208364209916567396422),(1284,119309091897416),(1285,119302649348120),(1286,119303454654488),(1287,2810197),(1288,7674552683927042113669),(1289,3579091736498884837398),(1290,3137889),(1291,1724931989905735712),(1292,12416393256),(1293,2941271),(1294,1148519072331514006),(1295,13134550210373355077668),(1296,1148519072331612310),(1297,3416405),(1298,2892117),(1299,3514721),(1300,2892097),(1301,8523368657784919367830),(1302,3449173),(1303,1720444884026638419),(1304,6863004042621361627236),(1305,999917878962102407),(1306,1720444884831944759),(1307,3137857),(1308,7010469897823791005838),(1309,16577396917),(1310,828748653367836808),(1311,119309092462664),(1312,990910679573176521),(1313,136905774579798),(1314,136903694672041),(1315,32039854985043497655320610),(1316,1148549309102653602),(1317,12349513875),(1318,7933005284632488460420),(1319,136903694934200),(1320,120960776331477),(1321,4685909891719534927910),(1322,228704928792608),(1323,972863841443692680),(1324,1031448573777313925),(1325,12349530293),(1326,972890232944377992),(1327,119307279974472),(1328,3137895),(1329,3579051200253008281620),(1330,9076770979996205916295),(1331,1071983718196240553),(1332,7010591510958125162646),(1333,210560637861920),(1334,68010158000122906362953863),(1335,1013428677844189334),(1336,3383655),(1337,8523224521153614774407),(1338,1148553160883421371),(1339,7932928714643804045462),(1340,9371635123209427206198),(1341,13134550210374361784393),(1342,972895731307847813),(1343,7969930301278451204229),(1344,4501473983878291660877),(1345,62870636653085369849487502),(1346,4685909891720340357175),(1347,136900472979496),(1348,9076816019291618558130),(1349,972894631259349149),(1350,136901412503606),(1351,29319919505397767626555414),(1352,972888030699503761),(1353,1481701871268839432),(1354,7674624745369370738828),(1355,25503424620),(1356,136903425769556),(1357,9187289249972436508742),(1358,1121512867863625752),(1359,136899399237656),(1360,136901613240344),(1361,1396185707164614694),(1362,15975263196342934249477),(1363,9371954918370892693659),(1364,628941247698974383220416757902),(1365,1031448573777617060),(1366,9076816018191502762162),(1367,972890232943870085),(1368,6789194545579271790725),(1369,226505905651744),(1370,9371909852130196578344),(1371,188572754493472),(1372,3579091736498885148704),(1373,4685909891720340357152),(1374,210562987049040),(1375,274854729019115366590001463342),(1376,7969898764534040232089),(1377,75264709041972518375981208),(1378,3449175),(1379,3137879),(1380,1724930340168548422),(1381,3449161),(1382,257520848090832965900827885576),(1383,4686022494356415168544),(1384,257520848090832965900962103304),(1385,1441221703438303264),(1386,3449143),(1387,3137847),(1388,38387896201690914952200230),(1389,15772082355),(1390,136901480063140),(1391,1589840495638200382),(1392,76774980719648480066453646),(1393,3449129),(1394,2695479),(1395,9187509997278986576008),(1396,210015244632158),(1397,1878058225996832845),(1398,125909249663172),(1399,9224480046622017282231),(1400,1540282755446382662),(1401,9187433421241846603863),(1402,945853788819996819),(1403,3121495),(1404,3514711),(1405,1400667318371532822),(1406,108202919607636520111366185),(1407,25502253147),(1408,139654687866976),(1409,8633900483645847994530),(1410,572010484829167686),(1411,18924920853),(1412,1540278906014556182),(1413,1148555905367113890),(1414,26297162157928486757777430),(1415,75264709141078651300274302),(1416,257515709381291302889053274120),(1417,9076784491345179459734),(1418,99135643779503741924089881),(1419,1121531561441165465),(1420,1531279404348096585),(1421,193528073035808),(1422,3121493),(1423,8449626689442901827604),(1424,14647012050793696116740),(1425,25692625474663923759349768),(1426,7674638254518985392264),(1427,1396170314471628838),(1428,8191210155471317213334),(1429,1121531560635859097),(1430,10330361346455935041553),(1431,549498533872025620),(1432,9076816018191838306482),(1433,59379332571156),(1434,10367538587771379154952),(1435,1026930678283542597),(1436,9076870067985174544455),(1437,99135754459968184181399577),(1438,8412616117598292582454),(1439,120960977207453),(1440,16711385214),(1441,1121531561441042585),(1442,31435650338658765257605152),(1443,10957834409676634619940),(1444,2109610781212800197153784948989960),(1445,972878685119127702),(1446,8707655931444088512657),(1447,1481731012152557588),(1448,9076811516241478590614),(1449,1860056471401062438),(1450,990904628702060689),(1451,990879889489010821),(1452,12148047923),(1453,154485544845344),(1454,756683907134595081),(1455,154487893917728),(1456,3579028655863706583048),(1457,1121500773102297238),(1458,631420755293017883389604470946),(1459,18740379517029239962648584),(1460,2793753),(1461,1265558230038773780),(1462,9076770979996205965513),(1463,1265559329550417942),(1464,1540314091997552710),(1465,9408965512754617893047),(1466,7969930299079092641925),(1467,139654687866934),(1468,3136315805293932101652),(1469,9408965512754617868478),(1470,1148553160883396798),(1471,1121506819476553881),(1472,1121531561642467481),(1473,118761685950660),(1474,1108012517093875847),(1475,1121506819476529305),(1476,1121500773102272665),(1477,136903627808952),(1478,69823731201487537983512728),(1479,89464347903039054343880729),(1480,74357129233561402807320662),(1481,7674638264415596716168),(1482,210019539738718),(1483,1121523316177813670),(1484,12581147876616525348872),(1485,9076811514592278274246),(1486,972895730301067411),(1487,2810153),(1488,423386199433068564),(1489,2941239),(1490,1616840100485316630),(1491,9076694401758298259591),(1492,990887036851585181),(1493,38387490413869084560605218),(1494,7261949420530040974526888299511846),(1495,12654934849062871531528),(1496,1108016365720871078),(1497,13208620918393929523298),(1498,65288783476258500376731781),(1499,136904701575352),(1500,8781474434586324025489),(1501,1108012517093335079),(1502,13208765030283403345958),(1503,1126004372998078621),(1504,7969930299079226622021),(1505,4501460464282242752580),(1506,124806919266468),(1507,1148548762367180966),(1508,1040457422433992870),(1509,99135754491495030840434705),(1510,2109625640725028683870277619466262),(1511,8191210148874247389329),(1512,7674750854956036792455),(1513,13208364209916567396390),(1514,16644841598),(1515,8301827554674377588872),(1516,990882638469505157),(1517,13208332683068834390054),(1518,8781650092566125265041),(1519,1126004372998103197),(1520,99135754586070623149162501),(1521,125909249663177),(1522,1108016365720871110),(1523,972894631594369157),(1524,972878686864015513),(1525,210015244632126),(1526,140200014946457),(1527,125355601207437),(1528,118211795779737),(1529,8523301086745796616327),(1530,136903627710648),(1531,8782540868951955669640180626825224),(1532,257522661737762751783578664968),(1533,118209446625427),(1534,118209647976595),(1535,936844940499099788),(1536,54504960150234700186573878032471719942),(1537,7969930299079226695815),(1538,89464348038150891455676424),(1539,7969961828125110313095),(1540,210562987048992),(1541,572010485097414688),(1542,1585336894333083680),(1543,1396149973036482579),(1544,1396149973036507155),(1545,38386973864499874327953428),(1546,9408956492909435797708),(1547,1396161518378606614),(1548,12101960372664677203976),(1549,886471457437845056170932953120),(1550,136354408882380),(1551,62870636594536924620849285),(1552,1396183508611162150),(1553,812120101569144593535388164121),(1554,11437229051169969717255),(1555,972888033719361671),(1556,62871559003799854209179781),(1557,14161453220),(1558,3137817),(1559,13023973324872827199510),(1560,1040453574143418569),(1561,68916889244808477934878877),(1562,3113067),(1563,120960709206217),(1564,972895730905170070),(1565,9408965508355497582782),(1566,8523368657784785150088),(1567,136354073288905),(1568,136353871487108),(1569,1720444884831576111),(1570,22817710147),(1571,8412688192243150422148),(1572,14094708658021262041135),(1573,262470492148165809933201719312),(1574,8412688192243150422163),(1575,1026936725665284237),(1576,67708000291657096189018248),(1577,196268530483268),(1578,945896811412547758549509849134),(1579,13208337187766832357414),(1580,15385134053259932745778),(1581,229254953082957),(1582,1148547662855405744),(1583,124826092322162294569361431),(1584,13208337187768711176199),(1585,1396172513025081391),(1586,10330559509787811454981),(1587,6896281739058409687821725311483908),(1588,193520556695584),(1589,1396170314471628822),(1590,13134568226422474448964),(1591,968378385771675814),(1592,210015244607582),(1593,1071983720075550921),(1594,1148544913740849353),(1595,13208337187768912502791),(1596,120960709206212),(1597,99135754491495030974652441),(1598,115465402853049207104331808),(1599,1616826354777866278),(1600,25389877335259975453294596),(1601,108312969494662),(1602,10330505466592283009044),(1603,421967749342159458715783113814593205583876),(1604,89464347758918367367462917),(1605,8634103167071704154212),(1606,1711567977705144396),(1607,1148555359436914878),(1608,89464348029139843910148101),(1609,208915397386317),(1610,10367538570177045381128),(1611,114860497198856779770536018),(1612,13208337187768711651407),(1613,12349513779),(1614,8265123248502197600412),(1615,37887298265750795507885342006801834129),(1616,136902620463176),(1617,7932996257091530309764),(1618,1108012515215138982),(1619,932341890627543180),(1620,127008023109777),(1621,8412683654554367066212),(1622,1765480330611507246),(1623,1711554781082427469),(1624,32947139744651717431099458),(1625,1837529677708247086),(1626,136903963369685),(1627,7674638256168252850309),(1628,77078097784923955066978502),(1629,1819512526862622754),(1630,122408425186410819356295234),(1631,1108012517094252719),(1632,8412683654553561759844),(1633,74961075566961964667256977),(1634,119688342092277903713206338),(1635,4686022487209387999264),(1636,70730204155725630730969234),(1637,154487088627780),(1638,70730573144651400432124101),(1639,1531279404347629573),(1640,1148554810150936802),(1641,7859218307238809895077),(1642,12986944728737324933137),(1643,1035950524204638342),(1644,7969898764533436194949),(1645,756688860172288040),(1646,1035941177416278153),(1647,125907840303268),(1648,1002834194426917858628946395202),(1649,2109625643747786017824911181217800),(1650,1540298698834763798),(1651,7969822190145161535621),(1652,16711139395),(1653,5050929127631403058307235876880481),(1654,1144034165945630846),(1655,103064652693251286741884953),(1656,63778253305456582278062212),(1657,616563660768709041800950734982),(1658,6198795142531518595112),(1659,972895730502000735),(1660,972878684849627145),(1661,972878685320454279),(1662,972895729361354905),(1663,1031432079156879524),(1664,125909249466541),(1665,9187586565073077551201),(1666,31133566520765790011670601),(1667,129757876101284),(1668,4685936918815998386249),(1669,6789122479188201316485),(1670,129757876101316),(1671,824251100920053800),(1672,9076770979996407218326),(1673,9187455948035270967336),(1674,75263749797780331420778661),(1675,1121527164602982497),(1676,12654934865557425012774),(1677,9187518998432739565764),(1678,1121531561575522488),(1679,123709823836373),(1680,1035925232349929606),(1681,1616862093402554430),(1682,74356907868130567932797063),(1683,1531279404348022804),(1684,436899197472735254),(1685,1531276106215890964),(1686,170428463505443),(1687,12617964804669589348377),(1688,9224480049372071608498),(1689,229253879316548),(1690,9076798002144061571225),(1691,1261061223655587860),(1692,16710893635),(1693,12655038445049581330454),(1694,1121523316177100897),(1695,1540278905813262361),(1696,1013430876733325465),(1697,990910679573143685),(1698,8449622214435878936709),(1699,125906229543045),(1700,9076870067985174880457),(1701,1148544913740783817),(1702,8301967182757513920662),(1703,125906229469337),(1704,140202162692249),(1705,31435650307130816536387592),(1706,8523368657784919343254),(1707,1067452079008948356),(1708,13208332667674329276457),(1709,1031443076219551945),(1710,8523368657784315347080),(1711,9076770979996205965462),(1712,9187478466036428849302),(1713,136901345820825),(1714,136903761764530),(1715,828755250437603473),(1716,118761551708365),(1717,828755251309977736),(1718,75262310794079206688604227),(1719,1441185968370745361),(1720,8523368657784583823496),(1721,210015244501047),(1722,1843267),(1723,108504818881517118028062745),(1724,1013428677710028996),(1725,9076798002144061571207),(1726,999917878962151559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752651,get4 s2752651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6425d85111af5 0x23060e288c09aff 0x140c23584c10029 0x146c20b8a5d0a0e) (w 0x360602780570d32 0x177a6c1c1470a15 0x15c2834d85874e 0x33463268cd09b0f)) (q (w 0x362657c88391ae5 0x33a41b983711509 0x56a674c939150b 0x8745294d8b80ee) (w 0x363e2bd8d729b1b 0x36461a480bd0375 0x28ca6c9c3d50a15 0x12842db4d958b1e))) (q (q (w 0x365e099816a8943 0x10426ccc49b0b6d 0x5224dc49b072a 0x137a536c50914da) (w 0x126c5364d9b897e 0x126e043813b079e 0x177a536c4bf1ab5 0x16442db4d9d8b7e)) (q (w 0x1a8c1e6860a9b3f 0x159c0e685b69b43 0x36961a683009b47 0x34fa6bdc4c11af5) (w 0x24d44378c45141e 0x2e5c6c082b29b4f 0xcc4473800b0b7e 0x1a646ba893d1296)))) (q (q (q (w 0x1822005c939079a 0xf3434c82b31b02 0x36a650b86ca9b03 0x356a6d5c5bf1b01) (w 0x35b41b64dad8976 0x22444078bfd05ae 0x31142b987a51466 0x8746d689351182)) (q (w 0x239c4a286b30002 0x21bc198800b12aa 0xdcc5c086af0db6 0x35d449e891906ea) (w 0x240428d869909ce 0x14cc2938da68017 0x35b600589391232 0x369e5c083331475))) (q (q (w 0x20d45628d3f10de 0x1b6c4aa857b1ae6 0x35d449e89011ada 0x2e48c800b1272) (w 0x33a434c8b811201 0x35b66ba893d1232 0x24646b6851f19d1 0x3da674cd75127a)) (q (w 0x24626b6c4a50162 0x2a166ba893d150a 0x57465d871b0229 0x22d43bd873106d6) (w 0xe00280031292 0x35643638d3d1289 0x2c49887f51076 0x1b6c4aa86b3069a))))) (q (q (q (q (w 0x35d449e89010002 0x2464674886f150a 0x200c6ac8c54800b 0x1e943808a7113f2) (w 0xc1b58c45057e 0x71435980050ef6 0x107c36d8955069a 0x35d449e8949116a)) (q (w 0x21bc005893100f6 0x2402001c91919d2 0x2a1449c8b8b0662 0x203a002c00311ce) (w 0x1b6c4aa86b31936 0xdd41b989010662 0x1449a8c450f4a 0x64a001c00311ce))) (q (q (w 0xc4a84005815a 0x2e1cc840e8007 0x140208ac08702d9 0x144c528441f87be) (w 0x22d62608b128e37 0x141248cc32d0d5d 0x355c2ed49318982 0x25424a2c68d0bbe)) (q (w 0x29460018949865a 0x5ba542c23304d9 0x18dc2f14b1383ae 0x31563538320988b) (w 0x176a5b9c6a116e5 0x2c144aa4ce98cc2 0xdc458b89350db6 0x25244a880030d36)))) (q (q (q (w 0x1a9c35749358006 0x29444a8851f0006 0x254469c89351272 0x2526119831c926b) (w 0x2c5a528c03102e1 0xc7269cc69b065a 0x246269ec81d0d1e 0x1a6c48c4d578a3e)) (q (w 0x356633085dc9233 0x5ca6bac1ff05e1 0x75c0b54dad813a 0x36c6146820a9b5f) (w 0xc826d9c6370bb9 0x9b26dac6a106be 0x23c2084db7812a 0x212c22783ac8823))) (q (q (w 0x27b41814db9881e 0x2c2c1ac8bde9b77 0xb44165828917bf 0x14141ec88d49b7b) (w 0x355a46ac6a30a06 0xb241374d578d4e 0x1a9418c4dbf845e 0x370e34b8b2a9b83)) (q (w 0xfda6e2c69d0c05 0x92e5ed83b50496 0x182a577c6a515dd 0x291a6e3c64d0d3a) (w 0x1acc4ec4dc986a2 0x373601b820a9b97 0x17cc2fb829f044d 0x373e2498bdc844f)))))) (q (q (q (q (q (w 0x1fe26e8c6b3159d 0x220400780150032 0x375625f86f69ba7 0x274c09089ed0601) (w 0x130465c4dd7939e 0x4cc52b4cb98d3e 0x376e31d85e09bb3 0x1ec26eec6df1191)) (q (w 0x286c27847b18962 0x284a6efc3b517b6 0x17da6f0c1c50af6 0xb0c3734ba5974a) (w 0x14ac27046e780ea 0x379637288da9bc7 0x173a53ec50f14f9 0xd6c18b4de7870e))) (q (q (w 0x8e45d84de98456 0x28be51784ec9763 0xbc26f5c07502b9 0x8241d34ded8d22) (w 0x12ec2878d5a9bdf 0x37ce3468aaa9be3 0x17f634985fd0a15 0x34b61b5871d1a59)) (q (w 0x1ec1d789e91179 0x210412b85f700be 0x1d9c16187470fe2 0x1b6c46f8aa30e46) (w 0x7940ef81e303c2 0x219436f88c9038a 0x22c419888a90666 0x7720efc6ad1bca)))) (q (q (q (w 0x72c2548bfd1852 0x15cc42088871466 0x1c8c56c82bd0586 0x1b6c46f86b3069a) (w 0x77c30988bd0a36 0x379445881e303c2 0x23240e283311152 0x77619988650dbe)) (q (w 0x2a8c1a68ad70d8d 0x22c40f181e10d66 0x193446f41df9bca 0x234468b863f03be) (w 0x1b7c464800103ba 0xcc419988a910ca 0x113c1d341dd89ce 0x1b64344850a83cb))) (q (q (w 0x7760ee8a4e8e47 0x34b42d786fb0d81 0x77428f8865038a 0x77c31f834d0d66) (w 0x1da4513876313ae 0x22c436d88df1546 0x37740f081e31bca 0x77e1d7894283bb)) (q (w 0x2c5c37dc68505e1 0x1acc2bd86c49083 0x1acc2bd817690cb 0x78c0f086db11be) (w 0x7744628de51162 0xe9a0bbc6df1192 0x7762ee85df0c6a 0x32920f0c4890b5d))))) (q (q (q (q (w 0x45c28541e3845e 0x5de0bb88da910f 0x1814454c47307b9 0x4e4042816a9163) (w 0x22f61cc84e28273 0x2c5a0bbc1771159 0x7142d548ad8d2e 0x23262978ac0918b)) (q (w 0x5bc0b5809d0a69 0xebc23f840e91a3 0x117433983f091b7 0x1a945d848df98fa) (w 0x27a601b83a69287 0x1d7a437c93510dd 0xdd42de475f86ea 0x16f669f886e86eb))) (q (q (w 0x365249ac4bb1ac1 0x14a45364ac18a2a 0x204e297881294db 0x35c25d8c6971a05) (w 0x1a5c6984ca58a36 0x34963538d249a07 0x35d2696c52f1a89 0xccc4204d3f865e)) (q (w 0x4e619481389083 0x126a194c01119e5 0x1854611449b8a3a 0xc5628783149847) (w 0x2fe2373c1c10dcd 0x109c6284bf98c22 0x17f635185fc98a3 0x2960528009014d)))) (q (q (q (w 0x29e30386810c15 0x2bf2303c2e11a7d 0x12fc626460b8c22 0x23ec04d885e95fb) (w 0x23ec0448952989b 0x332600c8cc899e7 0xa8c4fb8bab0ebd 0x20e461a89c10d8a)) (q (w 0x2be44eb87930eba 0x48c07d89c30f66 0x12c417b800305b2 0xa8c4fb475f82ee) (w 0x20e461a89c10d8a 0x13bc3d98af913ae 0x1c5c37183b7024a 0x5dc17b80030e2a))) (q (q (w 0x34fc09081109a7f 0x27041a885709a7f 0x275c41c8c350d82 0x34fc4e187b315f2) (w 0xe241c384b10ebe 0x203a2b8c1770702 0x48c17c86f506ea 0x13b44e083b7076a)) (q (w 0xc4e789f909d6 0x133a17cc17705ee 0xe2417c87a50ae2 0x1bfa17cc4b1070e) (w 0x31c41d883b506a2 0x27e427589c10d8a 0xbe426687a5139e 0x133217cc1770962))))))) (q (q (q (q (q (q (w 0x12c41c383759732 0xe460bb83908ae3 0x1e343f2824b0b9d 0x2c643d287ab14e2) (w 0x36ea125c5bb0962 0x13ba37fc9d3139e 0x1d7e1da84b90236 0x55c407c9e51385)) (q (w 0x2c9e59385f493cb 0x16ec5ccc3b50be5 0x351609081589a7f 0x1a4a645c9991915) (w 0x46c2764d618d42 0x35d61da84ee9ae3 0xffe27183ff09bd 0x6ec0de81c90315))) (q (q (w 0xe461c884cc8317 0x365609182d90605 0x275c51184cb0999 0x133401383ee9b77) (w 0xfbe0bb8a23099e 0x5dc37187150221 0x377e08b8dde9bbb 0x201a6f2c6590db1)) (q (w 0xaea6fac133025a 0x4946ee4df78c7e 0x253a6fcc1210246 0x114094494f86c2) (w 0x140a6fdc30105fe 0x2e6a6fec04d00a2 0x10425cdc6a3079a 0x1e141e144118736)))) (q (q (q (w 0x15fc2c08a469bff 0x1a342714e0182ee 0x1d460bb87509c07 0x8625d5c1771755) (w 0x5dc371421982ee 0x1f060bb87c08dc7 0x2c8237ac1770de9 0x5dc3784b2182ee)) (q (w 0x1d560bb87548de3 0x27da3abc1770ead 0x5dc37e49f782ee 0x1c060bb87008dfb) (w 0x21c213ac17704e9 0x5dc633487182ee 0x1c860bb872098cf 0x1c12523c177148d))) (q (q (w 0x5dc65d470582ee 0x1e0bb80069977 0x255a640c1771901 0x5dc643495782ee) (w 0x5de0bb8dc8990f 0x372644185131309 0x3724288852b10ed 0x25ac28f88749b93)) (q (w 0x1bc439f82289c0b 0x1bc43aa42298bd2 0x38166e48e049c0f 0x19ba32fc65f0cdd) (w 0x5ca704c28f0516 0x220c42f81d5012e 0x15ec6094e0b914a 0x1a5434b89a49c1b))))) (q (q (q (q (w 0x3c00a88069c1f 0x3772708c98f0032 0x270c01380f9008e 0x2b1426784cd09d6) (w 0x219441988351446 0x384e2bd84b110de 0xfca70ac6f50849 0x17d270bc4810762)) (q (w 0x386653883030cf2 0x50c2824e1b8e06 0x67270ec4c30d4e 0x9a20d0c19b0342) (w 0x67270fc26f005e 0x7a43a24e218522 0x4ec6fe816c8e8b 0x9d613a83529c47))) (q (q (w 0x18221a9c3230709 0xe16351823507b2 0x1e5a712c0f91bb9 0x2c0a713c5790aea) (w 0x1a6c18b831b0456 0xd5c36c4b038656 0x38ae1c08e149c53 0x13924a4c6a51291)) (q (w 0xd1a716c39b0a52 0x1772717c6870d1e 0x189c21685db13d2 0x84c306442d8c56) (w 0x27a602883dc8c1b 0x38c6302805b0c05 0x38ce3cb877d0785 0xbe26c1c3d91b05)))) (q (q (q (w 0x1b1a17cc6b30af6 0x1cc40ac4e359756 0x38e65c5842c9c6f 0x1a646bf84bb083d) (w 0x38ee09086fe883f 0x37fa71ec12109e1 0x1d5c6594dff8dea 0xc841d78b709967)) (q (w 0xc0c33d8d2e96e3 0x39065d88e109c7f 0x37362ee8dcd0bb5 0x390e315862704fa) (w 0x4402c80550315 0x15c029818a9c8b 0x15c11e418b8022 0x392636f898e9c8f))) (q (q (w 0x392e31586291762 0x393626680271bf1 0x393e02c805515c1 0x15ec0e281211369) (w 0x39460ea816c936b 0x2172725ce4b1351 0x28c42ee485d85a6 0x189c14382831332)) (q (w 0x305c69742878c56 0x394e36f89a89463 0x26a272ac02503e5 0x41418e4e578db6) (w 0x2172082c69b05ba 0x183c1c3885d849e 0x1dd428d8acb12ca 0x7144da836b1306)))))) (q (q (q (q (q (w 0xd3472589a1057a 0x260c68489649cb3 0x268428f85331cb7 0x10b272ec98f1c96) (w 0x39644c189990a36 0xaf472e8881136a 0x217272cc975131e 0x268430787751596)) (q (w 0x52418b485d9c96 0xe1c42e836b0692 0x259429b8e391332 0x24ac1958975057a) (w 0x26a472b89ad1cb2 0x394c4c781c5029e 0x416082891290bb 0x24ac195885d0a36))) (q (q (w 0x395c4d68e531cb2 0x3974440485d9352 0x26b44d4897510ba 0xc6242ece531cae) (w 0x271c4d84adb95b6 0xdac3b889cf13f2 0xcac34d8adb0692 0x15ec0e289b51256)) (q (w 0x149c4c1888112ca 0x263c42e85110a56 0x392c4d082bd1ca6 0x217672b89ad1352) (w 0x1a644c189b51c91 0x244a729c2bd0d5e 0x29144958e530662 0x26a472b89ad10ba)))) (q (q (q (w 0x1a1417789129ca7 0x394c44083350d5e 0x242ec9a910ba 0xcdc36f898f136a) (w 0x23e417b82bd1102 0x259404c84169ca7 0x26d41d783b51102 0x1a644c7898314a6)) (q (w 0xaf435786df0cda 0x394a529ce4b1342 0xb544898a530666 0x268410e828304fa) (w 0x309a729c8f91c96 0x12ec1bd842d079e 0x263c4da89830986 0x220435586930dbe))) (q (q (w 0x294c01b82eb0666 0x394c2ed85dd1c86 0x189c46c862d043a 0x392c4d082bd0c56) (w 0xa0c13e82d511f2 0xb56193891284fb 0x1a6c357827d1256 0x9f642e827d1256)) (q (w 0x1db246ccb211989 0x25d2529c1c500f6 0x14ac28f85331cb6 0x338a721ce4b1342) (w 0x44894ce38af6 0x1baa71cc9831c72 0x15ec4958adb0692 0xaf43548e39136a))))) (q (q (q (q (w 0x22040e288f90d5a 0x1aa642e827d1c86 0x260c4da81051255 0x220435485270a36) (w 0x9f435682bd1c86 0x1bd43c241059c92 0x41608289a884fb 0x26b2354c3b51759)) (q (w 0xdaa082c1051cae 0x315c17f46eb838a 0x21763818a710f0b 0x96a56dc1370a05) (w 0x33740b64bad80f6 0x16c6c34c578a0e 0x273c53886a899bb 0x361e02d83de8d53))) (q (q (w 0x41412e826305e9 0x184c125425d9226 0x147c71c88808497 0x1b7c3578bf5131e) (w 0xb7434984c709ce 0x18b42648913064e 0x4447c862b086e 0x97411f869b0482)) (q (w 0x26a472581050506 0x9643548740886f 0x38e4309807b0af6 0x84c15e882312ca) (w 0x26b436f898f0d36 0x34e444089a10db6 0xa0c11f843712ea 0x23e44d48e4b020a)))) (q (q (q (w 0x8fc4d482d504ba 0x392c082828304ba 0x18ac31385dc820b 0xa0e34d892a84bb) (w 0x1b2a16ac6990dd1 0xd3469d89ed103e 0x35ca21bc57b0242 0x11fc69c892b157a)) (q (w 0x189c31481050cde 0x26b416a89830af6 0x35cc14146a98db6 0x1f3429989f90d5e) (w 0x2c141da85a712ca 0x2ec44d086a912ea 0x414337847f0c56 0x260c2bd86270c52))) (q (q (w 0xa0e36d89ad05aa 0x392414183331225 0x89c378873e8507 0x29c4090811b044f) (w 0x2a3c033807100f6 0xed43078ce30f9a 0x268423f85ad0b76 0x2ec40e2866f0af6)) (q (w 0x208c4c7898312ca 0x189c31485231716 0x2204082894b0c56 0x38d216ac9ad0506) (w 0x296c49546a99816 0x316c4fc86a9069a 0x11fc2d787cf0f9a 0x2ec40e289a10cde)))))))) (q (q (q (q (q (q (q (w 0x252c31586270c52 0x1acc1418881020a 0x1abc16a8975135a 0x2b3216ace490db6) (w 0x1ec4d0847f0c26 0x2ec40e2866f0af6 0x208c4c7898312ca 0x189c31485231716)) (q (w 0xa0c44081050c56 0x101c33746a9935a 0x23e41bf86a9085a 0xb544cc82870bb6) (w 0x41431586270c52 0x41648986af0db6 0x1ed44f685f115b1 0xd3421b857b1a76))) (q (q (w 0x260c72482878242 0x1a6c34c89a11256 0x26b435981050d2e 0x41614188810db6) (w 0x24ac47c82870001 0xa0c44083270662 0x2ec44d086b3020a 0x1b6c4d6862b0c52)) (q (w 0x230216ac5c31226 0x130c2168c8319ee 0xa1c10e89830976 0xbac49588f90d26) (w 0x220431683270662 0x41435686ab0506 0x18a45d889a10d66 0x18ac2ed86db135a)))) (q (q (q (w 0xb544cc825d0c4e 0x2e62082ce491226 0x2b143f789b10cee 0x9762bd8865106a) (w 0x1332141c57b0b4d 0x1f841f942d58962 0x27b440f44078b96 0x484216cd7313d6)) (q (w 0x2c62313c34d0b97 0x1872314c6c1163a 0x1541ef461d869a 0x18ae1c384d080ab) (w 0x55a316c57b1c79 0x7cc2e746a98232 0x15f432086c48dd3 0x207e0138c808e7f))) (q (q (w 0x7ca440c3af18f5 0xe1c46148c18e76 0x12dc2bf84ea91f3 0x1bf43fe4913876a) (w 0x1e763ce848c9257 0x4fc57a494b88ba 0x173a4b2c4bf05ca 0x16ba4bac1f1071e)) (q (w 0x14542194983890a 0x263e03d83fa8867 0x26664fb821b1641 0x1bd24d0c4b91641) (w 0xf724d6c11b023e 0xfc71f49eb80b2 0x1d524f6c1210082 0x34c0dd4acd869e))))) (q (q (q (q (w 0x338e2588dba963b 0x380267bc07f1bb1 0x17d26ecc6c7053e 0x2440b54e398ce2) (w 0x38fe0928b209c7b 0x390e14e82a30be9 0x287a724c031074d 0x71c6b74a1f870e)) (q (w 0x41608289a89adf 0x26a6032811f02b1 0x26b437a83bf09dd 0x394e1c684cc9c97) (w 0x1604275846515d1 0x1f60e0807c9caf 0x3d423a80c307c1 0xd343634e598826))) (q (q (w 0x39760fa82569cb7 0x109216dc6f105b5 0x15fc2c086b319c6 0x1f6020807c9cbf) (w 0x3852730c4a7081d 0x1822731c3890762 0x7c6444e658476 0x7c012825a9913)) (q (w 0x39a6061805c9ccf 0x39ae32685bf1b89 0x302736c6a10641 0x19d436040c18542) (w 0xe041db8e629cdf 0xce0198db09cc7 0x1812221c4430c65 0x36c634e85bf0c9a)))) (q (q (q (w 0x39c61db806907ed 0xa22607c123181d 0x4143b24289820a 0xd5e08283568ecb) (w 0x52007c105001d 0x41400c4015820a 0x33360828ccc8033 0x27525b2c10516c9)) (q (w 0x41424d49d5820a 0x36060828d808937 0x36f26d5c1051b55 0x4146644dbd820a) (w 0x2c0e0828b029993 0x1d12714c1051c51 0x3c4064105820a 0x39ce0a283168e8b))) (q (q (w 0x1f6a73ac34b0ea9 0x1f7273bc00f0032 0x39e60078019002a 0x2eca73dc35f1b81) (w 0x2c625d9c2690c7e 0x283c6ba4e7d9446 0x33fe0ff8cfe9cff 0x1d1600c80150e89)) (q (w 0x5ba6d9c1fb1b65 0x7ec6224e81822e 0x3a0e34782f2988b 0x643de4e858bbe) (w 0xd841444e87801e 0xb7c52486d89d13 0x75c4644e8b8d16 0x3a361db84ee9193)))))) (q (q (q (q (q (w 0x379634e83611bc9 0x226a746c1251d19 0x20fa747c1c903a2 0x234241fc1c9039e) (w 0x72444548d18392 0x3a4e0ff8d9c9d23 0xa2274ac06102b5 0xd4a74bc2c9059e)) (q (w 0xd54144435383fe 0x26fc53c4e9986b6 0x29e649782dd1292 0x1d7274dc0c71471) (w 0xe3c590475d8d6a 0x3a1e00a8e869d3b 0x207273bc0151ced 0x33d274fc9490d1e))) (q (q (w 0x33d60b78cd919f6 0x3a862bd81510b55 0x39ca751c2331b81 0x3a5c1374e738462) (w 0x365e0428d969d4b 0x38aa08ac52f0229 0x43c37a4e2b8712 0xb8c7524ea7821a)) (q (w 0x8cc74f8949080a 0x3a6459482889293 0x3a7e52d890a9653 0x3a960a2813f12a5) (w 0x296c754c6df1229 0x22c645886089d57 0x3a7a756c52d0d5d 0x35d274fc57b1d56)))) (q (q (q (w 0x1d2c48a4a1b9436 0x3a7c758ca5b1d5f 0x1f3c07c83ee9d3f 0x37442d58a130c86) (w 0x3ace58283bf0962 0x284c0e2813510d5 0x2dfc4354eb5822e 0x213475981bf038a)) (q (w 0x3ace5828901121e 0x3ad475982331a79 0x1a6c2588b05075e 0x289c75089c29a7b) (w 0x34f44854ea195f2 0x296c48a8e9f1d56 0x3a7e29b86ae9a7b 0x383269ecd3d1d61))) (q (q (w 0x19940534e0d838a 0x242c2bd8ba09d57 0x45c52d8d3d1d52 0x2e8652d89150e96) (w 0x242a758c0b30325 0x21345828eb38dbe 0x14da75bc9151d6b 0x72409c4eb98dbe)) (q (w 0x25244f4826e8273 0xadc2398289059e 0xc5c4f0881d0d5e 0x1a6c18e82e30d1e) (w 0x21ac7068eb29293 0xc5c1a48d3d0272 0x4e652d89151742 0x20340fc8db71d69))))) (q (q (q (q (w 0xc741728e990272 0x2e844a483170d36 0x139c52d8915115e 0x4e450e89168273) (w 0x36b209ccba114b6 0x8cc75b41f98a66 0x21ac6f0890a9743 0x12c45d083451d5a)) (q (w 0x2e826d6c9150d36 0xfbc3e74ba194b6 0x15ec70685ab069e 0x242c0e2811b023e) (w 0x2e841a28ead10d6 0x240469e84b11b5a 0x4e452d89150d36 0x223452d89150e96))) (q (q (w 0xc8c48a413994b6 0x4e609c83238656 0x4b409989bf12a5 0x13447468ea69743) (w 0x1da45118e5f15f2 0x9ba69ec4b10ec6 0x4046d6ce9719e6 0x36de46e824702fa)) (q (w 0x115405c809b1ad5 0x36de6db8193032e 0x3786096813312a5 0x36262bd8d891385) (w 0x189c69e8c9b0601 0xe1c5d088831937 0x38361a6811712ce 0x26fc17a81f71b6d)))) (q (q (q (w 0x292c0a64db7839a 0x38344648db700ae 0x2294001892d09ce 0x24b408b8d891322) (w 0x19443024db78272 0x254c17082669c1b 0x3a5e6cb816b0122 0x326a756c55f102d)) (q (w 0x3a5c4418c9b8242 0x7341a68967070e 0x5f40bd8dac9d2f 0xd8a6d6c8dd048e) (w 0x6d40db82b5129a 0x1b0c4df81cd1b5a 0x232444186270ae6 0x3a7426842b5925a))) (q (q (w 0xefc3c98ea705b2 0x134651184b10b76 0x268c11a8a4b12a5 0x2be43cb84ef09a2) (w 0x1d8c3b48aeb1cbe 0x26fc15a8213060a 0x484313857f0b02 0x12c474b88c91106)) (q (w 0x24b41a686b30006 0x4844688882856b 0x132415a89911b12 0x36dc09c892d09ce) (w 0x2f7c14442b5914a 0x1e4e15a8bd489a3 0x714220c4410b5d 0x45c4b38ba11106))))))) (q (q (q (q (q (q (w 0x1ca4258811709de 0xe1c49f87cf0f66 0x110469748c992ce 0x782220c121038a) (w 0x110470588d1838e 0x1ca43d987cf1192 0x259c29a8387127e 0x139c49684b10992)) (q (w 0x346469748c99322 0x13440fb82f4929b 0x8b41374ba191ba 0x254c6798ba10592) (w 0x232412389bf1496 0xad44d781390f26 0x1e4e1118a46856b 0x205a15ac2b51149))) (q (q (w 0x165c40b48c98b22 0x12c473f8b189743 0x33ce1a68bd497bf 0x36b63b18a2313e1) (w 0xad615a88251335 0xad2412c12d0fb5 0x15ec3a84db78dbe 0x16ec49386db14f2)) (q (w 0xbd40f785cf0ce2 0x1e2470b8833056a 0x2c643d587e5127e 0x2cf449181390962) (w 0x36dc2e18139123a 0x365c525880694f3 0x382e17c81fd0392 0x7246cb8a4b0f85)))) (q (q (q (w 0x36dc17a81fd1c16 0x1b6c4c94d9794f2 0x26943288bb09c17 0xbbc16f82890db6) (w 0x1f942e785b90b76 0xe1c7058b190f56 0x7dc65088430962 0xad46cb82f503de)) (q (w 0xbe444d4d979b6e 0x2d0415a4e7f912a 0x29e46db8d971cfe 0x2d066a7892494f3) (w 0x108a6cbc12d0f7d 0x1b7c73fc98905f2 0x177274bcd4f12be 0x3a5c5a041e583ca))) (q (q (w 0x29e609c82b514f2 0xd125a0cb211c4d 0x29e615a8a791476 0x3a5e3f387ad1631) (w 0xe1c25885bb0b9e 0x314e62985ce9d3b 0x2572512ca251631 0x4846c44eb58dbe)) (q (w 0x13246db8e9e9d6f 0x1bec53c82b509ce 0x3a7674e887c9d3f 0x37fa75dcea70849) (w 0xc146978ebd8092 0x1fa43ef8703139e 0x1f46974ebf8242 0x1cbc57c815702b2))))) (q (q (q (q (w 0xe34629407d8242 0x3b0e75384251d83 0x314a71bce370f75 0xe1c25889270b76) (w 0x383c1a68c9a98a7 0x314c74e81210f62 0xe1c34b81ef0006 0x3a7c15a81390d5e)) (q (w 0x13242738db70a6e 0x362465047b194f2 0x2474439895d0242 0x36dc15a81390f62) (w 0x39fc49247b194f2 0x4e46db87b112be 0x3ae435747b1856a 0x13243d881ff0df6))) (q (q (w 0x1ec653c82b509ce 0xc1e1df8225060d 0x20cc6ff838f127d 0x15ec5828d7308ca) (w 0x314e70981250246 0x190c6b983ef1065 0x384c091812518a6 0xc2588d890af6)) (q (w 0x4e443687b107c6 0x36dc53c887910f6 0x29e653c82b5153e 0xfbc629c34f1381) (w 0x1f3408f811b13f2 0x7142d58a130f9e 0x248c2bd83ef8962 0x10140f14c9b8006)))) (q (q (q (w 0x7dc14441e39b7e 0x101617782f505be 0x36fe34b81e3176d 0x397c17887631175) (w 0xc1c7618ea703de 0x15fc2c084b10b76 0x262a45dc1211172 0x232c20288bb1b7e)) (q (w 0x2fcc1e88eaa9177 0x12a45c94bf3846a 0x6fc0e088550136 0x384e2588b790592) (w 0x1bd403e87691821 0x232c709840480fb 0x262445d81211b12 0x326c090834d1b12))) (q (q (w 0xad43d881390006 0x2a3445dca791b6e 0x269264dc139056a 0x7bc7604e138db6) (w 0x15e469482f5148e 0x397e2dd84b11426 0xc1c37888c11d85 0x4342dd8e5f0696)) (q (w 0x284c2bc8d29021e 0x230609081c50962 0x23047098dbf0809 0x326c4218003048e) (w 0x36dc53c88bb1c16 0x108c09c82b50f62 0x3462211c2b51176 0x230672583bf044a)))))) (q (q (q (q (q (w 0x2de268cc3bb151d 0x382c25881c50846 0x48415a8db71176 0x2b9a211ca791936) (w 0x7fc67f8bc50816 0x7fc17886850d5e 0xad621182b50f62 0x2452178c12d1019)) (q (w 0xbe43a544239d66 0x4e447f89150846 0xc123d8c2b5120a 0x4841a686271a7a) (w 0x29e615a8ea89177 0x326e3578695122d 0x22325bfc1d116fd 0x362408b81730392))) (q (q (w 0x1f8e3f184cc99ff 0x242c67f8c9b1229 0x245451f809d16fe 0xf8c15a813911fe) (w 0x36243a547b18f62 0x23fc51fc121122a 0x21ac53c890b0272 0x230215ac2b50f62)) (q (w 0x2f7c4b347b18b76 0x29e644181211183 0x1e9431889f91c69 0x1acc2dd84cd0fc6) (w 0x1c24753807c96ff 0x2dfc1c6838f084a 0x15fc2c08a7907c6 0xd3409083071172)))) (q (q (q (w 0x286400184b11106 0xcc409c892d048e 0x27e46ec407d856a 0x2c643f187a50c62) (w 0x22ec69e83010cf2 0x12c44b383870d66 0x220c090834d1172 0x155611085548e13)) (q (w 0x2b1418280491a5d 0x12641d88350e06 0x1b0414f86311c01 0x27e441583050d8e) (w 0x1ebc3d287ad0e06 0x29a45dc6b3069a 0x34bc33783af04c6 0x1da446b8af90c5e))) (q (q (w 0x8840f983050ec6 0x91c363863f0c92 0x124359834d0242 0x1d4c39e8ea71012) (w 0x133c667838d084a 0xc25888bb099a 0xd3445c857f0b02 0x220c09c892d0242)) (q (w 0xcc44d182471432 0x1f438484a7056a 0x24b41238a190006 0x266c15a83310272) (w 0x12615a83311322 0x26bc03ec6dd1321 0xad4024833104c7 0x2c645078e8c8093))))) (q (q (q (q (w 0x88415246498962 0x1f3452380bf0582 0x11fc25485af10be 0x2fe46e862f16ca) (w 0x235c2e6876318d5 0x259c75f81f3017e 0x1ec432389a30c92 0x1d4c39c8b211012)) (q (w 0x266c0018e27084a 0x4346948d89135e 0x15e42b98b79021e 0x24b409084b11426) (w 0x91c50c8883038a 0x12409c82b50662 0x1d8c63587e2817f 0x2fc5758631071a))) (q (q (w 0x286444181210962 0x266c09c892d048e 0x291a05fc2b50662 0x12c450985791a52) (w 0x1b02152c1c50242 0x1f8c3d686711056 0x1736318838d099a 0xc05f834b0549)) (q (w 0x1242e68139125a 0x286419888831336 0x1262588247056a 0x2fe74680670ec1) (w 0xc02152cb5b02b5 0x3a122e6c70316b2 0x1ebc323c4cd06fe 0x48425881ff0b9a)))) (q (q (q (w 0x192619888830b9b 0x24b4324834d04c5 0x1f3c22046498662 0x1e945118731139e) (w 0x2fc71544418f5e 0x284c2bc8441099a 0x2fe09084b1038a 0x2d644f68c871bfd)) (q (w 0x1cc44e7815b1a5e 0x4843d787a50e06 0x17341a580bf0c8e 0x284c086810f0af2) (w 0x19240e28d2916f2 0x220c09080030962 0x2fe0ff8331125a 0x122220c65d0db1))) (q (q (w 0xad450c8139017e 0x2ebc6974049848e 0x108e0248422817f 0x56a2e6c05f16cd) (w 0x1b6c48a4647966a 0x286451f886a8c93 0x12447f8247056a 0x3ab2024c4230272)) (q (w 0xe542f141398ace 0x167c5d042b58c6a 0x1c261c387e28847 0x2bc23b0c2af1c19) (w 0x16041d88d73158e 0x1f8e6f081728f63 0x105420c846907c1 0x22e631f80a69013))))))))) (q (q (q (q (q (q (q (q (w 0x254a45dc2331291 0xedc70a494982f6 0x283e3d689f093db 0x2c0a51fc72902b1) (w 0x1a042ef4a799d32 0x20960998824958f 0x2be6099812d0f91 0x270c18184631d79)) (q (w 0x2f4a581c4b109de 0x2e9c1bc4b359a46 0x2d962588d0496b7 0x9125bfc1c91c79) (w 0x84c1814ba1854e 0xdfc6998832974f 0x24ae4958632975f 0x104a5e9c35b0641))) (q (q (w 0x5fc0ca4c6b875e 0xefc1dd8e149937 0x22e61d788b899ff 0xa22682c02107ed) (w 0xcac45d4d3d9c1a 0x84c1d78b0c9177 0x2b826dbc6050c06 0x36fe32d847708f6)) (q (w 0x2f2a512ca250b4d 0x22a41594bcb8912 0x2cb60e18b2c9153 0x2e5a6ecc1c31bd5) (w 0x38aa709c3af0426 0x18fc5d84e2b86de 0x38f62bf84249c6b 0x66a72fc64f014d)))) (q (q (q (w 0x14cc475419b833e 0x334144419f90d2 0x3a16043816a9cff 0x177a74ec08712a5) (w 0x182274fc39d0412 0x19643024ea980ae 0x3aae1e480a68cb3 0x196272fc3c91cbd)) (q (w 0x41634e8289020a 0x33b232cc63f159d 0x2e4a756c64d0c9e 0x2dc40b4ebd8596) (w 0x3afe0cb819d02fe 0x352274ec0931d39 0x84c45c4d498c9e 0x3b065d586c49173))) (q (q (w 0x36321acc3591d11 0x32fc1444d8d876a 0x3b0e74c81ba9d13 0x16b23b2ce990ec9) (w 0xcb45f44ec58906 0x3b1e14a8a4697d3 0x56a764c5971d0d 0x8e45e94ecb80ca)) (q (w 0xa241718b8897a7 0x19147334ecd9d32 0x2f4e3528bd29d9f 0x155e0848557098d) (w 0x2bbe1718aef068e 0x2ea768c07f12a5 0x14545cd40bb806a 0x209609a88249737))))) (q (q (q (q (w 0x7e24a7c59f129d 0x1a9465f41f9866a 0x1f061b987c0997f 0x38a26eec86f1bb9) (w 0x144420f4e298d42 0x24ce3518932883f 0x37fa712c86f1c49 0x210c2024dff86e2)) (q (w 0x38ce1b88e32880b 0x3a2a731c3711cc5 0x195c6df4e8b8d0a 0x33fe1b88cfe9b7f) (w 0x65a183c125060d 0x31c43a84ed38392 0xe463e083908ea3 0x34fa2dec5bd1605))) (q (q (w 0xe1c1254b038c1e 0x34fe0f58e8a8497 0x5d26a2c07b1a89 0x1b7c4914e8b83aa) (w 0x3b5e23486029dab 0x3b660e0807702b9 0x27aa464c58b1191 0x21c20b49eb88e6)) (q (w 0x3a645e78b289db7 0x1ebc42e87a4979f 0x3b765d185f690bb 0x6da76fc4b10f89) (w 0x7144314ee182fe 0x253433c8b0c9dc7 0xdc20c494d8242 0x7041524ee5805e)))) (q (q (q (w 0xd8422042a580ea 0xc9452d44418b3e 0x3ba6045816c9dcf 0x2f32775cad70609) (w 0x5ba5e6c21d0c26 0x1fc43c24eed904a 0x1e163dd87b70e06 0xe9a750c57b1d41)) (q (w 0x367a777c3fd088e 0x1a3c18d4d9f891e 0xd243654ef18d02 0x29c347863f0642) (w 0x13b41d781170c12 0x1a944e789f907e2 0x5143e44ef38af6 0x23843268bc69deb))) (q (q (w 0xdf25e3c1e903da 0x3bde00a8019001e 0x370434782e30209 0xbc2082c23306ae) (w 0x185448642f18266 0x12fc57a435791c6 0x3be615f8a469b83 0xc7277dc9b702ad)) (q (w 0x37fa77ec1eb03d2 0x2b43e44eff88ca 0x164406481ba9e03 0x6ec23580f49e07) (w 0x18fc5174f058192 0x1f3405389cf13f2 0x15ec54785ad075e 0x29c4f08b709e0f)))))) (q (q (q (q (q (w 0x271c36283490c7e 0x1a942bd8ef30ce6 0x1baa4e3c9f9139e 0x8cc4e349e18582) (w 0x1bfc45c8a2e938f 0x4844e789f90c5a 0x641bb462d8af6 0xe941cf8439002a)) (q (w 0x641bd84e28dff 0x10e400a800f199a 0xfe41c189ec945f 0xdcc27549ed87f6) (w 0x1046ff4b7186e2 0x3bce0aa83fa999b 0x1a765c11f1d95 0x15ec5594f098436))) (q (q (w 0xdc41b983f09e17 0x12f421c837886e3 0xf441cd8393097e 0x105c20c84df0792) (w 0x7a41bd43738a4e 0x1a3425f8609170a 0x137c27280310802 0xdce34b852706e6)) (q (w 0x3332786c1c11b15 0x333627684ef0af2 0x3c3e39889cf02b6 0xea401a803101dd) (w 0x3be06180ee9e23 0x3c4e223846d0029 0x2eda612c1251849 0x12f426e4f15866a)))) (q (q (q (w 0x6cc55381ba9e2f 0x2cb2553c0c71e0a 0x1cc45964f058242 0x217c03b89669e33) (w 0xc6c1098dde9e37 0x2a4c1fc4ddf8632 0xc0c33b8edc9527 0x2e9c3044303961a)) (q (w 0x253433d8302961b 0x7c41c585ce929b 0x124420b4ba78c2a 0x2536090894c9dbb) (w 0xed44a64f1d843a 0x10e41bd4f1f843a 0x3c8e33d8d749e43 0x274c4e783af1461))) (q (q (w 0x56c1098727014e 0x3c7a518c12116ce 0x12147134f1f8c26 0x3c9e15f836a9e4b) (w 0x1fc4064f298696 0x14a476d4f2b8116 0x3c9e1a78f269db7 0x2b7e2d5834915bd)) (q (w 0x6e2796c2cb0511 0x210c4574f2f8192 0x30a45e887bc9e63 0x1b45fc4bd18396) (w 0x313c0ce4c2983e2 0x1fc0b54c4f9866 0x273c46f85ac9e67 0x11c71948df93f2))))) (q (q (q (q (w 0x1f0a79ac4eb09da 0x48c71f4f378116 0x3ce601f8b209c7f 0x3cee3108b03133d) (w 0x2f6c3a7829f1959 0x2c32656cf3b1606 0x3bd2586c3af09d2 0x7b45554ef5827e)) (q (w 0xed459d4f3d83ce 0x3cfe32186c69677 0x103a106c4bd0419 0xc827a0c41900a2) (w 0x12740074f43828a 0x1c45f04f458922 0x35c625c8d709e8f 0x89e1da875f044d))) (q (q (w 0x2e6250dca1b0bed 0x16c1ee4a6194c2 0xaa5ccc6030c0a 0x8ec7a1402b83e2) (w 0x273c53882269e87 0xb1437e875a9e93 0x1d6e25b8ab8858b 0x33927a5c1210f69)) (q (w 0x15ec09082871a76 0x34ee11b895299cb 0x3d3647e834d11c9 0x18227a7c54f0ad5) (w 0x193c5f24f51879a 0x3d560a48b509ea7 0x24a448886e5134d 0x3d66199888c9eaf)))) (q (q (q (w 0x2cd24ccc2151331 0x8f21a8c3510446 0x2cd6302860300b6 0x3d6e33f8685177d) (w 0x1a4a1b1c2b706c5 0xc827aec1eb03da 0xf1c2804f5f80b6 0x17741468dcc9ec3)) (q (w 0x163428a8f609ec7 0x3874425837a9ec3 0x123c1e38f61119a 0x123e2c686a70a2a) (w 0x39827b0c0450e41 0x64007837713aa 0x14027b2c515002a 0x8c2694f678d1a))) (q (q (w 0x1f64398810f02ba 0x832011c7cf1446 0xf4c6e2420d8ac2 0x50c1bb4f698cae) (w 0x7c0ab4f6b8296 0x35c2d64f6d82b6 0x375c39387cd02b6 0x3ce40ad4f6f8242)) (q (w 0x1cc460883051eda 0x109441787d90e06 0x27dc3ab8f6f0af2 0x484694836b0582) (w 0x20bc01f8e149e73 0xc142bc8f6d02b6 0x375c2018a271822 0x1dc43ba877913a6))))))) (q (q (q (q (q (q (w 0xfe0908d291e72 0x375e25482d101ed 0x55c0ae803d18cd 0xc41354c67999e) (w 0x2f9270ac2010bbe 0x2644824be58d2e 0x4b44084f39908e 0x3cda7b7c0990126)) (q (w 0x33ec7b7884f025a 0x36c279bc17502de 0x296202dce6b00b6 0x312a7b7c209178a) (w 0x1a442804f718582 0xdec2804f738d0a 0xcb452d4f7586f2 0x38d671a8ae89eef))) (q (q (w 0x2b427bccf77120d 0x150c6564f7b8912 0x273c5388a7b1aea 0x1ca4393845f1392) (w 0x17944e5815b1526 0x150e1da860f0b76 0x25b27bec3270d5d 0x111c32f4f7f8dbe)) (q (w 0x4477465f884e 0x238c1ab898e9f03 0x3e0e4838b37120a 0x3e160f481ed0c11) (w 0x3e1e2cc85930e89 0x1812421c3331085 0x210c4064f898cc2 0x5c006801311ba)))) (q (q (q (w 0x1bfc1d4484390ce 0x7a400988b090cf 0x13f42c148b183da 0x17727c5c8f909fb) (w 0xfca7c6c1ed03ce 0xea264ccc990766 0x159c6cc4f8f9ad2 0x11d423d87229b33)) (q (w 0x17e223dc1bb0d3e 0x133a2fcc2250772 0x1b6c3e44723896a 0x3e4e23483de9f23) (w 0x1afc2188553083d 0x7b40f3872a8aa7 0x17d41e085f283db 0xc0438e86ea8783))) (q (q (w 0x1cae2b284e48e3b 0x37aa7cac1491b69 0x1a8c7a84deb8382 0x347e2b28d1e9ea3) (w 0x29ba7cbc149179d 0x381a537c519026e 0x56c7b68c1100ce 0x1bc256ac40315aa)) (q (w 0x64a7ccc10d021e 0xb746b04f9b815e 0x3e7634b82b29ac3 0x18aa7cfc52709b9) (w 0x3e862588d4516d2 0x2ea67108ba90bc1 0x572395c5250e55 0x1c2240fc15b103e))))) (q (q (q (q (w 0xdaa384c6730ce2 0x1c72710ccbb1cea 0xbbc65d8e7505ae 0x1a345d8471d8242) (w 0xdcc26f86631f47 0x1c2436043738a4e 0x21404887d69f4b 0x16ec72182969f4f)) (q (w 0x390e1e4885a852f 0x288c4e48a1f0999 0x3ea651d86ae943f 0x1aba6d3c52b1b4d) (w 0x378a7d5c4df0d06 0x25e27c7c52b1f1e 0x89a6d3c9171b4e 0x29c43c78d2f1e8e))) (q (q (w 0x16ec3ef87e7139e 0xcc47d44227876a 0x15d45388cac8f1f 0x272c24084850e4e) (w 0x183c2f28a9302b6 0x35ac4304a93876a 0x84c549805f00ee 0x255409081c5129a)) (q (w 0x264c48b8331110a 0xed44ce860f0a46 0x149c4b48511130e 0x19c7a44a9392f2) (w 0x3bd453c4f4980e2 0x2a4c77ac92f11c2 0x35ae1988d6a9527 0x29ca7d6cb5f02b5)))) (q (q (q (w 0x8d46b54a738102 0x218452587c90102 0x35ae4d7833103fa 0x35ac24480771f59) (w 0x269477a8121038a 0x25a44c989871526 0x1e3c29385230a22 0x25e40ff81fd03ee)) (q (w 0x26bc6d38885122e 0x2a4e34b88228f1f 0x272a6b5c6611a19 0x260a77ac5790762) (w 0x34a439887530fb2 0x48438e815b1dea 0x1ab417782dd125e 0x148c4c989551356))) (q (q (w 0x25a403d8511130e 0x71444288fd0a4e 0x1c7644285231326 0x1f227d6c3d31ea5) (w 0x1bfc5fe859b1afe 0x175c349854d193a 0x32d425d820909c2 0x23f44c38a430002)) (q (w 0x72c7974faf8b46 0x16ac244857310c2 0x1cc40be87d90b5e 0x1afc64e86cf0dfe) (w 0x1a4c03d854d02b6 0x334c2eb84d912d2 0x25a22ebc5a311fa 0xebc1e58f1d0c26)))))) (q (q (q (q (q (w 0x544d280cf08fa 0x19a433086351762 0x284c2ed87c90ae6 0x12bc34684bf097a) (w 0x48447e85d709c2 0x26947568d168baf 0x56c39389cf1aea 0x12f41cf896900f6)) (q (w 0x137c2728d15095e 0x23f410282090bae 0x3c22ebcfaf0242 0x12245c288610186) (w 0xea432384470cbe 0x26741f1807b0c2a 0x17c20b444786fe 0x33245fc84910796))) (q (q (w 0x25a41b98393134a 0x9dc145828f088e 0xdfc01b87c9041e 0x139434684bf097a) (w 0x267447e81ef09be 0x1244704428f97de 0x229a1b9ccc91d5a 0x17041b984478ac2)) (q (w 0xea413d812b0d26 0xdc22684d9041e 0x1064254886086e7 0x16ba323c05f00ea) (w 0x273c3ec84ef11b6 0x191c0ad87270e62 0x18c477c825a8c8f 0x1ca439688d70e8e)))) (q (q (q (w 0x25a403d861502b6 0x12bc50985790c8e 0x2674147837309c2 0x7bc4aa89ab0bae) (w 0x24bc0908d2911fa 0xa3e1758faf064e 0xa3a1b9cf1f12d1 0x369c38e88850d56)) (q (w 0x26ba147c979122e 0xa3c38e89171f52 0x26bc48b8da70f1e 0x369c44281c512f2) (w 0x3c7c707428f935e 0xa3c58045d79486 0xdc272428f935e 0x137c1cc89448c8f))) (q (q (w 0x27a2108c6470422 0x36fc15986ff116a 0xe642df8165170a 0x8741da830282cb) (w 0x15e42408a8e8607 0x5040a387c88c8f 0x12ec01b83ec8d57 0x152423886fe87db)) (q (w 0x1a8c25d88d50a0e 0x180c23b85008d9f 0x1ec602471d8d46 0x235e75482b28f1f) (w 0x236e2b48561001d 0x1c1a4f4c4bf09c1 0x16244984a438392 0x332628f8b80980b))))) (q (q (q (q (w 0x398268ac5950dfd 0x158426f4da7879a 0x356c34685de9b7f 0x39a2730c5270732) (w 0x30c5548aa7054e 0xcb4295816e954f 0x383c5878be49553 0x24c20c4b0f8b7e)) (q (w 0x137c01888929c1f 0x15943958cfb02ea 0xafc375472b83ae 0xdac1a7874a9127) (w 0x16ac3ec877b13ee 0x3e6465d81c51c4e 0x133c0868b211222 0x3aa64808a230962))) (q (q (w 0x3aa46dd86b30e95 0x242429c84b11d96 0x31942d184c9029e 0x1f64398851b038a) (w 0x32f43aa4ea9922a 0x1f3a797cf271df3 0x4c42834ea99d52 0x109c218856e9f53)) (q (w 0x71479c886a9f5f 0xf1c0074fb1838e 0x11243a249d593aa 0x13c27d9c54908d6) (w 0x4844e78e3b1776 0x35e61cf8d789777 0x2032691cd230c15 0x203271dc13b0262)))) (q (q (q (w 0x1a3425f88d700b2 0x3ede2b08f589f6b 0x3edc3a283c91db9 0x3ed46b48c4709be) (w 0x3c5434b8b1702be 0x27aa7dcc12f0a56 0x16fc7da88d71ab6 0x4bc71d8fb91a2e)) (q (w 0x3c5434b86df1216 0x1e448d412f8a56 0x31444238489038e 0x243448286151216) (w 0xd41cd874511c6 0x35a47db837f074a 0x3c5436f84df09c2 0x2c5c0af852b025e))) (q (q (w 0x112420c49eb8d2e 0x1d141ee83a11c5a 0x12f446b8bb108e6 0x57c4f5868d0976) (w 0x1b7c4858b171232 0x242958f150d2e 0x289c3f3412f825e 0x8746108d228fcf)) (q (w 0x27ae30587f50e06 0x2d7e2448b5f1db1 0x3dd2610c51f1e29 0x348e46a81470282) (w 0x2c9a716c14911fd 0xcda593c7030fde 0x17da71dc1370292 0x35de2dd86131aee)))))))) (q (q (q (q (q (q (q (w 0xfda78ac6a71ea9 0x228c3d24f558772 0x20b470d88209147 0x155e2ab83429c37) (w 0x2c52384c7090c51 0xebc1e68905166e 0x2c9c41a4f75921a 0x2e42593c6c71076)) (q (w 0x172a5c8c5730af6 0x156435f45cb8af6 0x27c22acc3430d26 0x42a7dacd4516d2) (w 0x40c3494fb785ce 0x137c270854d0d9e 0x1b3e2df86a30976 0x34327d6c6a31f59))) (q (q (w 0x3eee37f8fb98c6a 0xf7a77dcefb0b5d 0x20327deccb91af6 0x1a9c2854fbf8282) (w 0x19c5904fc18292 0x11c7124fc380e2 0x133427589c3004e 0x1f3451189cf099e)) (q (w 0x12c42bd85a70f9e 0x39ac02d83dc808f 0x3f1609b893089d7 0x3e4c02c80c30369) (w 0x16d62da890a9f8f 0x31ea01fc1c5007d 0x15844464fc98c26 0x15ec4e189071f97)))) (q (q (q (w 0x1a6428f8fc49f9b 0x144425d85009f8b 0x207c4c74fcf8d32 0x23fa40fc07b1d96) (w 0x1a5434d89171b1e 0xd5c31b8d0c931f 0x22bc4808765103e 0x3f223b2c8e311fe)) (q (w 0x45c3b2890f109a 0x1f6439888e313be 0x7142d787d11596 0x110c3604765920a) (w 0x1bc433885bb0ffe 0xfcc03380711e92 0x2b2c3e789d70f72 0x1f344e7875f0fa2))) (q (q (w 0xdf2338c1c50b5e 0x178c739813f0402 0x19a474c8a790bb6 0x19c4307890d188a) (w 0x22bc480890f109a 0x1d94123890511fe 0x139c29b84c909b6 0x16d435685a3029e)) (q (w 0x1d2a338c47f122a 0x136c3b28671138e 0x139c2d185370992 0x16bc3e6814f11fe) (w 0x1ab42da81c508fe 0xa2c0824671922a 0x8cc542891704de 0x186a082c8af138e))))) (q (q (q (q (w 0x392c21287fb18b6 0x124082890f1366 0x133c4718027021a 0x12c47548541099a) (w 0x149c2068a090ad6 0x2404356867107c6 0x23fc2d184491222 0x1f344e787cf1446)) (q (w 0x16d40e2847f0b5e 0x2f40de4105922a 0x153c08b834901ba 0x3f346b782c300ea) (w 0x124448b88470e8a 0x1dec7d986db0952 0x1f344e787d90e26 0x23fc0828a4511c6))) (q (q (w 0x71423f85af0892 0x3eba145c9150b6a 0x6da0c7c46f031e 0x12b42a781bd01c6) (w 0x27041a4818f0e8a 0x45c36d89170af6 0x168c2248fb313be 0x1f344fc87d90e62)) (q (w 0x16d40e2847f0b5e 0x2452071c905122a 0xa2c07188e3148a 0x241a071c8ff020a) (w 0x1b6c48b8d39008e 0x11fc47f80e310d6 0x363a023c9150b6a 0x11fc3a5857b157a)))) (q (q (q (w 0x11e02389150b6a 0x10c42348fcf0ad5 0x1469140e38892 0x35ec28083df0396) (w 0x41634c88af0d5a 0x396c56a829b06d5 0x52443588ff069a 0x244448081171f8a)) (q (w 0x1f643bd87d10d66 0x63e2d787cd13f2 0x345c083826f1f05 0x72c0da8fc701c2) (w 0x1f4456586630cda 0x153c256856d020a 0x141428f886b0a16 0x245c7e585af031e))) (q (q (w 0x152c23f89050db6 0x16d42d180e30e8a 0x245434c84491f66 0x21aa070c0471212) (w 0x36ea082c1c51f8a 0xc045d5828b8cf6 0x1036359834d1cb6 0x27e43d489070e96)) (q (w 0x1f643e787cd0e06 0x150423f89010b5e 0xf34487811707fa 0x52447f854b0a02) (w 0x414070851b1262 0x242407187450d32 0x24542da85a3008e 0x1d12023c4491f66)))))) (q (q (q (q (q (w 0x1d12070c5950b36 0x38e45789d51dba 0x33c21fec9e71cb5 0x524498446f8126) (w 0x140c5198fbe895b 0xe0426645b58ae6 0x19b603f80ee8c37 0x169a338c1cb1f2d)) (q (w 0x307a3b2c57d0902 0x1f0426647fb811a 0x38ac266481f821e 0x279e1ec8d549367) (w 0x1a9c17281430639 0x26c44d08796950b 0x3824d0c57b0c82 0x10044334abd9ad2))) (q (q (w 0x32d43d48d690a92 0x24d45f385071abe 0x144c25d89150d32 0x1e4c2fb4867826e) (w 0x1f344e48a7114f6 0x1e4e2dd860f0f9e 0x219c09b8a571119 0x12ec55e48678a26)) (q (w 0x173c58a81f2957b 0x27dc4e48acb0e72 0x16ac32187cf0fa2 0x16ec0e286b3159e) (w 0x211c3c981e095ab 0x15dc0a48c5111fe 0x74018803515aa 0x275422d8905188e)))) (q (q (q (w 0x22bc48889010e8a 0x21ac36f890b038a 0x35a41d7890d10ce 0x12ec26f84e106fe) (w 0xe6c081880c83c3 0x10c42a6841f0d26 0x12ec27084df03c2 0x3f3c2e0890f0d32)) (q (w 0x78655e89351afe 0x137c2b08b6d0e89 0x183c482888d1ad2 0x1a6425d890d03c2) (w 0x328c49a41e1921e 0x3844578fcf1afe 0x12ec6b484e1074a 0x51c4f341e183c2))) (q (q (w 0x3f2c3a2454d8976 0x137c0708fcf07a6 0x78625d81e11ad2 0x2fea3c9c1471f7d) (w 0x72c4464187830e 0x2b560e985b6957b 0x1b2457482a3148d 0x14407742a38d66)) (q (w 0x7860f0891497f7 0x362a64dc5611935 0x30447844ca38386 0x144448a4cf1860a) (w 0xe9463c41e183c2 0x35ee0ec85b69aab 0x1fee16981cb0ff5 0x1d2a524ca491c51))))) (q (q (q (q (w 0x35ba6c5c91503c2 0x13e436c4e29869a 0x11441d344f989ee 0x15ec46f4e73806a) (w 0x32b62f28cac91bf 0x2ec4754c68f05dd 0x31dc4d04edd8662 0x26c4278838b096e)) (q (w 0x2b143f78a7b0b9e 0x15ec41988351392 0x183c12e83b50b76 0x26841c58d0498ef) (w 0x13c453d8045096e 0x183c5ed89b11606 0x27242bd83b518ee 0x1fbc5658ac51066))) (q (q (w 0x282a4d0c5bb106a 0x2b142f886f98df2 0x3e417d82da9363 0x133c3ca802505b7) (w 0x17cc25889c3077e 0x15ec359886f1416 0x1fbc56288331446 0x1be217dc8351362)) (q (w 0xe3c16d45eb8bd6 0xefc2e784cf0f2a 0x17cc17d84b11386 0x21bc4d885eb1416) (w 0x2724511857b0d66 0x20d43f78ac51066 0xe3c6ee42db8b76 0xefc26784cd01f2)))) (q (q (q (w 0x282c2fb84b11386 0x1fbc56288331446 0x325a07cc5bb106a 0xb6c07c8a0b0962) (w 0x275c511857b0d66 0x3cec4d040f99066 0x1fbc43785e501f2 0x11c440240f9906a)) (q (w 0xf4473242db87ba 0x131454442fb8d4a 0x1be62628aac8bd7 0xb74177830f0ded) (w 0x250c15b83208f2b 0xf72402c6a50472 0x11cc4a1c01917c6 0x130c00885bf1036))) (q (q (w 0xc2c17749b1898a 0x16fc577430b85ba 0x2a2626184bf0d12 0x2a2418589b10c09) (w 0x250a185c5bf0d4a 0x181419084730286 0xd0435e80111036 0x16fc16e830b0d26)) (q (w 0xc2c1a187950d4a 0xa22185c5bf0d4a 0x5c2df82391a02 0x81417947958616) (w 0xc2c3ca8d3d1287 0xb742df86a5002e 0x1e560e28dd08617 0x7a411d8d4706f1))))))) (q (q (q (q (q (q (w 0x16fc35286050c06 0x250a4d8c30b05ba 0xe9c674494385ba 0xd0434984c70856) (w 0x8ec40d80590642 0xb742df86a505f6 0x33a217dc9b10616 0xc2c2df82fb06ee)) (q (w 0xbee4a182891362 0x16fc17d82091ab1 0x3a7c1ee42fb9362 0x201440d805906f2) (w 0x16fc17d82390cb6 0xbee4d8830b05ba 0x26c417d81e71ab1 0x3cf445842fb8b7e))) (q (q (w 0x1bfc57680148cb7 0xc841a08693097a 0xb7430083dd00b2 0x16fc65f8d010512) (w 0x193c35282fb0cb6 0x177c52c83768c03 0x20146418ce8900b 0x16fc30086090476)) (q (w 0x1a9417d865b0616 0xde410488048c03 0x16fc30286030476 0x1a9417d865b0616) (w 0x18041cc8ce88477 0x8ee2df82fb0476 0xde42ed86610c05 0xc2c40282091906)))) (q (q (q (w 0x3e3217dc6a50b7e 0x16fc17d81e91f12 0xf6473242fb8d4a 0x193c00746018d4a) (w 0x2cc467483770746 0x3e1411c89430512 0xb7435286090c06 0x16fc11d86010616)) (q (w 0x3c5988e888cb7 0xde410485df0746 0xc2c16e86a51286 0x196c1e985bf0c02) (w 0x7b46c2430b8476 0xf34185800d03ce 0x8ec30082fb0cb6 0x1a947a1423b8b7e))) (q (q (w 0xc2e1028dda85f7 0x343232dc6ff0bb5 0x1d72352c45708a2 0xb7419d475d8966) (w 0x105219dc321062e 0x1682402c37906ee 0x3cda40dc4270856 0x4cc79949439416)) (q (w 0x2a2633d8e8c9363 0x2ab64ab829513ed 0x205a40fc81f09a5 0xc12577c55d0ac6) (w 0x12c40908afb95f6 0x2f6e158823c9607 0x332263bc17d0371 0x17945874c978d32))))) (q (q (q (q (w 0x33262c78f14961f 0x61a674c5951f89 0x7545ab418785ce 0x74e0e98f029a0b) (w 0x3ea2005c5270015 0x14546d34d3d8986 0x11ee2cf847a9a8f 0x1c72108c5270421)) (q (w 0x1a8c691471d87a6 0x2cee3098b3a9a47 0x2f3a659c6211965 0x10e47b24bcf8396) (w 0x197e227865e8873 0x191a6c2c4271c85 0x184c3c746478762 0x287e1c38a1e8f1f))) (q (q (w 0xa92438cb7110e1 0x9cc7b842a58586 0xc0e309830284e7 0x250a5afc1c316bd) (w 0x357c62b4943829e 0x315e03d8f4896e3 0xa8a139c273148d 0xcc0ce42a398e2)) (q (w 0x369e1ca8fb88067 0x168c2978e8f0b6d 0x3c1bc8e6a9bb7 0x390e6768019002a) (w 0x19bc30282a71669 0x2c2c15386049ccb 0x11f2744c69d0d0e 0x7fc0f24f03892a)))) (q (q (q (w 0x10e20f2c5bf1d26 0x351c7d68b9b072a 0x1a641988d1c8873 0x275c3598c8c9737) (w 0x4747534d1d9066 0x3f0c6a3c15d02b6 0x3c262be8cc5084a 0x19c37a8ea70d51)) (q (w 0x1162354cd4700e2 0x284a05bc0b70c72 0x393222cc1c50242 0x1f1450987cf1446) (w 0x177a6a3c4b10b56 0x3c7c4ae4f15873a 0x3674730897b1316 0x398610483a50f52))) (q (q (w 0x2bb400a83d71ea5 0x3992799c6970b7e 0x180c10481ff1dde 0x343468385bf0d46) (w 0x3cee1988bb69ddf 0x338c037810f147d 0x291a51fce331bfe 0x28fc69787b319c6)) (q (w 0x15fc10a821d0436 0xd3431383050b02 0x388251fc1210962 0x1dec76589e31f32) (w 0x43c0ac49e38e62 0xb644cc406f80de 0x3d0e180830502b3 0x3d2617b8003069a)))))) (q (q (q (q (w 0x3bc45348db30511 0x77670a81dc94d3 0xb8e18d82e314d1 0x3d52534c1c91dc1) (w 0x32643cb87c11f86 0x18aa64cc4b3096a 0x20dc1fe462b8962 0xd343fa87f10e06)) (q (w 0x20de71583f687fb 0x216a6d9c09302d9 0x161a70ac40f089a 0x2cea770c0750382) (w 0x156a5a7c4b1169e 0x2e222adc17f0abe 0x1f6446f4b8985ca 0x375a46fc7270e62))) (q (q (w 0x2a943d74dd7815e 0xf741594aa5935a 0x3d963308d069eab 0x4346664f719a2e) (w 0x1bc69b815b13be 0x3e0e0e281210962 0x4961df81251749 0x2ed25d2c2c30ed9)) (q (w 0x235a5dacbe70d22 0x1a8c2ca850b1f82 0x15746a04be78982 0x5ec64e4d41897a) (w 0x62625f86f70312 0x26c27c2c59f154d 0x199c63949b1839e 0x12cc25a8e2a8ccf)))) (q (q (q (w 0x29da639c4d3099e 0xfac5314a7785ba 0xae054802a94c7 0x3aea054c6df1309) (w 0x3e262dd83b914f6 0x37ea7cbc2c30b0d 0x12d421281770e4a 0x246a0bbc67b0966)) (q (w 0x12241c380790c2a 0x25f4000887714be 0x2ac06c4725838e 0x1ec4dc40438086) (w 0x1940258eca8157 0x12e0878ea7135a 0x12c2678aa516f1 0x32ec375829d0542))) (q (w 0x7142128753148e 0x12e2ba85790962 0x3662d5857b1d5d 0xa860e28a230f9e) (w 0x1f3c67186b31d5d 0xa84266843d0b5e 0x241c48484b1038a 0x543))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,1491011),(2,720662262378012805),(3,3099350253504691224580),(5,9187509990133973196998),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1121514519011074229),(17,1589817399853654021),(21,71949901207719210303753521090372108293),(25,8117378132735180406941),(31,262472607989657013525521047569),(33,45199187730642312588311448102866313220),(35,14832771252),(36,761166618121920597),(37,435579043897374349827384591754100423860249),(42,1035941177416278159),(45,140203236565127),(53,10330559504839539302405),(55,10330559509787341668357),(62,17114792032),(82,900812294652559497),(83,130857387475110),(84,15101247574),(85,29319919442325929816432660),(91,8117504253867792375965),(93,108313439338637),(95,2109586025132282222282367259844616),(96,1216014784571498502),(101,62871780364736985262334088),(105,113260906021007),(106,13023869716791220813832),(108,1585366031391186976),(112,122609976574132),(113,65894427130823216108830856),(119,7674566190327542120583),(124,948327659004252305221149712408),(127,9408947493957323702462),(130,75263823611785921140891681),(131,1121523314164293729),(138,8301940144665598804103),(146,257522661627167870578587910151),(147,2287643989510319243286),(149,139654822863034),(151,9187518997331348496535),(156,1117016417478754461),(172,32038969437731422594195460),(178,22473252927472817344701447670285556295438399881353),(187,421971238626545149600637189147828372824088),(195,14429937811),(196,8265114239651527442579),(197,67103426624814251550908551),(198,436893148481191968),(199,338958127972517812848836097389676078899232),(205,990880439244873868),(207,9187455922190305001496),(208,122610311733388),(209,7674638251220450508936),(233,1013423728363749521),(238,567044850123832696398859780260),(239,9076766473643772076103),(240,118211795648639),(241,74357461279453380464730281),(242,69823915646403678127333508),(246,15369609379),(249,160531382312964),(250,160535408844804),(252,9187383865151929393302),(261,810742502202318980),(262,140202431127709),(263,1026915284316102788),(264,75263749797780331957649573),(268,32040334546326975309561860),(275,485940502016383609093266560831777438638086),(276,2251607453362558651177463149805572),(285,127008962437301),(286,819750800968704134),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981128999046),(290,1035927981531652230),(292,31133566412661804285370376),(293,3800484190580992712745),(294,12148048019),(295,99135754568056224505602065),(296,572010485298741280),(302,38387453524891685003911241),(305,16644030560),(307,99517749076105),(313,262470492148165809933201719345),(314,567511831393255470),(318,1472713363241877508),(321,1585336894333050960),(323,38387896242242555199545369),(324,102266259734690),(325,1878068120527675443),(327,139649050722388),(331,108210667240147478122979360),(332,1396146124343336982),(336,7896161325631247327257),(337,115457101669579656641740866),(338,279245718563242001),(342,68009752131199995640807559),(345,74357461319984127709347974),(346,125907840344228),(348,131401304367238),(354,477408501623488528),(362,186922815889476),(365,631424986976031819071848169606),(369,609135717342171543728343498902),(372,837769598330101906),(376,98966315393156),(380,4685909891720541708343),(381,1040435979809603719),(385,31133049917338539434254358),(387,31435871731117794429165575),(388,4686022487209387941920),(389,8449626711987857039533),(393,1148536114828992693),(394,9408956488511255027847),(395,855785096552431766),(399,31132127499066211769253910),(401,12416639145),(404,75264118746180302954217619),(413,614092615434041915155766509718),(417,1108009767241474203),(418,1121531560635736217),(424,314473646274736963223181254703),(425,125906363785385),(427,1026919682362122313),(428,140200551743650),(430,1031425481885761669),(433,1144045709810942134),(438,80273342496835),(440,1540300898059345987),(441,628933990896997336276363714585),(442,31435207625812043975131144),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(450,1040455773166313607),(456,462801633311871894194208710472142482882564),(467,954875284611965060),(468,1026932878649892996),(469,1026937276696404100),(470,1026937276964839556),(478,108202698242201285713911815),(480,7261909808262209505806627541467208),(481,12027736546106405347334),(482,12027736550504854511622),(493,1035945575865450695),(494,963883583378350214),(495,1035941177416278150),(496,1035945575865442438),(502,1121514519010779269),(503,314468810091798113996593709081),(504,12618144956902162448454),(510,1616862092596797462),(511,990909030104375495),(513,3449113),(514,101167217885353),(515,267426484283635819374929559620),(518,69293757928318546365356075665162952726),(520,65289853509024612403519621),(527,75264118773201901591314632),(528,1513259508011958288),(529,140204377366732),(530,15053020595190753755202),(532,923326993851793540),(534,4685896380920115945494),(535,932334193106534532),(537,8302025743298780012704),(538,986377388634980484),(539,4685968444013389733913),(540,1040457423105220809),(544,1148555360443424943),(545,200118431940677),(547,1144035816085561470),(556,3579091736498885025817),(567,7785431311701242953865),(573,9408807865323961450646),(583,8302003220902126739618),(589,8449622213886123122823),(592,8302034753247350726816),(598,9076798003793396162743),(611,981902380739747986),(613,208915397189701),(616,9408654724793481052317),(629,9408879935014238273736),(633,12617996332615759978518),(636,77078245444445487419154622),(638,262472306053458114634320543810),(641,999917878962077846),(644,1013428127551529110),(673,20937430271891785886033951411335774216),(675,15827855906080488570906),(678,1040450275608535175),(681,628949409239668492462915649722),(682,15237289858300710666247),(683,9076816015442857910427),(684,9372053999211693621403),(685,9224385468831423414429),(694,123160135106716),(696,31435797944143150066507784),(707,257506036793998641153001570312),(730,65289927264474059374624863),(734,465557787601701690339607770583649765965828),(736,15436906723),(741,4685909891718998056985),(742,41407996965785061592080406),(745,16644833407),(747,75264745530076767558377497),(748,8781681617762845589669),(757,9076816019291618295955),(764,108202919607636518232317959),(766,619042261483807790925434208406),(767,1031448573240713380),(768,1040455773166428295),(771,1031423831812808851),(773,13208364209366676987945),(774,9076870067985174806567),(781,1531270608053706825),(782,314468205850073573737623715848),(787,572008835561480217),(788,4501491998275928735817),(789,12544240881519320178708),(790,124830113842983000930181145),(793,200118431940684),(798,130307430383788),(802,3547433),(803,3579060206902842753046),(804,2089140),(805,1648386740299874350),(812,8818115691462561349664),(813,8707894651365021622478),(815,9371981930071911170222),(819,8523413693781125963953),(822,7674566194725924208775),(824,67103315912816914985099409),(830,1927607717301207090),(850,127008962617485),(852,1012719580079089380500709834777),(853,1144032512986611838),(859,1720444883154198590),(863,139654822838458),(870,311992929939422362203222278210),(871,4685803661178187157829537433280644),(881,1751936540138848260),(882,16711606453),(883,279245718563225617),(884,881501563393400308432514646020),(885,1441205211233648665),(886,833265998501306502),(887,9076798001594171441302),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,945855437886111891),(892,9076816018189959184531),(893,135802035544228),(894,26106216494),(895,1031444175731146949),(896,26374651950),(897,3547447),(898,477411250738151442),(899,120957017759891),(900,3984965149813551808585),(901,3318029),(902,3350797),(903,3318031),(904,3481873),(905,3547409),(907,3252501),(908,108202698242201285109932073),(909,120960709206169),(910,8523413694331284504783),(911,3252503),(912,25994340335139282386731012),(913,186922681139219),(914,4624926720293840219333071777112081),(917,68010047306130620176113817),(919,3514649),(920,3547417),(921,3186971),(922,3318043),(924,3252517),(926,3350821),(927,14093884496543895789647),(930,119860593524916),(931,3481897),(933,16711581822),(934,14352044320389790793794),(935,14499618272979467206722),(936,14093884496543828656206),(937,14942340130748496445506),(938,27112849454),(939,27448393774),(940,15237560095721782919194),(941,3579091738698243948576),(942,1878052727767605274),(943,12618036865012607426579),(944,1108012517094318255),(946,1585336894332985417),(949,25503309946),(950,31434358922440823179313160),(951,80273342496875),(957,3547457),(958,3252551),(959,62870636653085369849487496),(961,3252585),(962,103669226418631032005124134),(965,1031425482020004013),(966,3481929),(967,89464311009554755215458329),(969,118209580818564),(970,572017632325910553),(971,14610298737421724516418),(972,1945622115810689074),(973,3318111),(974,262472305868950137102397882384),(976,14093884496543492988990),(979,10330424401798990340103),(980,136903627808964),(982,3514709),(984,4685864854624353722423),(986,4685909891719534927894),(988,31435650338658765257310216),(990,756685010740740136),(991,1026900988382969956),(992,32039670540121858879045636),(993,900800198816596040),(994,3579091735399373209620),(995,954843394345042004),(996,1143994578694602878),(1002,1932097571355099153),(1003,963850593599782998),(1005,819735405523927094),(1006,1035908187637710950),(1008,2924873),(1009,74961370638297153993244804),(1010,3481957),(1011,2924897),(1013,13245230645675735433224),(1015,3449191),(1016,3481959),(1020,684627416702812184),(1021,936841641762889861),(1026,65289410579971019784634500),(1027,1008886589873487968),(1028,69521204585161854402232454),(1030,98965845491844),(1031,1265563178176782358),(1032,657604719426961424),(1033,1040455222470844551),(1034,8449581680390435315848),(1035,136354073264332),(1036,8449622214435878797445),(1037,1144037465621446861),(1038,1040455772025577641),(1039,841831266384576189692098322438),(1041,1121531561441304760),(1042,84122774044726),(1044,108202698242201285109817351),(1047,1585320400316006417),(1048,16845832373),(1051,446468079780808867878660240621650149703686),(1055,10805780496),(1056,1121513417351659673),(1057,1335320),(1061,972891882211819653),(1062,1035937877538299975),(1069,68916741666351189388239046),(1070,103064763508823717417771046),(1074,1720444884026662999),(1075,118211795648665),(1079,548888),(1080,119998505593084561550655492),(1088,99139259480959275338375193),(1091,9076798001593970114583),(1092,9371972920119111884869),(1097,11806353090425982885913),(1105,1535797300109885502),(1108,4990064567660894311008860789604486),(1110,1121523315103957145),(1112,1108012516289085603),(1114,1108005919353659542),(1115,8117540287060575830148),(1116,127001042673703),(1117,75264155630643656852258966),(1118,1031445275242807497),(1120,74960779977662785447960598),(1121,186923084324932),(1122,193520556818457),(1124,136354543165644),(1126,8191327264457543311495),(1128,193520556646417),(1129,1860056471401062422),(1130,69823657410009289765077124),(1131,74357461319984127709347991),(1132,2576128492272046993798198600974340),(1133,995412629462950021),(1135,10367642179909597126688),(1140,3136252754899148914708),(1148,1531279404750774345),(1153,3136252754899148898312),(1161,12618144960200965808201),(1164,136903694672025),(1165,31435650338658765123092488),(1173,490950640211165230),(1176,9076798003793396162710),(1177,8523395679381877997718),(1178,1121518367436087446),(1179,13134824931601100324932),(1181,881516073455075027047078862916),(1183,126037305911852930515509316),(1185,6789122479183771533328),(1186,8449559153044570308740),(1187,9076766462650938220725),(1188,1116979029653635204),(1189,262472305868950136002550710288),(1190,31435871731111196889497625),(1191,1148531716178313370),(1193,136349240836228),(1195,14647012062339038109700),(1202,117110270566547),(1210,107598235323386772274356229),(1217,1585320400316342304),(1223,14094434004423079108695),(1228,32038969437725924901666820),(1232,7768477347008902962945373434880066),(1236,10330568516986596392967),(1238,15089828501747556081668),(1240,101165338599559),(1241,6896281735733863701920086403203078),(1242,4685909891718528237593),(1243,2892057),(1245,101167217877125),(1246,9076653869361651949718),(1247,101167217844357),(1248,210015244501054),(1249,1540282755446382614),(1250,1711554782625964100),(1251,124830114095224165166227543),(1252,3416421),(1253,28412966809682178847457288),(1254,9408812373322977894601),(1255,3383639),(1256,2810185),(1257,3383607),(1258,8043748802220925706402),(1259,3416445),(1260,549498534677430304),(1261,4501460470880117825568),(1262,112713163579546),(1263,10330505466592283009046),(1264,11806353090425982754833),(1265,8782545827966774614565968322756633),(1266,28412966877236173258014740),(1267,8523368657784918950023),(1268,118761551593619),(1269,38387453520386983515840553),(1270,29961965646353279914391515904291907012083186728964),(1271,138003475005653),(1272,186922815889428),(1273,9408839395470833500310),(1274,1148536666665402521),(1275,26575978542),(1276,3383679),(1277,3137917),(1278,87971467518092),(1279,84122774044758),(1280,972894631594893445),(1281,2793801),(1282,1121531561642467497),(1283,13208364209916567396422),(1284,119309091897416),(1285,119302649348120),(1286,119303454654488),(1287,235851083325460),(1288,7674552683927042113669),(1289,3579091736498884837398),(1290,3137889),(1291,1724931989905735712),(1292,12416393256),(1293,2109625644049759195789689912344598),(1294,1148519072331514006),(1295,15385052987366054633508),(1296,1148519072331612310),(1297,3416405),(1298,30528956037004786034933833),(1299,3514721),(1300,2892097),(1301,8523368657784919367830),(1302,3449173),(1303,68916889267328125742186696),(1304,589329277375936477927898816520),(1305,999917878962102407),(1306,1720444884831944759),(1307,3137857),(1308,7010469897823791005838),(1309,16577396917),(1310,828748653367836808),(1311,3456788389487519510242689031360460580903395346),(1312,990910679573176521),(1313,120956816400531),(1314,136903694672041),(1315,3911115110478942584878),(1316,77078245372370848803291298),(1317,12349513875),(1318,7933005284632488460420),(1319,136903694934200),(1320,7969880750134456926341),(1321,257520847315988636266026811417),(1322,228704928792608),(1323,972863841443692680),(1324,1031448573777313925),(1325,12349530293),(1326,972890232944377992),(1327,119307279974472),(1328,115758705980227952252215369),(1329,240186059988575011921073438729),(1330,9076770979996205916295),(1331,1071983718196240553),(1332,8191340761509577040022),(1333,210560637861920),(1334,1031441426146336915),(1335,123709488152729),(1336,3383655),(1337,8523224521153614848135),(1338,1148553160883421371),(1339,7932928714644005372054),(1340,9187302802008508219542),(1341,13134550210374361784393),(1342,118211795820677),(1343,7969930301278451204229),(1344,4501473983878291660877),(1345,62870636653085369849487502),(1346,968375087236694163),(1347,136900472979496),(1348,12617964799720780357639),(1349,972894631259349149),(1350,136901412503606),(1351,29319919505397767626555414),(1352,972888030699503761),(1353,1121523315104096440),(1354,7674624745369370738828),(1355,25503424620),(1356,136903425769556),(1357,9187289249972436508742),(1358,1121512867863625752),(1359,136899399237656),(1360,136901613240344),(1361,1396185707164614694),(1363,42207532655818064186526375102639046791),(1364,9187437916044039233686),(1365,1031448573777617060),(1366,52894415615151466472464388),(1367,972890232943870085),(1368,6789194545579271790725),(1369,226505905651744),(1370,9371909852130196578344),(1371,188572754493472),(1372,3579091736498885148704),(1373,4685909891720340357152),(1374,12080914577),(1375,274854729019115366590001463342),(1376,123709488177287),(1377,75264709041972518375981208),(1378,3449175),(1379,135805055565988),(1380,1724930340168548422),(1381,3449161),(1382,222109872504895),(1383,4686022494356415168544),(1384,257520848090832965900962103304),(1385,1441221703438303264),(1386,8302034753247350751377),(1387,3137847),(1388,38387896201690914952200230),(1389,999917878962077849),(1390,136901480063140),(1391,7047228260386444394528),(1392,76774980719648480066453646),(1393,3449129),(1394,2695479),(1395,9187509997278986576008),(1396,210015244632158),(1397,1878058225996832845),(1398,125909249663172),(1399,1117016417478811854),(1400,1540282755446382662),(1401,9187433421241846603863),(1402,945853788819996819),(1403,3121495),(1404,1143998428126150782),(1405,26297162157932335384018966),(1406,1026939476592099475),(1407,25502253147),(1408,139654687866976),(1409,26297272838396777641328665),(1410,572010484829167686),(1411,18924920853),(1412,1540278906014556182),(1413,1148555905367113890),(1414,6288156113455150677474847945580594),(1415,1121527164602982526),(1416,257515709381291302889053274120),(1417,8302007711854417354902),(1418,99135643779503741924089881),(1419,1121531561441165465),(1420,1531279404348096585),(1421,193528073035808),(1422,67102983902946036691419280),(1423,8449626689442901827604),(1424,1787965337157812228),(1425,25692625474663923759349768),(1426,7674638254518985392264),(1427,314473646274736963220564008998),(1428,549700692219197857197966205078),(1429,1121531560635859097),(1430,10330613552982870114321),(1431,549498533872025620),(1432,9076816018191838306482),(1433,59379332571156),(1434,74357719596934550942761128),(1435,1026930678283542597),(1436,9076870067985174544455),(1437,99135717629532080812924953),(1438,8412616117598292582454),(1439,120960977207453),(1440,2150175607069896720337864199553028),(1441,1121531561441042585),(1442,31435650338658765257605152),(1443,10957834409676634619940),(1444,2109610781212800197153784948989960),(1445,972878685119127702),(1446,8707655931444088512657),(1447,255041945365640247503338283028),(1448,9076811516241478590614),(1449,1860056471401062438),(1450,990904628702060689),(1451,990879889489010821),(1452,12148047923),(1453,609126650177158998776142250116),(1454,756683907134595081),(1455,436889297707237393),(1456,3579028655863706583048),(1457,1121500773102297238),(1458,3800484194429417726025),(1459,18740379517029239962648584),(1460,2793753),(1461,1265558230038773780),(1462,9076770979996205965513),(1463,1265559329550417942),(1464,4990042280206309504225031604084886),(1465,1148555359906676919),(1466,7969930299079092641925),(1467,139654687866934),(1468,3136315805293932101652),(1469,9408965512754617868478),(1470,1148553160883396798),(1471,6789163013784072274053),(1472,1121531561642467481),(1473,118761685950660),(1474,1108012517093875847),(1475,1121506819476529305),(1476,1121500773102067859),(1477,136903627808952),(1478,69823731201487537983512728),(1479,89464347903039054343880729),(1480,609131789071190607874604408927),(1481,7674638264415596716168),(1482,210019539738718),(1483,1121523316177813670),(1484,74357719596934553090506952),(1485,1121514518205604009),(1486,972895730301067411),(1487,2810153),(1488,1035927981732978822),(1489,2941239),(1490,31434358890913976117501960),(1491,13134536697924534214661),(1492,69219342092158518741434525),(1493,4685972950911753486402),(1494,89464347903039054343864345),(1495,210569697861714),(1496,1121527164602957921),(1497,7261694429063158140929909499682914),(1498,534854479060395816388842823813),(1499,136904701575352),(1500,8781474434586324025489),(1501,1022612829911044034013405044761),(1502,13208765030283403345958),(1503,1126004372998078621),(1504,7969930299079226622021),(1505,4501460464282242752580),(1506,124806919266468),(1507,15503483006),(1508,1040457422433992870),(1509,99135754568056224505733137),(1510,255041945254959779763485745174),(1511,67102135271651103778979985),(1512,515043811359164434478686937128),(1513,1040432131183337622),(1514,16644841598),(1515,8301827554674377588872),(1516,990882638469505157),(1517,819747502366515334),(1518,8781650092566125265041),(1519,3800484190580992712726),(1520,99135754586070623149162501),(1521,125909249663177),(1522,1121527164602982598),(1523,8523413695980551848104),(1524,1121515066753286297),(1525,210015244632126),(1526,140200014946457),(1527,125355601207437),(1528,118211795779737),(1529,1040442027190591623),(1530,136903627710648),(1531,8782540868951955669640180626825224),(1532,31133566403654604560826376),(1533,7674741838959682355335),(1534,118209647976595),(1535,936844940499099788),(1536,54504960150234700186573878032471719942),(1537,7969930299079226695815),(1538,9076811514592278274198),(1539,7969961828125110313095),(1540,210562987048992),(1541,572010485097414688),(1542,1585336894333083680),(1543,1396163717401862163),(1544,1396149973036507155),(1545,38386973864499874327953428),(1546,9408956492909435797708),(1547,1396161518378606614),(1548,12101960372664677203976),(1549,886471457437845056170932953120),(1550,136354408882380),(1551,62870636594536924620849285),(1552,1121523315238051993),(1553,99135643833552435346219033),(1554,11437373169107428777991),(1555,972888033719361671),(1556,31133566403654604560670725),(1557,14161453220),(1558,3137817),(1559,13023973324872827199510),(1560,1040453574143418569),(1561,68916889244808477934878877),(1562,3113067),(1563,120960709206217),(1564,972895730905170070),(1565,9408965508355497582782),(1566,8523368657784785150088),(1567,136354073288905),(1568,136353871487108),(1569,1720444884831576111),(1570,125907236135081),(1571,8412688192243150422148),(1572,14094708658021262041135),(1573,262470492148165809933201719312),(1574,1117003217700716560),(1575,564567156693426004801430487197),(1576,8265136754348713410696),(1577,210015244501039),(1578,7932955736241568268438),(1579,68623504908040331697814292930874253321),(1580,15385134053259932745778),(1581,229254953082957),(1582,1148547662855405744),(1583,124826092322162294569361431),(1584,13208337187768711176199),(1585,1396172513025081391),(1586,10330559509787811454981),(1587,6896712543703828602035422833614868),(1588,193520556695584),(1589,936859236566106183),(1590,13134568226422474448964),(1591,968378385771675814),(1592,210015244607582),(1593,102762605759835960454053894),(1594,1148544913740849353),(1595,8191210155471317213326),(1596,120960709206212),(1597,99135754491495030974652441),(1598,115465402853049207104331808),(1599,1616826354777866278),(1600,3099350254604404178948),(1601,108312969494662),(1602,10330505466592283009044),(1603,51509735027119074550266493384966422532),(1604,10920940888539839766533),(1605,1026940575633997924),(1606,1711567977705144396),(1607,1148555359436914878),(1608,89464348029139843910148101),(1609,208915397386317),(1610,10367538570177045381128),(1611,136903627546777),(1612,267917366081851534907446259885672749303423917843750916),(1613,986405427121201292),(1614,8265123248502197600412),(1615,37887298265750795507885342006801834129),(1616,136902620463176),(1617,10330613570575056158737),(1618,9187518998432538239112),(1619,932341890627543180),(1620,127008023109777),(1621,8412683654554367066212),(1622,59485508650031222213458178638443257922),(1623,1711554781082427469),(1624,32947139744651717431099458),(1625,61029741084718),(1626,136903963369685),(1627,7674638256168252850309),(1628,1148538315999994054),(1629,222108462751785),(1630,122408425186410819356295234),(1631,127008761110703),(1632,8412683654553561759844),(1633,74961075566961964667256977),(1634,119688342092277903713206338),(1635,4686022487209387999264),(1636,123709488275639),(1637,154487088627780),(1638,56826565865771390820551685318968942596),(1639,1531279404347629573),(1640,140204444541154),(1641,7859218307238809895077),(1642,12986944728737324933137),(1643,1035950524204638342),(1644,7969898764533436194949),(1645,756688860172288040),(1646,9076770979996205637767),(1647,125907840303268),(1648,1002834194426917858628946395202),(1649,1878068120661958733),(1650,4685936918815998140441),(1651,7969822190145161535621),(1652,136903896260761),(1653,5050929127631403058307235876880481),(1654,1144034165945630846),(1655,103064652693251286741884953),(1656,51509288722499022380538867632008503300),(1657,136354541854775),(1658,65289410679062307825459240),(1659,972863841443651719),(1660,972878684849627145),(1661,972878685320454279),(1662,972895729361354905),(1663,262474421489161483201370275844),(1664,125909249466541),(1665,9224493560170953719986),(1666,990878239953133701),(1667,129757876101284),(1668,4685936918815998386249),(1669,6789122479188201316485),(1670,129757876101316),(1671,824251100920053800),(1672,9076770979996407218326),(1673,9187455948035270967336),(1674,8449613206687674122437),(1675,1121527164602982497),(1676,255044968012293734397450125334),(1677,9187518998432739565764),(1678,1725078776922800204),(1679,123709488275613),(1680,1035925232349929606),(1681,8523395679932774629508),(1682,7969961830873688367239),(1683,1531279404348022804),(1684,436899197472735254),(1685,1531276106215890964),(1686,1031448023216103557),(1687,12617964804669589348377),(1688,9224480049372071608498),(1689,229253879316548),(1690,9076798002144061571225),(1691,1261061223655587860),(1692,136903493345433),(1693,9150409315510222209156),(1694,9076770979995400216723),(1695,9408839381174900383916),(1696,123709756711065),(1697,990910679573143685),(1698,84628017435285879810891796),(1699,29319919505400516137377824),(1700,1108012517094449353),(1701,1148544913740783817),(1702,8301967182757513920662),(1703,125906229469337),(1704,140202162692249),(1705,31435650307130816536387592),(1706,1031445275377049733),(1707,136903627563161),(1708,131407009300644),(1709,1031443076219551945),(1710,8523368657784315347080),(1711,9076770979996205965462),(1712,9408965501757622247605),(1713,136901345820825),(1714,136903761764530),(1715,828755250437603473),(1716,118761551708365),(1717,131407143542980),(1718,7563957791726800871560),(1719,1441205211233591313),(1720,1540282755445891091),(1721,210015244501047),(1722,12618036865013211799574),(1723,255046176163273530137538510873),(1724,1031448024223228109),(1725,68010268698602297355378833),(1726,999917878962151559),(1727,1121518367436087431),(1728,75264155684704446714396840),(1729,9076838537839242788999),(1730,69823878770936528099729609),(1731,1035941177416278183),(1732,4685909891720541560854),(1733,14430150836),(1734,38387195238940657974698025),(1735,1720444883154165815),(1736,999887088273317903),(1737,74357129229057803783684231),(1738,1396163716931960851),(1739,8412404431376664789092),(1740,68010268680581851062206621),(1741,120960776315027),(1742,127008962543780),(1743,8302025743848468717728),(1744,1071983719337238694),(1745,8302034751047790600349),(1746,1396185707164614678),(1747,127008962617545),(1748,38387453493361538668937248),(1749,75264155698215245596508328),(1750,170979897286676),(1751,8301863581822666064008),(1752,140203236565158),(1753,7969898751338826875013),(1754,1148518522240155798),(1755,4990062091780815168226278605471766),(1756,71637267500358471861739718),(1757,1878068120527716429),(1758,9408654726442077364369),(1759,986407079945846941),(1760,959364587702108307),(1761,1121523314298650777),(1762,1148548762367180998),(1763,140203236311206),(1764,119311306506264),(1765,572016532814282784),(1766,8707894651362471149736),(1767,8781650092015966797969),(1768,572017632325910560),(1769,981897982155882520),(1770,959366236768223379),(1771,7416370328338242347144),(1772,10330613552982870097937),(1773,8302034753246813823129),(1774,108097937136992260),(1775,40877614983828106289944744062851145801),(1776,136349710737540),(1777,1121513419298078873),(1778,1148555359436914863),(1779,107598235323386772274618404),(1780,828762948495548566),(1781,1261030437329993745),(1782,116010826244260),(1783,69218825511269061470101669),(1784,125908511531209),(1785,1031441426817818788),(1786,1008890439305035872),(1787,7010555477762455486575),(1788,3210030736638981873668),(1790,999917878961578119),(1791,30830486416546749686530052),(1792,38387305910397901178683438),(1793,124809335447748),(1794,1121515609998917656),(1795,3911007006491806842884),(1796,130855843766437),(1797,136904231075936),(1798,1108012517094187174),(1799,7969930299079092543621),(1800,1008926177124515936),(1801,1121523316176773159),(1802,68916926151808524284928198),(1803,99135754568063921825587268),(1804,1022632168259496368033604354070),(1805,115154243070420634778779670),(1806,999917878961954963),(1807,828759099802173573),(1808,14906410421715883860000),(1809,8191327264454791602311),(1810,108099036849946628),(1811,119687567288493311217205314),(1812,11806488217656794357777),(1813,262470492295739760873408970758),(1814,118209580818486),(1815,124807321968794),(1816,1108016365720846471),(1817,262474119257666047147497807878),(1818,115461603292201560801288286),(1819,1544748417559986184),(1820,13208422760010325221414),(1821,968375636791197847),(1822,1010197459362780702218998349890),(1823,14647106643980540108804),(1824,616566079173800146065191190732),(1825,69823915673428575969886334),(1826,67103426665348848495566983),(1827,819750800968704151),(1828,954875284611965065),(1829,8296352310013454361379438493581316),(1830,841825523986951029103597379605),(1831,76774980796214072717869191),(1832,7969700589106730508424),(1833,1531279404348096589),(1834,160531382312981),(1835,14094852773211485651023),(1836,4665484110048257434146167671890056),(1837,1720444884832075831),(1838,732948758679150140506897448964),(1839,127007486189734),(1840,41376866595266262354723307043678396441),(1841,262470492369558262365773406226),(1842,609138439122577824249869156520),(1843,10920940892388331790341),(1844,7305658333200229924999),(1845,140203236565190),(1846,9408695262138332397718),(1847,25502253107),(1848,99135754523020228232028167),(1849,116561655931021),(1850,222108462866487),(1851,981897982156128310),(1852,1035947774888738918),(1853,9408879910273146044582),(1854,1878056575655624777),(1855,837764099563708551),(1856,972878685320454167),(1857,15235195044),(1858,7416419867933875028103),(1859,981897982156013608),(1860,77078282337941328869294242),(1861,7969822188495894093960),(1862,12617964804669790674951),(1863,10805780576),(1864,92369782513704),(1865,1040457421158785193),(1866,10330320810210796642311),(1867,1607840598013395017),(1868,105015642783906),(1869,57430433499270498303000721),(1870,1117003218775326857),(1871,1031448572972146821),(1872,129661980063560699528552469),(1873,8523251547150365376681),(1874,136351724003460),(1875,15089819494548301324294),(1876,15235219637),(1877,1071983718800367782),(1878,1076487319165960318),(1879,1474686),(1880,779210707002671237),(1881,16711581792),(1882,136902620217416),(1883,4685909891720541560857),(1884,9187455947488468992152),(1885,2150158272886700134584116373004294),(1886,936844940499099784),(1887,9150575965739267915933),(1888,945824577910272770929064509506),(1889,67102135271651103980306574),(1890,12986944728737727643665),(1891,6456837856842102702146),(1892,9408843893572164190248),(1893,10330568516987066195975),(1894,9187302803108221173913),(1895,15975348768584748933125),(1896,9150274191577006022788),(1897,120956816408729),(1898,136901412257846),(1899,9076870067985174896847),(1900,1261048029516038161),(1901,7859249834636969451655),(1902,9187550532424411979873),(1903,3579091736499086163988),(1904,31433842382079911780335633),(1905,85772108308513),(1906,972891882211549317),(1907,12282405017),(1908,7969714099905612619909),(1909,1724912745834659862),(1910,7969822190145161429046),(1911,589330793846625478553500041397),(1912,1022421581367271574),(1913,812120100794327292644304298005),(1914,240186664672854735527751106568),(1915,124809201172684),(1916,38387305919409498479935534),(1917,3579028655863706599444),(1918,1107986675685154966),(1919,33551454954395203388096516),(1920,76772582480773367045603454),(1921,8781663611061588770958),(1922,84628386433217748785111057),(1923,571978473257269585834351525910),(1924,209532476579076097262489927274766480672481050542415890),(1925,1855552871975280672),(1926,1261048029516054545),(1927,4828673498901657855899708563868053727231492100),(1928,564563529583925776382690467982),(1929,1076480171736342663),(1930,1031448572972007557),(1931,990912329042010308),(1932,15975317239537992908817),(1933,1117002668414541833),(1934,31435871731111196889522201),(1935,3800421132487614603289),(1936,65894242622850078675615876),(1937,12618036865012607639574),(1938,980480551227337205491681534018),(1939,1441221702901375008),(1940,1441182120482775072),(1941,810732055365296265),(1942,837766849014022289),(1943,6490685541978626338274668043378720),(1944,1507491),(1945,9187519006129992007815),(1946,56826647007791321735487001621160362056),(1947,7969822190145160937488),(1948,810732054760718352),(1949,1121523315305259177),(1950,125908377215139),(1951,14093884496543895502895),(1952,972891882211803271),(1953,767554863326405029256465924100),(1954,119860794826885),(1955,99135754586070623149301765),(1956,93696436970540283088519172),(1957,4685909891719534927897),(1958,1144014372185038888),(1959,1008927826794610843),(1960,1040455773166575782),(1961,1108012517295775942),(1962,4990044759108665712519609887031430),(1963,876598),(1964,136901614076057),(1965,135802438246557),(1966,137455463973027),(1967,74356280566225577106915463),(1968,25994340335148078815395844),(1969,8707894651362471116941),(1970,131407143542948),(1971,9076820523440800456902),(1972,1148544913740849359),(1973,7932987261437885997188),(1974,1261025489527685125),(1975,1031441425005715589),(1976,1121523316177535073),(1977,999917878962077875),(1978,6653202347212602459042547480469529),(1979,136901480063129),(1980,1121512867729973332),(1981,257520848090801439051752808456),(1982,1121531561642483893),(1983,136903425523796),(1984,68916667739741308687400985),(1985,6937277361702058558327147574140953),(1986,304930057332491587581295972818287269576839),(1987,1148540514956050612),(1988,32519593511682692551360845382074989714353766473749),(1989,462801633332181543617028386059181816881218),(1990,15839568035),(1991,75264044945690460454854788),(1992,1121476580557750398),(1993,1035942826683719814),(1994,1148536114761842854),(1995,257503921063106825663432237064),(1996,14942245541958624911366),(1997,779210707002671249),(1998,75264155684695099590377606),(1999,9187469457737461080260),(2000,250090185208498719256916205588),(2001,1121527164602835041),(2002,14020011941960398577737),(2003,7895967656007152246870),(2005,1121517267991568568),(2006,127008962699471),(2007,123160135065756),(2008,810723255983341601),(2010,26297272851903727293112340),(2011,945858736420995219),(2012,127008962617540),(2013,8523427206229543993549),(2014,5172623584951930333818784113606856),(2016,999917328870719671),(2017,14647043593583743614985),(2023,1121518367436087494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d544dccf271d5d 0x1dec3988ecb1f32 0x133c0e289011222 0x2a9648489070962) (w 0x71455287d901b1 0x3a9c0ab40d99212 0x15e42ba84e9084a 0x1f3c76585ab0096)) (q (w 0x1ebc511877b0e62 0x244448382a101b2 0x12e48481c51202 0x312a06cc1c51371) (w 0x96402185c715fe 0x19410b815b04a6 0x16bc22f8c671d4e 0x1c445138ccf0b56))) (q (q (w 0x275c62d8ae30806 0x1dd43bb87791446 0x1d5c15f80d90ee6 0x71448089110e1a) (w 0x96c03a84208087 0x110c2e485c511f2 0x32bc2128aff1186 0x1e8c2d585af08be)) (q (w 0x1dcc4eb8a231002 0x1de4513877515c6 0x85e6c5890681b3 0x96e14884570c79) (w 0x300a148c57b18a5 0x132402542a187a2 0x10860e285ae8097 0x95a221c6310c51)))) (q (q (q (w 0x2e9c0f885b90c1a 0x1acc72d44578c2a 0x3aca2e3c9170c7e 0x1b6c48b86270af6) (w 0x15ec31345c991fe 0x273c58483008c1b 0xe84272462993a6 0x13ce27983008e1b)) (q (w 0x1412388c2d11e59 0x3e643aa47779c76 0xe7404a84189373 0x2c2604a8a7e954b) (w 0x21aa0fcc1c903f1 0x289c0fc88c5918a 0x15cc364888d1072 0x1acc1a687930a0a))) (q (q (w 0x1a6436f890b122e 0x7e61e7880d0986 0x7e42ce87930a09 0x1a641e7880d0986) (w 0x289c1a288c483f3 0x1acc2da8a351072 0x242c0fc86db122e 0x14020fcc6990dbe)) (q (w 0x29747a284c101c2 0x331a1a2c6991096 0xd3435985b58ae6 0x34d4462c6df1216) (w 0x27e42064c038d32 0x1f643e787cd0e06 0xff411185fa881b 0x211c2438bab148e))))) (q (q (q (q (w 0x16ec0bf8193157a 0x106448689d5006a 0x108423f8aa51612 0x302c446857d081a) (w 0x45c601886b198e 0x240448888af0a0a 0x241c1a686b30d32 0xebc36f890b03c2)) (q (w 0xd1446283cd121e 0x2c221fec1f9012a 0x4122fdc00f1e8a 0x13041fe81058b2a) (w 0x242c1a283c70bf6 0x1d2c0fc80950dbe 0x12243fd884683f3 0x1414446818f08fe))) (q (q (w 0x1acc1a68cc70ae6 0x241434c86db122e 0x242c08284c103f2 0x16d4498418f8dbe) (w 0x1a64359834d0f26 0x1d2c36f890b020a 0x1f543bc418f831e 0xaf4169836b108e)) (q (w 0x242c19a886b038a 0x66c0ce43458dbe 0x1a34016819b9abe 0xb610081dd04d6) (w 0x9143818aad0609 0x1b04016882d0426 0x7400482f70c5e 0x39cc346819a805b)))) (q (q (q (w 0x15ac01685e30bba 0x63c48089110e8a 0xcd4435888d0402 0x1a6435783450d66) (w 0x24141a686df03c2 0xe8c2f1402d83f2 0xb6100802d0c6a 0x66e5238bab06a1)) (q (w 0x7146058cc70afa 0x2404488833510d6 0x1b7c485834d0d66 0x7760fc89050c1e) (w 0x316c1a2c1c514a9 0xcd40ee886b090a 0x243c016890d0d5e 0x7844838699120a))) (q (q (w 0xb636f890b03f2 0xf4c3278fa31721 0xff634c86df1216 0x16d63d787310d51) (w 0x12bc6108b1910d6 0x17ee0fc89051202 0x1c9c7538555148d 0x4dc43586a911d2)) (q (w 0x2cdc2fd8505022e 0x7e44828699121a 0x15564808911084a 0x155431a83a31a19) (w 0x15f41fe800f0876 0x63c6058cc70ae6 0x1acc1a681e1120e 0xb601686df1216)))))) (q (q (q (q (q (w 0x223419a813716fd 0x242c01681c510d6 0x293a016c74b0dbe 0xb601688ff0656) (w 0x7e60fc8a4511fd 0x10946588ea7165d 0xec00a843b03ba 0x243c257837b07aa)) (q (w 0x141419485030afa 0x1e4c6638c0b11aa 0x1b6c48b86b3069a 0x24444578d8b120e) (w 0x7e401686991202 0x71452288ff031e 0x242c527833510d6 0x35cc3a5402d8dbe))) (q (q (w 0x15cc2d587cd13f2 0xcd443581c5005a 0x23fc36f890b149e 0x3cac0b6402d948a) (w 0x7144358d3d026e 0x38a442385ab157a 0x20ec41c877b144e 0x242c2ce89171ae6)) (q (w 0xb447186990dbe 0x346c59b418f8ae6 0x243c0d08d0d008e 0x1d744068ec1016a) (w 0x3e641bf81790076 0x12bc3e284cd021a 0x52407085070876 0x27e479387550e6a)))) (q (q (q (w 0x1f3c3e6877b1446 0x372c2d5862f0fb2 0x22346ab886b038a 0x1b7c48589011222) (w 0x15cc01688e30d32 0x1acc0c788ff173a 0x167448b81e1120e 0x7760868218831f)) (q (w 0x184439f85f718ce 0x170c7ba890f0b76 0x1ff4070843b0c66 0x27e45658f270dfa) (w 0x1dec3988a2314e2 0x1f3c3e687d10046 0x7142d58dcb0fb2 0x242c480891110d6))) (q (q (w 0x15cc01688e30dbe 0x241c359818f075e 0x7e62ce891703c2 0x12cc3ae8b070f89) (w 0x1f3c5668bab0e6a 0x1acc2d58cc71ba2 0x242c48089110433 0x245c0f089070ae6)) (q (w 0xff62ce86df0876 0xfdc25a80691bb9 0x2b2c58c8d2703e2 0x1f3c3e88a23143e) (w 0x241459b86150b56 0x15562e186df1216 0xf3448783fd01c1 0x15cc01688e30aaa))))) (q (q (q (q (w 0x784483818f075e 0x7e40a7859d122e 0x155604c8e5087fb 0x394404589fd1019) (w 0x223425280b117f6 0x4140e38745108e 0x1b7c48583fd037e 0x7e40c784ff08e2)) (q (w 0x3ec3998178820b 0x18cc2a384cf0ffa 0x1d9421d8cb102ee 0x275c51380e10d82) (w 0x20cc41c87031446 0x355c47f8d731076 0x242c4808911120a 0x1acc2b984e70dbe))) (q (q (w 0x167448b81e1120e 0x38608281f9029e 0x3ee41d877b1c51 0x2a842aa8d73108e) (w 0x53c0708bf51eb2 0x13fc2ce891703f2 0x1b7c4858573031e 0x2032070c02d11c6)) (q (w 0x11bc1e789d5155e 0x141428189310986 0x38434c8137115e 0x1a6417b8ac2820b) (w 0x38a0bbc105005a 0x38744068397095a 0x38434c817711fe 0x38a0bbc401079e)))) (q (q (q (w 0xcdc7b58031072e 0x140428186af0982 0xb434c88af02ee 0xad20bbc10501c2) (w 0x1dda0c7c49d16ea 0xb434c85df0d1a 0x38ec49841f981c2 0x63c0fc802f01c6)) (q (w 0xcdc70e88cd101a 0x5dc070869917ea 0x3c62071c105005a 0x211c49887d9022e) (w 0x127425489d50842 0x22bc20c841508fe 0x5dc07088e30d32 0x21ac36f890b005a))) (q (q (w 0x3cbc3a54177820a 0x1de43ec85ab031f 0x1ca4397873118b6 0x714480891102b6) (w 0x7e636f890b042e 0xb0c06c8f2f0431 0x243c21d8917108e 0xf344ea86db011e)) (q (w 0x140c49884c306f6 0x37f40fc81170a0a 0x2434021817700be 0x2444457821701c6) (w 0x38447186991202 0x21ac0e2802d07c6 0x10e36f890b020a 0x12bc1d78cef1631))))))) (q (q (q (q (q (q (w 0x161a06cc5050a06 0x3cba071cb6706ca 0xfcc6b984850b4a 0x1dec4fc878d122e) (w 0x1ebc3d287ab0db6 0x24341ab8b371632 0xb447189011222 0x1b7c4858043120a)) (q (w 0x17c7288846820b 0xebc47183f71796 0x1b6c2e38d1682ef 0x1e340bb8613121e) (w 0x13343d287ab13f2 0x10c482802d11c6 0x1abc7ac86df1216 0x12bc28183af020a))) (q (q (w 0x241c07086990a0a 0xbc52b417790ce 0x5dc1bf85df128a 0x1abc5508f59020a) (w 0x140c257868d075e 0x38401686990a0a 0x4164358867120e 0x176c01984530ad5)) (q (w 0xce34684c10bbe 0x5de21384310ad5 0x41643581370209 0x43447f899901c5) (w 0x240c08b8149021e 0x24341ab8b3701b2 0x241c03d81c50d32 0x240448880e11b16)))) (q (q (q (w 0x241408286df1216 0x36601688e30086 0x1f3c2d58983031d 0x7143d78a230ef6) (w 0x1b7c48589011222 0x238c0218905020a 0x184c48740e3805a 0x122419087b9020e)) (q (w 0x72c10388471d32 0xdfc4a280330bbe 0xebc07184cd111a 0x140c34884af0d1a) (w 0x1abc19b8e3b0a0a 0x1ec6c5890701b2 0x2414082814f038a 0xb447180e10086))) (q (q (w 0x1b7c48588af0d32 0xce55d874a805b 0x3b2c0ae8c8113bd 0x1b7c48581c51202) (w 0x3c5c3a2404380f6 0x211c0238469093e 0x17c03a8419082a 0x242c016804b120e)) (q (w 0x8446f940d98dbe 0x18343a540e19f3e 0x172448440e391fe 0x3162082ca45005a) (w 0x1f3c2328cb30e0a 0x16ac55c834f0236 0x7145678cc71426 0x3c9a0c7c57b0d66))))) (q (q (q (q (w 0x24440c741f9946e 0x1b7c48585c905ee 0x3c9c51b82908423 0x35a42b08744842f) (w 0x85c523845b09be 0x223410884af096e 0x2444359857b13b6 0x241c48481c51202)) (q (w 0xb408288e30096 0xa463a586df1216 0x184c5688485148d 0xfc425b857b038a) (w 0xe5c6ad8904872f 0x240448883f1095e 0x1cfc4e781c5042e 0x2ba431f8d17121e))) (q (q (w 0x27e435989090af6 0xa4448686db122e 0x414471804b120e 0xf3e36f890b005a) (w 0x2c1cc804701c1 0x345c1e783af109a 0x15ec4fc8ae90c7e 0xa4448686db122e)) (q (w 0x414471804b120e 0xb448486df1216 0x245c2bd81c51566 0x242436f890b0db6) (w 0xe6406c4047805a 0x2434023807b120a 0x238c02589070522 0xb436f890b020a)))) (q (q (q (w 0xebc08b84f2808f 0x12a40ea841702da 0x2b144468e29108e 0x20ec41a877b0e06) (w 0x245c2bd8d8f069a 0x242c69c864911fe 0x21ac01689090dbe 0x2e1c44640d9808e)) (q (w 0x1d2a070c04710d6 0x13343d289f91b1e 0xa46745888c820b 0x242c06c8af30829) (w 0xf3e01689090dbe 0xc26359857b0611 0xf3c7d886db122e 0x242455086df1216))) (q (q (w 0x21ac50c8905005a 0x3ec6c743cf808e 0x242c79c8eaf01f7 0xb44848aa10dbe) (w 0xfc6023886b1432 0x36448384b10209 0x24141e7837f07e2 0xb448486df1216)) (q (w 0x11c550886b1432 0x20fc097816c81b3 0x363407d8907121e 0x242c36d891705f2) (w 0x286401689090dbe 0x3640238aa110d6 0x13840b28d16820b 0x1fc40684bf188e)))))) (q (q (q (q (q (w 0x243c42386970116 0xbe46c680fb120e 0xb448486df1216 0x2a841968a19066a) (w 0x11c435815f07c6 0x36606c81050e96 0x3ec4238f390521 0x1b7c485891911fe)) (q (w 0x1b6c48b804710d6 0x416016890901b2 0x241408280e111c5 0x4d40e48aa881c3) (w 0x243c4d08d8f11fe 0x22344808911115a 0xb448480e101b2 0x21ac48386df1216))) (q (q (w 0x1aba082c74b008e 0x2c643d289f9131e 0x38406c81050962 0x1b7c485802d1212) (w 0x2a6c4854105921a 0x3645db884d0dbe 0x3841f1802d1212 0x6fc178816e81c3)) (q (w 0xd342708cc7074a 0x23fc34186b30af6 0x1b6c48c86af122e 0x36408280e1120e) (w 0xb448486df1216 0x3892016c04710d6 0x27c426684ed004e 0x20cc41a8a23158a)))) (q (q (q (w 0xedc1d883b50ea2 0x2414359857b160a 0x12c436f890b029e 0x147c484852b120e) (w 0x3663a58047805a 0x1acc2bd86591761 0x7144848cd1122e 0x38636f890b10d6)) (q (w 0x16ac3e689f91c69 0x41636f890b038a 0x36ec097c7cf1305 0xb3c70f880c82cb) (w 0xcac1198a79150a 0x1092148c8af0292 0x1cc462d82f18d52 0x23fc72d883b1066))) (q (q (w 0x242c0e289011222 0x3cba1e7c6b30dbe 0x2b34363883b0ef6 0x1ec48d8485197a) (w 0x180414888e306ae 0xe1c5d8863f079e 0x71448089110b86 0x15dc2be86b3120e)) (q (w 0x21ac0168511020a 0x34721f8c6df1216 0x2b3436343fd8ffe 0x24044888cbd07fa) (w 0x129636f890b0d66 0x1f445f38acb1831 0x12141c089830e8a 0x241c36f890b0876))))) (q (q (q (q (w 0x1ec252802d0a22 0x21ac08281c511c6 0x1b7c4858d170c7e 0x12b61f8890d1f5a) (w 0x289c60889831e11 0x20ec41c87030e62 0x244447f834d1cb6 0x15dc35981c51202)) (q (w 0x12b2279c6df1216 0x18fc27986010522 0x41436f890b1a2e 0x21ac0168511120e) (w 0x241448b83f1121a 0x24da070ccd101c2 0x13c41c5826907d2 0x211c562887105a6))) (q (q (w 0x1f7c24488350f2e 0x3c1c4e08d2913b6 0x191c359857b138e 0x3a8c08b89170692) (w 0xcac11988bb0db6 0x242c4808911115e 0x2b42082c9090dbe 0x291c148c4810762)) (q (w 0x85c4ed84b707d3 0x2444359857b0422 0x1b7c48581c51202 0x238c1ab874b00f6) (w 0x242c43581c5020a 0x38c484890d0dbe 0x1b7c485886b1212 0x242c0e28cc6820b)))) (q (q (q (w 0xdaa108c6b30dbe 0x316c52389f91886 0x1f643e787cd0ef6 0x144448389011222) (w 0x3bc21abc6b3005a 0xfc61a688ff0292 0x1d142fe86390cdd 0x3cc0c9817f034e)) (q (w 0x2af43888289015e 0x291c42382951952 0x10844c1847f0912 0x15f42bb8357177e) (w 0xfc4108888d0ae6 0x7144808911115e 0x1a3434786df1216 0x16fc48686db122e))) (q (q (w 0x1de456940f38d0e 0xf3c354829b0e5e 0x242c0e2890111fe 0x33ac7e041a78dbe) (w 0x109452381a70292 0x15f42bb83571306 0x3cc1a482110ae6 0x71448089110d5a)) (q (w 0x1a3434786df1216 0x245c0168511120e 0x4142df890d0db6 0x38434785b90b7e) (w 0x38606c886b120a 0x1afc7e084311b0d 0x2eac45140f38d12 0x41635981651632)))))))) (q (q (q (q (q (q (q (w 0x3cc08284af0d25 0xc6c18e834906aa 0x4ba079c6c30292 0x69c523410598b6) (w 0x15f42bb842501e6 0x14dc08282190ae6 0xb448089110992 0x36443581c5120a)) (q (w 0x170448686df1216 0x377a079c0e1121e 0x268447f89c10692 0x784484860d0af6) (w 0x240448880f3120e 0x21ac48286df1216 0x2434070890f01b2 0x2d12079c02d0d5a))) (q (q (w 0x240a097c4810766 0x5961dc8ea714c6 0x69e3c38a711959 0x3f0c37484b9044d) (w 0x2cec1fb8f4700ce 0x24044888797034e 0x714307812f0b76 0x101a0d3c6df1216)) (q (w 0x1d6a0f0c4850c62 0x1cf40d342118aea 0x244409781e1084a 0x84430785bb1202) (w 0x69e36f890b038a 0x4843dc8c570f99 0x15e432384810b56 0x32b2113c60f0b76)))) (q (q (q (w 0x150a18ec7b70fe2 0x26b418e875f1f86 0xe2c11384250f2e 0x244410881a70706) (w 0x1b7c48581c51202 0x19c511881e863b 0x714210891b0f9e 0x1e3464c8b1886ab)) (q (w 0x1cb40878a2314e2 0x277c47487290e4e 0x1d2a1abc60f0b76 0x77c2d540f381e6) (w 0x288c3c687cf162a 0x1146bb41df8f56 0x45c0ef881f0772 0x714307812f06ae))) (q (q (w 0xfdc3f086e8808b 0x109403383b90e7a 0x244466788f9103e 0x4bc08285bb1202) (w 0x1b7c48581c50c1e 0x19bc3568bb283bf 0x31b42e7862f03de 0x1e943d58a710fca)) (q (w 0x11447182d303be 0xd5423f8489108e 0x241c59b8105025e 0xb448089110a22) (w 0x242c06c886b038a 0x243430785bb0dbe 0x1a44070890f120a 0x2684151404581e6))))) (q (q (q (q (w 0x8440d380f38af6 0x7144808911044e 0x242c2dd860f03c2 0x243406c886b0dbe) (w 0x114484884d120a 0xc720d3c0e1121e 0x2444113821101e6 0x36443581c51202)) (q (w 0x242442686df1216 0xe0c070890f008a 0x116482890d034e 0x10c0ae80271675) (w 0x242c0e287270f0e 0xe5a021c07b0dbe 0x2b442408043139e 0x238c03d8613042e))) (q (q (w 0x21ac0e289011222 0x10e36f890b0af6 0x242c4578adf05c5 0x3ce19586b30dbe) (w 0x80442382d31561 0x4fc547880d0912 0x15ec0798117028a 0x10c19586df1216)) (q (w 0x245c359828711fe 0x213429b84c90db6 0x714482802d09ce 0x1b7c48580d910d6) (w 0x10e02280e1121e 0xb3c32f8e4904e1 0x37a453c81fb188a 0x2eaa079c32b0292)))) (q (q (q (w 0xd34605840d1306 0xe047cc8b22834f 0x1d5408e8fc3090a 0x69c08c8bab13ee) (w 0x302c66384f30c86 0x1acc07988ff069a 0x240448888af122e 0x36443581c5120a)) (q (w 0x38448786df1216 0x24242888907008a 0x3ce36d802d0086 0x8642bb8bab0949) (w 0x1ee424286db122e 0x3cc471807b0c26 0x71448289011222 0x1b7c48580d910d6))) (q (q (w 0x1142e180e1121e 0x10c4848511120e 0x32c436040f3805a 0x207c2bb87ad1056) (w 0x71424283e50432 0x69e35983b30772 0x3e645668f3f0ea9 0x1f3451189f918e6)) (q (w 0x77e35984210f9e 0x69e1d983b9034e 0x20ac0f0c63315fd 0x5943d68801084a) (w 0x71424283e5103e 0x10920b2c3b30772 0x142a0f0c80103c2 0x19ec2578c631c5a)))))) (q (q (q (q (q (w 0x78421d861b1f0e 0x31cc7538f990eaa 0x1f3c3818a2313ae 0xebc0b284210fb2) (w 0x69c48b83b30772 0xb42e18511120e 0x244448086df1216 0x114021890901e6)) (q (w 0x36443580e1121e 0xa1c4354043920a 0x243c48486b3008e 0x1a5c34c88ff122e) (w 0x242c021869b0d2a 0x3adc48b40438dbe 0x242c34d869511fe 0x24241f18a090dbe))) (q (q (w 0x10c299886b0a36 0x179c6e84045805a 0x7143a5857b160a 0x21ac02588e30092) (w 0x282436f890b0a66 0x10c28d890907c6 0xca023c911005a 0x24241f18a090962)) (q (w 0x14cc43581c50a36 0x1b7c485802d0086 0x14cc071886a8067 0x146c48486df1216) (w 0x374206cc02d0086 0xc6436989170af6 0x2074533868f0c7e 0xebc06c832b0466)))) (q (q (q (w 0x114023890f0066 0x21ac02581c511c6 0x146c2998a091212 0x242c016804307c6) (w 0x2bc54a402d8dbe 0x10e0398be08067 0x10c03983af08ad 0x11673982928087)) (q (w 0x11e2788f6d19fd 0x12e2d3843f0d81 0x245206cc4bf1179 0xd2c37e402d805a) (w 0x32cc14a8b3481c3 0x1c603883fa81c7 0xd1a02ac47500a9 0x2ed445b40f38d7a))) (q (q (w 0x89e2df8d0082cb 0x365a143ca891849 0x3e143df42a38266 0x5fc0bd82891916) (w 0x233c51c81bb02fa 0x2c405782a30396 0x24946c7899c85c7 0xc664678e9906b2)) (q (w 0xc764b281450f7d 0x137c27185270751 0x8342cf8c8a868f 0x162c2c88c8a86ab) (w 0xe0e0a38cc086af 0xe5e2cd85951915 0x174073c0e708f9 0x6ec1ea82af056e))))) (q (q (q (q (w 0x1efc0bf8147002a 0x2b40e58707032e 0xece0588397018e 0xecc0c883830369) (w 0x2b405881cb072e 0x18344924383818e 0x26741e7c87b0767 0x6d44a782a3063a)) (q (w 0x15940c88c8b1312 0xaf46fb41918ac2 0x3d21f8c9b5086e 0x11f2156c497055a) (w 0x267432e82bb01d2 0xab44c483f101d3 0x16402b887b124a 0x6a4151831d009a))) (q (q (w 0x64438387bf002a 0x2c405681cb018e 0x144073440782fe 0x17423480f481cf) (w 0xabc15b82a901ce 0x5fc00a84070376 0x64438381970f7e 0x31c05680b10396)) (q (w 0x24920c8c38312fa 0xb8c18e887b07e2 0x72c15482a7154e 0x26744be80c7015a) (w 0x158459f42b79312 0x21ec5dc83b287e3 0xece03f80e5009e 0x31c1d982b701e9)))) (q (q (q (w 0xd544ce838312fa 0x11ac23b83571312 0x2c40e583f11916 0x2a4462342b78322) (w 0x183443d82a30a56 0x259425f89251336 0x26744c482b70f7e 0x25f40c8835506ae)) (q (w 0x64605680b10706 0xade1ac859f0371 0x18344be81871955 0x3a64151892510f6) (w 0x5f44678c77036a 0x311c25f87be830f 0x14ac0b68a9100fe 0x2494306899b10f6))) (q (q (w 0x6c64678e990362 0x6cc151831d079d 0x61c1cb897d0362 0x15944c482b7133a) (w 0x644144817d032e 0x32405680af119e 0x2c40e583f11916 0x6462588458830f)) (q (w 0x284c08b8b631335 0x249474c81c5005a 0x15cc05788cf0322 0x26241cb897d0962) (w 0x61c4b780b106ae 0x1efc02782e28323 0xcb45c480c7062e 0x233c74c899b1d9a))))))) (q (q (q (q (q (q (w 0x2c41cb8357015e 0x2b40c8887b0546 0x5ec03f87be8363 0xd5c0e581b305c6) (w 0x21ec15180b1072e 0x3eda15bc0ad0322 0x322c14487bf0aa2 0x32406380c3035a)) (q (w 0xa8c05880af119e 0x646056819110f6 0x6c44928df91385 0x20d456285731282) (w 0x288c26784cd004e 0x64415b83191066 0xd5c4c484b1015e 0xe5c4be818712de))) (q (q (w 0xb9c5df41918162 0x322c14487bf0d7a 0x233c06480c70186 0x6b605680b1015e) (w 0xab44c48d8901d1 0x16402b892512fa 0x1efc0a28147009a 0x5ec14481171916)) (q (w 0x6e463b81bb02fe 0x2bc0e588cf035a 0x61c4b780ad0162 0x3adc4be40e98322) (w 0x2624151814710f6 0x3d4234849700ba 0xd8c15782a901ce 0x267474c89250512)))) (q (q (q (w 0x283a073c8cf06b2 0x20e46dd84251d4e 0x11f431f86c71066 0x1acc31384970afe) (w 0x25f42588eb71312 0x2b84151814710f6 0x116c07382811c9e 0x24941a48941132e)) (q (w 0x233c1ac899d1d32 0x1b7c4cd40e78076 0x6c675b8989035b 0x24940c3896f133a) (w 0x2bc07483591d32 0x51c43d897d119e 0x322c0bf81b50546 0x2b405881cb01ce))) (q (q (w 0x3a40c8818712de 0x6c443d40e7815e 0x6c64be899d124a 0x6c2154c29f1965) (w 0x5ec0da82a30282 0x25bc0e580e70f7e 0x3a640c880ad030e 0x233c05780e906b2)) (q (w 0x131419e810a81cf 0x6ac64582890f7e 0x6bc06480c70186 0x2c405680e901ce) (w 0x3052073c8cf015e 0x20c401640e98b32 0x64672b8f34830f 0x32ca0d7c64d161d))))) (q (q (q (q (w 0x15ec76f41b19756 0xab62c5855a8547 0xade34f85931261 0x305a171c5631481) (w 0xf2c20743178e06 0xc766348c668633 0xcf60db84790365 0x212a1aac4530c79)) (q (w 0x9dc31e4357879a 0xb8e29082e28707 0xaea1cbcee70059 0xb2062c237018a) (w 0xf3e5db83b38662 0x15ec5d881c50cb1 0x1b7c49789230d66 0x16fc4908aa10db6))) (q (q (w 0x235c4f34407976e 0x1bfc4f4440d87b2 0x1c7445987db0d9e 0x16fc1e784bb081a) (w 0xfb452c440d8d2e 0x248a206c5bf081a 0x16fc36f86611762 0x115e2df85dd08a7)) (q (w 0x82410384531b99 0x81e1e785bf08ae 0x115e2df8bb11da9 0x22cc44781a11a45) (w 0x176c73983a7089a 0x103410384570cc2 0xf3c2df84071b56 0x101e0ff802c840f)))) (q (q (q (w 0x134a206c1af125d 0x5f44ee44579406 0x39dc7dc888f08ef 0x340414482df1662) (w 0x22cc34b864f0ca2 0xb42df8ed51762 0x21945d785da892f 0x2ec431f8a8d08a6)) (q (w 0x247c25885bf1daa 0x2b3a229c4971242 0x714668892f0af6 0x81c229852b10da) (w 0x16fc76a8bb10c7e 0x1032103c4971242 0x62103c2070d66 0x8ec016440d8df2))) (q (q (w 0x114e28d8d5c8477 0x3a103c23b040d 0x152c68143a38746 0x2adc27844978d7a) (w 0x55c4e18006894b 0x35c43ec87311eda 0x7142d587cd139e 0x12b6000802c82af)) (q (w 0xb2262c68d1455 0x13c649184e38dca 0x13ce2b3855f001d 0x13c227fc1410fb5) (w 0x15ec51245478dbe 0x1df460045518962 0x15f466280690f1a 0x133451283750f56)))))) (q (q (q (q (q (w 0x1acc1c386150886 0x443643758aa2 0xb42a8c921192e 0x1d422adc4b10aab) (w 0x27e401685510af6 0x13341ba87a50902 0xc2f286b30ab6 0x247c1c385471252)) (q (w 0x15465468207124a 0x22b20c7c929031d 0x63c2adc86d1542 0x151c2aa86db125e) (w 0x63e2a88207124a 0x15ec10b89db07d1 0x1ec0e28a8d0c2a 0x151c2aa84b70ab6))) (q (q (w 0x81c49289290006 0x63e0c786730aa2 0x3b7210bcea90709 0xb420283e98ca2) (w 0xecc2a3818f11ca 0x39da0c7c18f11ca 0x13fa2a8c491093a 0x2e143ed44ff809a)) (q (w 0x13fc283868d0986 0x16542a88c3d06ae 0x248428d83cd0d2e 0x30f227fc18f123a) (w 0x235c7a8855104ca 0x1404357868d0982 0x146c1e684ff0a06 0x63c48e86971242)))) (q (q (q (w 0x39dc1c9891e89ff 0x105c1d783c9160a 0x395c3a845078832 0x13343d289cf13f2) (w 0x15562bd86b30962 0x11f4132804f17b5 0xe4c73b864f1cbe 0xdfc2aa891f1046)) (q (w 0x141c34b85e5081e 0x13fc36d892f0aa2 0x156e2a3818f123a 0x12fc2378ee31571) (w 0x22cc2708a8b095e 0x2c1473b891f0af6 0x156c1d783c90802 0x13fc36d892f0a0e))) (q (q (w 0x63c48e85510a8e 0x46c08f8efe8803 0x714509838f1ba2 0x21b42588b050aaa) (w 0x24742938533123e 0x27e40c8455b8af6 0x11fc14187cd139e 0x15541d7838d10b6)) (q (w 0x24a448f84b1160a 0x6462bd891d124a 0x81c2b08a01068d 0x223c25e891d0856) (w 0x150421581910507 0x1b6c497855b0802 0x63c10389250bca 0xa0a200c4ff0a8e))))) (q (q (q (q (w 0xa0e0c7891d0a4e 0x8f41c1c3830cdd 0x141c02782650dda 0x16842a8864f1cbe) (w 0x1b6c497881b0506 0x81c34b88230a4e 0x63c48e85470b46 0xa0e20084ff09ce)) (q (w 0x81c36d8d850b41 0x2a32283c5470b46 0x17942a885070ab6 0x63c48e8207124a) (w 0x100427f84e70a8e 0x165c49745078506 0x81c49285e50ab6 0x100427f8547031e))) (q (q (w 0x64449744018a0e 0x150421584010db6 0x63c27f82830a0e 0x63e2a382070bca) (w 0x137a0c8c9831979 0xf4c053420791b6 0x352446d42838c9e 0x10065008d430d1a)) (q (w 0xb216ec2dd0059 0xc9c01644ff9eee 0xb4372818e8a0f 0x151e2568876831f) (w 0xb22a8cf7d0059 0x78c202455594b6 0xb4198802d0d2e 0x7f457c8d6683c7)))) (q (q (q (w 0x2184169809704e2 0x2c6451187cf11a2 0x168c29b8d4f133a 0x78c4b484b10992) (w 0xb45808331130e 0x78c502802c83c7 0x3c942b841e38d2e 0x2c8436f899302ae)) (q (w 0x2fc087810d076e 0x267444486151f42 0x12c44d582f70006 0x156e4b4807b0242) (w 0x17742ab89dd1bdd 0x194433082890bb6 0x162e2df86971a02 0x2c3c26488e1114e))) (q (q (w 0x2edc19988850ab6 0x63c4c381e311fa 0x169e6b58b0e8ab7 0x3e740278663082d) (w 0x16fc0c782f7172e 0x13bc69987b28b8f 0x169c1bf85c7075e 0x4840f184b1161e)) (q (w 0xccc442818f130e 0x278a2e4c55b176e 0xbdc00185cf838a 0x2c042fbc7bb1356) (w 0x3e0c1bf8cca8bf7 0x1b7c3318993081e 0x23f4258818f0bca 0x39ba2fec98703c6))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c65d82590b8a 0x1d1c66685bd099a 0x288c4eb8c5b13a6 0x1c9c396810f021a) (w 0x3e0c2ba8b790e52 0x84c36f8993038a 0x13b423185fd014e 0x26ac17b80030bca)) (q (w 0x4840f188fd0962 0xebc1f1818f130e 0x78c47e818f0bf6 0x156c2e4899d130e) (w 0x156e5db8333110a 0x4842ad85fb09dd 0x63c5db8333110a 0x78c47e89870962))) (q (q (w 0x3ee47568b0e8ab7 0x3ae22dec37f1112 0x17262ad814f0992 0x172429685f71325) (w 0x23f42ad84b109de 0x63c4c3812103c6 0x10846578a468b93 0x288c4eb87d90696)) (q (w 0x1ca4398821b16ce 0x4347c18dff199a 0x34a42fb8463021e 0x264c0e2845916f2) (w 0xc2f283e30a5a 0x23f425889ab05ee 0x63c4c3812103c6 0x1cec0fa8bac8437)))) (q (q (q (w 0x43c7cc83e71976 0x1d1c7da8b19099a 0xc394872d1446 0xedc25889ab05ee) (w 0x12c42de84cc87cf 0xc122dec98708c7 0x1ebc38183671332 0x1f2c2c285410b7a)) (q (w 0x56c6a2810d1d4e 0xbdc00183e700de 0x1ec0c781211356 0xedc1d881e311fa) (w 0x14dc2d1898712d2 0x13240a785c90436 0x150473143b18ab6 0x351408684cd0b7a))) (q (q (w 0x1eec3d987311446 0x86c4b483b11386 0x12c44d581210b92 0x78c47e855b130e) (w 0x292c3e4421b831e 0x13b408b8d0b0763 0x26c423187a5139e 0x351c0df81c710c2)) (q (w 0xbdc00185410aea 0x264c258818f0666 0xacc34686f687cf 0x342c4d887c902f6) (w 0x2bc44538117075e 0x78c17b869709da 0x73c3d289cf0666 0x288c3e788d110c2))))) (q (q (q (q (w 0x12c40c7853312d2 0x261c2ad85311326 0x3882231c21b110a 0xc4c184ed8ea6) (w 0x741d8458585ee 0xec64d58e271642 0x15ac5218d050f91 0xc60783b10876)) (q (w 0xec64d8899305ee 0x5fc5258f010325 0x26c42c283670762 0x73c2318579114e) (w 0x1f3c74688d110c2 0x288c3bd8703139e 0x13244d587af0f4a 0x25a419981e311fa))) (q (q (w 0xf9c4c984b1031e 0x86c44285310a66 0x169a0f1c9870ab6 0x2c64266899d06fe) (w 0x2214299896903c6 0x156c4c384b10436 0x86e7a7819283c7 0x2c3a0f1c1e30059)) (q (w 0x8bc70643679eca 0xb464b81e28763 0x390c23b8fb887cf 0x194414482df1662) (w 0x238434b8d011f5a 0x22140008b0f0b7e 0xb40f184e707ce 0x1f221f3c6df1326)))) (q (q (q (w 0x78c4df8a4b042e 0xf9c47e802d0662 0x3a4c0188ae683c7 0x229a0f2c5bf03ca) (w 0x149c1e741e383c6 0xb210bc1e312f2 0x78c14783e7849a 0x139446d88a688c7)) (q (w 0x10541e883c9100a 0x111c676455b91c2 0x105c1c984478922 0x156c1cd880507a2) (w 0x25e429388e108c6 0x12f426f456b83c6 0xe4c2488ced0b0b 0xe6c40283d1082e))) (q (q (w 0x149c47084630ab6 0x156e2b581e312f2 0x111a2b5c52709c9 0x25e4204856b0892) (w 0xcda204c55b03c6 0x1384049869105e6 0xbdc20783d10f92 0x1a5c411828f031e)) (q (w 0x85c0f189790a4e 0x102620484630ab6 0xbdc19b828f05e5 0x2e143478823042e) (w 0xe6c3e480870d2e 0x118c0f189790812 0x23f210bc18f0ab6 0xbd40164409879e)))))) (q (q (q (q (q (w 0x78c14786ad05eb 0x118e47e8447879e 0x5b4774807f06f5 0xccc6f684de8ab7) (w 0x10ec3a9456b8a56 0xa3c61584de8b4f 0x2c322dec1e312f2 0x1bfc4ce8b1516b2)) (q (w 0x1cb43c689d306fe 0x1ec0ad87271776 0x34c22e4c64f0242 0x89c14482df0d7a) (w 0x242e4842b068e 0x1a5c5d888a90ca2 0x25a412388e105ee 0x15ac44281c5042e))) (q (q (w 0x32d44c3818f051e 0x78c4bc85bd09ae 0xb40f1828f1d06 0xd1e36f899308c6) (w 0x291c590834b1821 0x742ba8e271ce2 0x267462380010c2a 0x25a44d582f70006)) (q (w 0x16bc240848506ce 0x1cc44e9878d0fb2 0x2ac0ae87270e5a 0xccc442807b038a) (w 0x264c1e788fd005a 0x63c34b86df0d5e 0xdfc10b8969051e 0x25e41a384d909b6)))) (q (q (q (w 0xa3c1b340ab83c6 0x39d4678436783c6 0x1214393875313a6 0x3bd448d89df1a52) (w 0x1ec0e280010242 0xc0168333110a 0x267430a89ab05ee 0xd9c623801d0812)) (q (w 0x1a5c36f86af1326 0xdfc10b8969031e 0x25e41a384d909b6 0x294a055c0ab03c6) (w 0x291c73a8cbb042a 0x1f6469489830ea6 0xc30a89df0e62 0x191c4ce89ab05ee))) (q (q (w 0xd1e4b48121038a 0x78c4bc80ab0f51 0xd1e1a388fc86cf 0x2ac6ce818f079e) (w 0x1b7c4c981e3051e 0xf3e10b8367130e 0x22b4204c3330059 0x25e41e7888508c7)) (q (w 0xd1c44243cf83c6 0x14ac0c785231326 0x261c4bc8217079e 0xa3c0558d9d06ce) (w 0x1b6c055c44703c6 0x81e1038c4683c7 0x85e00788db0e19 0x35621a3cf13082d))))) (q (q (q (q (w 0x7fe2df8d1703fe 0x21e21b3c59d1a45 0x1a3c70643cf8dbe 0xb420282ef045e) (w 0x25ea223c3b30d2e 0xbe40f144d78dbe 0x15f4763840489b7 0x15ae0828c0b198e)) (q (w 0x288c6c48e4d13e1 0xbdc0018d8f1066 0x17260f185bd8962 0xf640a382351265) (w 0x17ee4fc8e5a8bef 0x17f62588e7d1065 0x180617b80031e85 0x18ce0c7834d0155))) (q (q (w 0x62e722818b172d 0x38a319c6db0c65 0x1d5a071c5e50c7e 0x338c0f08aa3042a) (w 0x20cc2fe870313ae 0x1a3c0718e5b1076 0x358c4b687b105ae 0x2e04456897b141a)) (q (w 0x1acc0168333192e 0xf3c17b80030d2e 0x63c22388f1131a 0x38e36f86db0156) (w 0xb21e7c1371871 0x12f46df45fd9276 0x1a346b284e08c93 0x3245d88f110d1e)))) (q (q (q (w 0x15a46e9864f0932 0x3b8c2238c4f07e2 0x196607181c7107a 0xb232ec4b10e11) (w 0x185432e88750cb2 0x170c223886907c6 0x9345f789fc8cbb 0xcdc20082a10ff2)) (q (w 0xbdc34b8a930a4e 0x12a42e18447031e 0xcdc2e48874866f 0x71c41e865d10e6) (w 0xcde071818f1dc6 0x38c19b830903c5 0x72c41e4309831e 0x2ac19bc86301f6))) (q (q (w 0x38c18484018db6 0x21dc223818f10d2 0x21a420080e28613 0x942200c447031e) (w 0x1bb433745c98af6 0xa846e9864f1cbe 0x2a4c29384a91516 0x63c17b865907e2)) (q (w 0x218c07d883d0b92 0x1004434834d005a 0x63c22380e30c5e 0x19662de88748803) (w 0x78c0c780e30802 0xc2643b85c30612 0xcdc1f88fbb1ba5 0x2ac431864f10d2))))))) (q (q (q (q (q (q (w 0x111c0c785bf19a2 0x38c32c80e31a2e 0x16fc66880ab031e 0xc2643b830910f6) (w 0x3da19bc1cf0cd9 0x22a404c84018cca 0xbdc34b85bf1a2e 0x19760718447031e)) (q (w 0x105c05583af1609 0x38c29980990db6 0x19b426d895e8cdb 0x38c0c7865d12de) (w 0x136e1848337039e 0x136a32ecb810059 0x3d8a26dc30908c6 0x1a5c2998b810cc2))) (q (q (w 0x199407a466d8b7e 0x19b44548b850186 0xbdc34b85bf1a2e 0x73c0718447031e) (w 0x1994073889c8ccb 0x38a073c30909b6 0x81401644db9ee2 0x2c5c1d38d6a8ccb)) (q (w 0x136c332820b0666 0x38c68b84470d2e 0xa2416f8d6289b7 0x210c223820b0ca2) (w 0x62a105c0e31a2e 0x340c35f86d70daa 0x814174865b098e 0xbdc105827b0c76)))) (q (q (q (w 0x38c68b85bf031e 0x62e21584270022 0x136c0c585ff1b39 0x63c17b86971152) (w 0x345c2df8309088e 0x14cc32e418b81c6 0x62e18486970316 0x22a4299839d1c1d)) (q (w 0x16fc68b818b0012 0x111c0c782f70d2e 0xb20c5c30901c6 0x3ec0f142059ac6) (w 0x62c479885704f7 0x38c0c7844701ce 0x111c13d88f281cf 0x25ba0c5c0e3031e))) (q (q (w 0x1b6c05582f908c6 0x62c42b84a912be 0x39c18480e3031e 0x38c3318d168317) (w 0x1772073c0e70316 0x2411386610416 0x111c1998dc31152 0xbdc2df80e31a2e)) (q (w 0x25f41848697031e 0x2ec2073c02d01ce 0x63c17b86971152 0x358a0c5c0e3088e) (w 0x62e4d8818b0d1e 0x370c702872510a6 0x1a5c01683331702 0x39c2e1830901c6))))) (q (q (q (q (w 0x2aa073c44711de 0x39c07186db0b92 0x62c428420b8c66 0x16f401683331b86) (w 0xccc45686db0156 0x39c184818f005a 0x39e071820b038e 0xbdc28d84c51b01)) (q (w 0x3c9c659418b831e 0xf1425a827c8417 0xfcc1ba806900e6 0x1e8410585a507f6) (w 0xc35989c10d8e 0x1e241c3861505ee 0x63c2f281e31066 0x111c434887f0c66))) (q (q (w 0x38c07384e7192e 0x289c3b280aa80d3 0x1c543b48cd10e9a 0xbcc08882ff0d1e) (w 0x9433d84b51332 0x349c58c88f903de 0x1a45118a1f18b6 0x63c17b80030c2a)) (q (w 0x111c434887f0c66 0x9607180e7192e 0xa8442581410ff1 0x12a428d83cd0316) (w 0x35bc41e802510e6 0x325c434863301c6 0x962012c44701ce 0x62c01e88730c2a)))) (q (q (q (w 0x1c7c16c81170252 0x85466282ff060a 0x1b046598631057e 0x1acc4e086c70f42) (w 0x63c17b80030bca 0x111c434887f0c66 0x2b8c3b889f913a6 0x325c3b989d70eea)) (q (w 0xf607180e709ce 0x391a012c02503c6 0x357c66e86ed0706 0x374c32782830932) (w 0x218c41e8d690c92 0x12ec055803d1ade 0x381443a86db0d5e 0x1a5c64b8869004a))) (q (q (w 0x38c0c7844705ee 0x170c31980e709ce 0x325c0164025805a 0x3382034c0e7007b) (w 0xdfc43a83fd0eca 0x289c21d8fb91f76 0x20cc41c8dd31446 0xa2436382df1662)) (q (w 0x340431f865110e6 0x345c7d68dab005a 0x1a443f887b0b7e 0xbdc00186970d66) (w 0x38c0c784471086 0x78c012863301ce 0x23ac1c388ec804b 0x31c1b081b880d3)))))) (q (q (q (q (q (w 0x38c7cd84d081c7 0x78a073c17b01c7 0x6e60c781118c1a 0x1034144420b804a) (w 0x11cc1138da70ca2 0x1a5c3eb8f9d05c2 0x3a7c463818f05ee 0xf442e3427b8b7e)) (q (w 0x23bc0008d1704f6 0xb479d80250416 0x9f62e38be484f7 0x3852141cc911331) (w 0x9f442d42e984fa 0xcce0378f488613 0x18a43dd87270e06 0x12c41a681211a5e))) (q (q (w 0x72c0bd819486eb 0xc2440384511136 0xebc425840f05d2 0x215425482a106ea) (w 0x2634478834d054a 0x3cec05586df12da 0xb413d84d70242 0x18020cac18f004a)) (q (w 0x1b6c0ca427b80de 0x201c7a28356832b 0x14040a381410b2a 0xf3417b8d810d1a) (w 0xa860c7818b0d2e 0x273465c8ca51d0d 0x234c0ad80ab00be 0x16ac3ec87cd0e62)))) (q (q (q (w 0x139c0128001038a 0x15cc0c581171b56 0xbdc6c0868d0a02 0x1a5c1e68f3b031e) (w 0xba436f82a085d3 0x6560168f3b032a 0xa861e88b850829 0xba624e86631c81)) (q (w 0x2b82184c00f1e41 0xbdc04781db0572 0xae6012818f029e 0x194415c860d0fad) (w 0x63c17b814d1762 0x226c0558025029e 0xba420c83090ad2 0x3e741e486db0b42))) (q (q (w 0x12ec25f84d90542 0x63c17b868d097a 0x2f1a0a6c6971e76 0xde440387d71e96) (w 0x1ed40f142a1875e 0x3cec7c08117031e 0x153c6ea889b004a 0xe6415080190ac2)) (q (w 0xf341e884e10726 0x940c783af0792 0x226a15cc14d1402 0x382466942e98ac2) (w 0x3cec248864f049a 0xe4c174801913d2 0x5040c5424d93d2 0x3cec012800111de))))) (q (q (q (q (w 0x3c2a1abc9e90732 0x82c1ab43c58c5a 0xd1c229424d849a 0x33740268549014e) (w 0x23bc3de818b1862 0x3cec012827d0002 0x940dc86971402 0x1b7c12682b9029a)) (q (w 0x520dcc02d032a 0xd1e224827d8922 0x13c1abce5f0029 0xd1c20784170726) (w 0x9340dc880705d2 0xb40a68a010572 0xd5a0a6c6df032a 0x182434684dd0726))) (q (q (w 0x9f20dcc5850d2e 0x6e4027841714ba 0x1a3450041b98b0a 0x6e47ce8807049b) (w 0x366c79d818f05ee 0x350c6cd880707a2 0x12f478986028373 0x9f626f84e50d1a)) (q (w 0x10dc0f142b98d2e 0x940c788ef05d3 0xd1c1748000868f 0x18fc79d8025031e) (w 0x134027818b014e 0x3cec15c800b082e 0xdf47ce400b8372 0x3cec6a18d9b0016)))) (q (q (q (w 0xa82005c18f05ee 0x350c00583cd07a2 0x65436f814d1b36 0x2e0168025031e) (w 0x139c3308f8d0001 0xde408388b10c0a 0x1a5c40387bd06fa 0x2fa083cf3b004a)) (q (w 0x25ec4c4807b0c2a 0x2ec405fc8f112ba 0xf741bf83a508e6 0x12bc34684bb09ca) (w 0x63c1d7810709be 0x41e6cd8f3b004a 0x1a5c26f868d0565 0x41c79d818f05ee))) (q (q (w 0x11445c280ee820f 0x139413e868d0752 0x226c00481cb188e 0x2ac1a682a510aa) (w 0x23c44bd81210db6 0x41c79d8025031e 0x4447c0414d8d2e 0x62e0128f3b031e)) (q (w 0x536083854d029a 0x65632786ff1e65 0x5345f284df097a 0x1bfc272414d820e) (w 0xdfc0c580be8373 0xf641eb84bd0372 0x12bc0a683af020e 0x1394012818f1e76)))))))) (q (q (w 0xa0c5c740bf89be 0xb436f80be820f 0x3e044bd40bf8016 0xa241758496829b) (w 0x19847c68d070cb6 0x62e11385bf0ca2 0x3ebc0c58d171135 0xf14000888a8373)) (q (w 0x2ac0dc889b038a 0x2fc36f8bb70db6 0x63c0168f3b004a 0x331c2b98fce8373) (w 0x474386b307a6 0x7141a683c5029a 0x2ac79d818f004a 0x27d8db6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412530502476195242009),(1,1491011),(2,720662262378012805),(3,3099350253504691224580),(5,136904701575369),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1121514519011074229),(17,1589817399853654021),(18,16711999512),(21,71949901207719210303753521090372108293),(22,180),(25,7674624745370176069774),(30,16711868569),(31,262472607989657013525521047569),(33,484616594847445934642466480918327367901189),(34,71334445677578613339562148),(35,3813808562814048273380929668880884341988835346),(36,761166618121920597),(37,14021110830164813267021),(42,126457260597391),(45,140203236565127),(52,7822320299544079278120),(53,10330559504839539302405),(55,10330559509787341668357),(56,99135754491495030840303621),(62,17114792032),(82,900812294652559497),(83,130857387475110),(84,15101247574),(85,139654688727166),(91,8117504253867792375965),(93,108313439338637),(95,1121523315573981397),(96,1216014784571498502),(98,71938096854073946101915783),(101,62871780364736985262334088),(105,113260906021007),(106,13023869716791220813832),(108,1031445275242733715),(112,213862125658167),(113,631416522096983577911708827793),(115,631416522096983577911708770449),(116,1148554259388358860),(119,7674566190327542120583),(121,986392784549593242),(124,948327659004252305221149712408),(125,4685909891718528180241),(127,9408947493957323702462),(130,3726679198787596525600),(131,402911936814955975608992307457888669081618),(136,9187518933553432158233),(138,8301940144665598804103),(146,257522661627167870578587910151),(147,2287643989510319243286),(149,139654822863034),(151,31435871776152142173732896),(156,1117016417478754461),(166,68917036823248722171969561),(171,29319919505390068025180166),(172,32038969437731422594195460),(178,36558151411977649267391562606741364870),(187,123160135106767),(195,2056376),(196,8265114239651527442579),(197,5050911796471960034277490628698293),(198,436893148481191968),(199,16711999542),(200,8215247437653889348821664032899104),(202,75264450855135321926574215),(205,172883715272965400055271010415038276583479),(207,9187455922190305001496),(208,122610311733388),(209,7674638251220450508936),(211,21103644623549401376742774254093221913),(214,15302664292),(215,1148554809681158270),(216,38387490355315692335022126),(220,1121523315305521308),(233,1013423728363749521),(238,2150190459327278674972664356052996),(239,172881056756109264811079190642355308011526),(240,123324453603624736397033538),(241,16711999614),(242,75264155698213596261949609),(246,15369609379),(249,160531382312964),(250,160535408844804),(252,1724948479425716256),(255,9187519006127508758625),(258,16711565465),(259,68916741670855888661446813),(261,136904700600407),(262,140202431127709),(263,1026915284316102788),(264,436899197473046560),(267,8043753310768690602117),(268,2576128494085509591271679747178528),(269,67708000314175095332642956),(275,127008962420909),(276,2251607453362558651177463149805572),(285,15504023735),(286,819750800968704134),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981128999046),(290,1035927981531652230),(292,31133566412661804285370376),(293,3800484190580992712745),(294,1022435876964737157),(295,99135754568056224505602065),(296,572010485298741280),(301,15906668685),(302,38387453524891685003911241),(305,16644030560),(307,99517749076105),(313,262470492148165809933201719345),(314,567511831393255470),(317,6288240255593688089911211380121622),(318,41376907169992315883784061922613567585),(323,103374594950229797806350343),(324,102266259734690),(325,1878068120527675443),(327,139649050722388),(328,257520848090864494397089906696),(331,108210667240147478122979360),(332,1396146124343336982),(336,4685791280266009529418188837019673),(337,4685909891720541372436),(338,279245718563242001),(340,61029741084711),(342,1126023616599310493),(345,74357461319984127709347974),(346,125907840344228),(347,1148538315999994006),(354,477408501623488528),(362,186922815889476),(365,631424986976031819071848169606),(366,1499315),(369,123709353992393),(376,381133865048022566926482104952647709884441),(378,1507492),(380,4685909891720541708343),(381,1040435979809603719),(385,31133049917338539434254358),(387,31435871731117794429165575),(388,8043730788922128744582),(389,8449626711987857039533),(393,1148536114828992693),(394,9408956488511255027847),(395,1950104272545177622),(396,7969930302377963323527),(398,58492928527080002236423593118987919380),(399,31132127499066211769253910),(401,12416639145),(404,75264118746180302954217619),(409,6288240261941323509721901778018326),(411,936832844864520327),(413,614092615434041915155766509718),(414,932349587209011350),(417,1108009767241474203),(418,228704928792601),(424,314473646274736963223181254703),(425,125906363785385),(426,130307430523052),(428,140200551743650),(430,1031425481885761669),(433,1144045709810942134),(435,9408879927867479441540),(438,80273342496835),(440,1540300898059345987),(441,628933990896997336276363714585),(442,314468809722822690777894035481),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(449,8781677114163687981231),(450,1040455773166313607),(456,462801633311871894194208710472142482882564),(459,1499289),(465,1031444175261311109),(467,954875284611965060),(468,1026932878649892996),(469,1026937276696404100),(470,1026937276964839556),(472,1108012517094187177),(473,16711622825),(478,108202698242201285713911815),(480,7261909808262209505806627541467208),(481,12027736546106405347334),(482,69820151992636553367388185),(487,972895730905170073),(493,1035945575865450695),(495,1035941177416278150),(496,1035945575865442438),(499,1343635),(500,9187518979738827038817),(502,1121514519010779269),(503,314468810091798113996593709081),(504,120410818740381),(510,1819664814458044492),(511,990909030104375495),(512,8818480503926320889992),(513,3449113),(514,101167217885353),(515,15369314469),(516,16711622809),(518,74357276762474696936931475),(520,65289853509024612403519621),(527,75264118773201901591314632),(528,193520556703769),(529,140204377366732),(530,15053020595190753755202),(532,923326993851793540),(534,4685896380920115945494),(535,932334193106534532),(537,8302025743298780012704),(538,986377388634980484),(540,1040457423105220809),(544,1148555360443424943),(545,4501460464282242752585),(547,16711999657),(555,180875367579668),(556,3579091736498885025817),(567,7785431311701242953865),(571,112713163825309),(573,9408807865323961450646),(583,8302003220902126739618),(589,8449622213886123122823),(592,8302034753247350726816),(594,3579091736498079531030),(598,1026874047126118425),(613,208915397189701),(616,9408654724793481052317),(619,136903559741526),(625,2039991),(629,9408879935014238273736),(630,6490633543660572011995913401999392),(632,136904230830134),(633,1013431426018943109),(636,77078245444445487419154622),(638,262472306053458114634320543810),(639,16711606425),(641,999917878962077846),(643,16711622839),(644,1013428127551529110),(673,20937430271891785886033951411335774216),(675,8412679151501206798377),(680,136905708208311),(681,628949409239668492462915649722),(682,1507511),(683,9076816015442857910427),(684,9372053999211693621403),(685,534853873785734690390368469137),(693,16809287276797834588440616862252800769351293059104),(694,123160135106716),(696,31435797944143150066507784),(707,257506036793998641153001570312),(709,41377069436698296342542279299931848861),(723,14942785995908504469570),(730,1012738016197838503595624103961),(734,572010484829167671),(736,15436906723),(740,572010484828979232),(741,4685909891718998056985),(742,41407996965785061592080406),(743,8782545830989163036153277271318553),(745,16644833407),(747,75264745530076767558377497),(748,8781681617762845589669),(757,9076816019291618295955),(763,1040453574143058055),(764,108202919607636518232317959),(765,1860056473280561207),(766,107606942560391631863455812),(768,93695662009130803683049476),(771,1031423831812808851),(773,13208364209366676987945),(774,572010484828921881),(781,1531270608053706825),(782,314468205850073573737623715848),(787,572008835561480217),(788,15237402456538739040278),(789,12544240881519320178708),(798,130307430383788),(802,3547433),(803,3579060206902842753046),(804,120411020501149),(805,1648386740299874350),(812,64078676821784238792040472),(814,136905708208281),(815,9371981930071911170222),(818,15369347237),(819,8523413693781125963953),(824,67103315912816914985099409),(830,1927607717301207090),(850,127008962617485),(852,1012719580079089380500709834777),(853,1144032512986611838),(859,1720444883154198590),(870,311992929939422362203222278210),(881,1751936540138848260),(882,16711606453),(883,279245718563225617),(885,1441205211233648665),(886,833265998501306502),(887,9076798001594171441302),(888,1823994134176776196),(889,3318039),(890,1842008532686258180),(891,945855437886111891),(893,135802035544228),(895,1031444175731146949),(896,26374651950),(897,3547447),(898,477411250738151442),(899,120957017759891),(901,3318029),(903,3318031),(904,102266460979345),(905,3547409),(907,3252501),(908,108202698242201285109932073),(909,120960709206169),(912,25994340335139282386731012),(913,186922681139219),(917,68010047306130620176113817),(919,3514649),(920,3547417),(922,3318043),(924,3252517),(926,3350821),(927,14093884496543895789647),(931,3481897),(934,14352044320389790793794),(935,14499618272979467206722),(936,14093884496543828656206),(937,14942340130748496445506),(938,27112849454),(939,27448393774),(940,15237560095721782919194),(942,1878052727767605274),(943,12618036865012607426579),(944,1108012517094318255),(946,1585336894332985417),(949,25503309946),(950,31434358922440823179313160),(951,80273342496875),(957,3547457),(958,3252551),(959,62870636653085369849487496),(961,3252585),(962,103669226418631032005124134),(965,1031425482020004013),(966,3481929),(967,89464311009554755215458329),(970,572017632325910553),(971,14610298737421724516418),(972,1945622115810689074),(973,3318111),(974,262472305868950137102397882384),(979,10330424401798990340103),(980,136903627808964),(984,4685864854624353722423),(988,31435650338658765257310216),(990,756685010740740136),(991,1026900988382969956),(992,32039670540121858879045636),(993,900800198816596040),(995,954843394345042004),(996,1143994578694602878),(1003,963850593599782998),(1005,819735405523927094),(1006,1035908187637710950),(1009,74961370638297153993244804),(1011,2924897),(1013,13245230645675735433224),(1015,3449191),(1020,684627416702812184),(1027,1008886589873487968),(1028,69521204585161854402232454),(1031,1265563178176782358),(1032,657604719426961424),(1033,1040455222470844551),(1034,8449581680390435315848),(1035,136354073264332),(1036,8449622214435878797445),(1039,841831266384576189692098322438),(1041,1121531561441304760),(1042,84122774044726),(1044,108202698242201285109817351),(1047,1585320400316006417),(1051,446468079780808867878660240621650149703686),(1055,10805780496),(1056,1121513417351659673),(1057,1335320),(1061,972891882211819653),(1069,68916741666351189388239046),(1070,103064763508823717417771046),(1074,1720444884026662999),(1079,548888),(1088,99139259480959275338375193),(1091,9076798001593970114583),(1092,9371972920119111884869),(1097,11806353090425982885913),(1108,4990064567660894311008860789604486),(1112,1108012516289085603),(1114,1108005919353659542),(1116,127001042673703),(1118,1031445275242807497),(1120,74960779977662785447960598),(1121,186923084324932),(1124,136354543165644),(1128,193520556646417),(1129,1860056471401062422),(1131,74357461319984127709347991),(1132,2576128492272046993798198600974340),(1133,995412629462950021),(1135,10367642179909597126688),(1140,3136252754899148914708),(1148,1531279404750774345),(1153,3136252754899148898312),(1161,12618144960200965808201),(1165,31435650338658765123092488),(1173,490950640211165230),(1176,9076798003793396162710),(1178,1121518367436087446),(1183,126037305911852930515509316),(1185,6789122479183771533328),(1187,9076766462650938220725),(1188,1116979029653635204),(1189,262472305868950136002550710288),(1190,31435871731111196889497625),(1193,136349240836228),(1195,14647012062339038109700),(1202,117110270566547),(1210,107598235323386772274356229),(1217,1585320400316342304),(1228,32038969437725924901666820),(1236,10330568516986596392967),(1238,15089828501747556081668),(1240,101165338599559),(1241,6896281735733863701920086403203078),(1243,2892057),(1244,32039670463543069605273606),(1245,101167217877125),(1246,9076653869361651949718),(1247,101167217844357),(1248,210015244501054),(1250,1711554782625964100),(1252,3416421),(1253,28412966809682178847457288),(1254,9408812373322977894601),(1255,3383639),(1256,2810185),(1257,3383607),(1258,8043748802220925706402),(1259,3416445),(1260,549498534677430304),(1261,4501460470880117825568),(1262,112713163579546),(1263,10330505466592283009046),(1264,11806353090425982754833),(1265,8782545827966774614565968322756633),(1266,28412966877236173258014740),(1268,118761551593619),(1269,38387453520386983515840553),(1270,29961965646353279914391515904291907012083186728964),(1271,138003475005653),(1272,186922815889428),(1273,9408839395470833500310),(1274,1148536666665402521),(1275,26575978542),(1276,3383679),(1277,3137917),(1278,87971467518092),(1279,84122774044758),(1280,972894631594893445),(1283,13208364209916567396422),(1285,119302649348120),(1288,7674552683927042113669),(1289,3579091736498884837398),(1290,3137889),(1291,1724931989905735712),(1292,12416393256),(1293,2109625644049759195789689912344598),(1294,1148519072331514006),(1295,15385052987366054633508),(1296,1148519072331612310),(1297,3416405),(1299,3514721),(1300,2892097),(1302,3449173),(1303,68916889267328125742186696),(1304,589329277375936477927898816520),(1305,999917878962102407),(1306,1720444884831944759),(1309,16577396917),(1310,828748653367836808),(1311,3456788389487519510242689031360460580903395346),(1313,120956816400531),(1314,136903694672041),(1315,3911115110478942584878),(1316,77078245372370848803291298),(1317,12349513875),(1318,7933005284632488460420),(1320,7969880750134456926341),(1321,257520847315988636266026811417),(1324,1031448573777313925),(1327,119307279974472),(1328,115758705980227952252215369),(1330,9076770979996205916295),(1332,8191340761509577040022),(1333,210560637861920),(1334,1031441426146336915),(1335,123709488152729),(1336,3383655),(1337,8523224521153614848135),(1338,1148553160883421371),(1339,7932928714644005372054),(1341,13134550210374361784393),(1342,118211795820677),(1343,7969930301278451204229),(1344,4501473983878291660877),(1345,62870636653085369849487502),(1346,968375087236694163),(1347,136900472979496),(1349,972894631259349149),(1350,136901412503606),(1351,29319919505397767626555414),(1352,972888030699503761),(1355,25503424620),(1356,136903425769556),(1358,1121512867863625752),(1359,136899399237656),(1360,136901613240344),(1361,1396185707164614694),(1365,1031448573777617060),(1368,6789194545579271790725),(1370,9371909852130196578344),(1372,3579091736498885148704),(1375,274854729019115366590001463342),(1376,123709488177287),(1378,3449175),(1379,135805055565988),(1380,1724930340168548422),(1381,3449161),(1382,222109872504895),(1383,4686022494356415168544),(1384,257520848090832965900962103304),(1385,1441221703438303264),(1386,8302034753247350751377),(1387,3137847),(1388,38387896201690914952200230),(1389,999917878962077849),(1390,136901480063140),(1392,76774980719648480066453646),(1393,3449129),(1394,2695479),(1395,9187509997278986576008),(1397,1878058225996832845),(1398,125909249663172),(1399,1117016417478811854),(1402,945853788819996819),(1403,3121495),(1404,1143998428126150782),(1405,26297162157932335384018966),(1406,1026939476592099475),(1407,25502253147),(1408,139654687866976),(1409,26297272838396777641328665),(1410,572010484829167686),(1413,1148555905367113890),(1416,257515709381291302889053274120),(1417,8302007711854417354902),(1418,99135643779503741924089881),(1419,1121531561441165465),(1420,1531279404348096585),(1421,193528073035808),(1422,67102983902946036691419280),(1423,8449626689442901827604),(1424,1787965337157812228),(1426,7674638254518985392264),(1427,314473646274736963220564008998),(1428,549700692219197857197966205078),(1429,1121531560635859097),(1430,10330613552982870114321),(1432,9076816018191838306482),(1433,59379332571156),(1434,74357719596934550942761128),(1436,9076870067985174544455),(1437,99135717629532080812924953),(1438,8412616117598292582454),(1440,2150175607069896720337864199553028),(1441,1121531561441042585),(1443,10957834409676634619940),(1444,2109610781212800197153784948989960),(1445,972878685119127702),(1446,8707655931444088512657),(1447,255041945365640247503338283028),(1448,9076811516241478590614),(1449,1860056471401062438),(1450,990904628702060689),(1451,990879889489010821),(1453,609126650177158998776142250116),(1454,756683907134595081),(1455,436889297707237393),(1456,3579028655863706583048),(1457,1121500773102297238),(1458,3800484194429417726025),(1459,18740379517029239962648584),(1460,2793753),(1461,1265558230038773780),(1462,9076770979996205965513),(1463,1265559329550417942),(1464,4990042280206309504225031604084886),(1465,1148555359906676919),(1467,139654687866934),(1468,3136315805293932101652),(1469,9408965512754617868478),(1470,1148553160883396798),(1472,1121531561642467481),(1473,118761685950660),(1474,1108012517093875847),(1477,136903627808952),(1478,69823731201487537983512728),(1479,89464347903039054343880729),(1481,7674638264415596716168),(1482,210019539738718),(1484,74357719596934553090506952),(1485,1121514518205604009),(1487,2810153),(1488,1035927981732978822),(1489,2941239),(1490,31434358890913976117501960),(1491,13134536697924534214661),(1492,69219342092158518741434525),(1493,4685972950911753486402),(1502,13208765030283403345958),(1503,1126004372998078621),(1504,7969930299079226622021),(1505,4501460464282242752580),(1506,124806919266468),(1507,15503483006),(1508,1040457422433992870),(1509,99135754568056224505733137),(1510,255041945254959779763485745174),(1511,67102135271651103778979985),(1512,515043811359164434478686937128),(1513,1040432131183337622),(1514,16644841598),(1515,8301827554674377588872),(1516,990882638469505157),(1518,8781650092566125265041),(1519,3800484190580992712726),(1521,125909249663177),(1522,1121527164602982598),(1524,1121515066753286297),(1525,210015244632126),(1526,140200014946457),(1528,118211795779737),(1529,1040442027190591623),(1530,136903627710648),(1531,8782540868951955669640180626825224),(1532,31133566403654604560826376),(1534,118209647976595),(1535,936844940499099788),(1538,9076811514592278274198),(1539,7969961828125110313095),(1540,210562987048992),(1541,572010485097414688),(1542,1585336894333083680),(1543,1396163717401862163),(1544,1396149973036507155),(1545,38386973864499874327953428),(1549,886471457437845056170932953120),(1550,136354408882380),(1551,62870636594536924620849285),(1553,99135643833552435346219033),(1555,972888033719361671),(1556,31133566403654604560670725),(1558,3137817),(1559,13023973324872827199510),(1561,68916889244808477934878877),(1562,3113067),(1563,120960709206217),(1564,972895730905170070),(1565,9408965508355497582782),(1566,8523368657784785150088),(1567,136354073288905),(1568,136353871487108),(1569,1720444884831576111),(1571,8412688192243150422148),(1572,14094708658021262041135),(1574,1117003217700716560),(1576,8265136754348713410696),(1577,210015244501039),(1578,7932955736241568268438),(1581,229254953082957),(1582,1148547662855405744),(1583,124826092322162294569361431),(1584,13208337187768711176199),(1585,1396172513025081391),(1586,10330559509787811454981),(1589,936859236566106183),(1591,968378385771675814),(1592,210015244607582),(1593,102762605759835960454053894),(1594,1148544913740849353),(1595,8191210155471317213326),(1596,120960709206212),(1597,99135754491495030974652441),(1598,115465402853049207104331808),(1599,1616826354777866278),(1600,3099350254604404178948),(1601,108312969494662),(1602,10330505466592283009044),(1603,51509735027119074550266493384966422532),(1604,10920940888539839766533),(1606,1711567977705144396),(1607,1148555359436914878),(1609,208915397386317),(1610,10367538570177045381128),(1611,136903627546777),(1613,986405427121201292),(1614,8265123248502197600412),(1615,37887298265750795507885342006801834129),(1616,136902620463176),(1617,10330613570575056158737),(1619,932341890627543180),(1622,59485508650031222213458178638443257922),(1623,1711554781082427469),(1624,32947139744651717431099458),(1625,61029741084718),(1626,136903963369685),(1627,7674638256168252850309),(1629,222108462751785),(1630,122408425186410819356295234),(1631,127008761110703),(1633,74961075566961964667256977),(1634,119688342092277903713206338),(1635,4686022487209387999264),(1636,123709488275639),(1639,1531279404347629573),(1640,140204444541154),(1642,12986944728737324933137),(1643,1035950524204638342),(1644,7969898764533436194949),(1645,756688860172288040),(1647,125907840303268),(1649,1878068120661958733),(1650,4685936918815998140441),(1651,7969822190145161535621),(1652,136903896260761),(1657,136354541854775),(1658,65289410679062307825459240),(1659,972863841443651719),(1660,972878684849627145),(1661,972878685320454279),(1662,972895729361354905),(1663,262474421489161483201370275844),(1664,125909249466541),(1665,9224493560170953719986),(1667,129757876101284),(1668,4685936918815998386249),(1669,6789122479188201316485),(1670,129757876101316),(1671,824251100920053800),(1672,9076770979996407218326),(1673,9187455948035270967336),(1674,8449613206687674122437),(1675,1121527164602982497),(1676,255044968012293734397450125334),(1679,123709488275613),(1680,1035925232349929606),(1681,8523395679932774629508),(1682,7969961830873688367239),(1684,436899197472735254),(1685,1531276106215890964),(1686,1031448023216103557),(1687,12617964804669589348377),(1691,1261061223655587860),(1693,9150409315510222209156),(1695,9408839381174900383916),(1696,123709756711065),(1698,84628017435285879810891796),(1700,1108012517094449353),(1701,1148544913740783817),(1702,8301967182757513920662),(1703,125906229469337),(1704,140202162692249),(1705,31435650307130816536387592),(1706,1031445275377049733),(1709,1031443076219551945),(1711,9076770979996205965462),(1712,9408965501757622247605),(1714,136903761764530),(1716,118761551708365),(1718,7563957791726800871560),(1719,1441205211233591313),(1720,1540282755445891091),(1721,210015244501047),(1722,12618036865013211799574),(1723,255046176163273530137538510873),(1724,1031448024223228109),(1725,68010268698602297355378833),(1726,999917878962151559),(1727,1121518367436087431),(1729,9076838537839242788999),(1734,38387195238940657974698025),(1736,999887088273317903),(1737,74357129229057803783684231),(1738,1396163716931960851),(1740,68010268680581851062206621),(1741,120960776315027),(1742,127008962543780),(1743,8302025743848468717728),(1744,1071983719337238694),(1745,8302034751047790600349),(1746,1396185707164614678),(1747,127008962617545),(1748,38387453493361538668937248),(1750,170979897286676),(1751,8301863581822666064008),(1752,140203236565158),(1753,7969898751338826875013),(1754,1148518522240155798),(1755,4990062091780815168226278605471766),(1756,71637267500358471861739718),(1757,1878068120527716429),(1758,9408654726442077364369),(1760,959364587702108307),(1762,1148548762367180998),(1763,140203236311206),(1764,119311306506264),(1765,572016532814282784),(1767,8781650092015966797969),(1768,572017632325910560),(1769,981897982155882520),(1771,7416370328338242347144),(1772,10330613552982870097937),(1773,8302034753246813823129),(1774,108097937136992260),(1775,40877614983828106289944744062851145801),(1776,136349710737540),(1777,1121513419298078873),(1778,1148555359436914863),(1779,107598235323386772274618404),(1781,1261030437329993745),(1782,116010826244260),(1784,125908511531209),(1786,1008890439305035872),(1788,3210030736638981873668),(1792,38387305910397901178683438),(1793,124809335447748),(1794,1121515609998917656),(1795,3911007006491806842884),(1796,130855843766437),(1797,136904231075936),(1798,1108012517094187174),(1800,1008926177124515936),(1801,1121523316176773159),(1803,99135754568063921825587268),(1804,1022632168259496368033604354070),(1805,115154243070420634778779670),(1806,999917878961954963),(1809,8191327264454791602311),(1810,108099036849946628),(1811,119687567288493311217205314),(1812,11806488217656794357777),(1813,262470492295739760873408970758),(1815,124807321968794),(1816,1108016365720846471),(1817,262474119257666047147497807878),(1819,1544748417559986184),(1820,13208422760010325221414),(1822,1010197459362780702218998349890),(1823,14647106643980540108804),(1829,8296352310013454361379438493581316),(1833,1531279404348096589),(1834,160531382312981),(1835,14094852773211485651023),(1836,4665484110048257434146167671890056),(1837,1720444884832075831),(1838,732948758679150140506897448964),(1839,127007486189734),(1840,41376866595266262354723307043678396441),(1842,609138439122577824249869156520),(1843,10920940892388331790341),(1844,7305658333200229924999),(1845,140203236565190),(1846,9408695262138332397718),(1847,25502253107),(1848,99135754523020228232028167),(1849,116561655931021),(1850,222108462866487),(1852,1035947774888738918),(1853,9408879910273146044582),(1855,837764099563708551),(1856,972878685320454167),(1858,7416419867933875028103),(1859,981897982156013608),(1860,77078282337941328869294242),(1862,12617964804669790674951),(1863,10805780576),(1864,92369782513704),(1866,10330320810210796642311),(1867,1607840598013395017),(1868,105015642783906),(1869,57430433499270498303000721),(1870,1117003218775326857),(1871,1031448572972146821),(1872,129661980063560699528552469),(1874,136351724003460),(1875,15089819494548301324294),(1876,15235219637),(1877,1071983718800367782),(1880,779210707002671237),(1882,136902620217416),(1884,9187455947488468992152),(1885,2150158272886700134584116373004294),(1886,936844940499099784),(1887,9150575965739267915933),(1889,67102135271651103980306574),(1890,12986944728737727643665),(1892,9408843893572164190248),(1893,10330568516987066195975),(1894,9187302803108221173913),(1895,15975348768584748933125),(1896,9150274191577006022788),(1897,120956816408729),(1898,136901412257846),(1899,9076870067985174896847),(1900,1261048029516038161),(1901,7859249834636969451655),(1903,3579091736499086163988),(1904,31433842382079911780335633),(1905,85772108308513),(1906,972891882211549317),(1908,7969714099905612619909),(1909,1724912745834659862),(1910,7969822190145161429046),(1911,589330793846625478553500041397),(1912,1022421581367271574),(1913,812120100794327292644304298005),(1914,240186664672854735527751106568),(1915,124809201172684),(1916,38387305919409498479935534),(1917,3579028655863706599444),(1918,1107986675685154966),(1921,8781663611061588770958),(1922,84628386433217748785111057),(1924,209532476579076097262489927274766480672481050542415890),(1926,1261048029516054545),(1927,4828673498901657855899708563868053727231492100),(1930,1031448572972007557),(1933,1117002668414541833),(1934,31435871731111196889522201),(1935,3800421132487614603289),(1937,12618036865012607639574),(1939,1441221702901375008),(1940,1441182120482775072),(1943,6490685541978626338274668043378720),(1944,1507491),(1945,9187519006129992007815),(1947,7969822190145160937488),(1949,1121523315305259177),(1950,125908377215139),(1952,972891882211803271),(1954,119860794826885),(1956,93696436970540283088519172),(1958,1144014372185038888),(1961,1108012517295775942),(1962,4990044759108665712519609887031430),(1963,876598),(1965,135802438246557),(1966,137455463973027),(1967,74356280566225577106915463),(1968,25994340335148078815395844),(1971,9076820523440800456902),(1972,1148544913740849359),(1975,1031441425005715589),(1977,999917878962077875),(1980,1121512867729973332),(1981,257520848090801439051752808456),(1982,1121531561642483893),(1983,136903425523796),(1984,68916667739741308687400985),(1988,32519593511682692551360845382074989714353766473749),(1989,462801633332181543617028386059181816881218),(1990,15839568035),(1991,75264044945690460454854788),(1992,1121476580557750398),(1993,1035942826683719814),(1994,1148536114761842854),(1995,257503921063106825663432237064),(1996,14942245541958624911366),(2000,250090185208498719256916205588),(2002,14020011941960398577737),(2003,7895967656007152246870),(2005,1121517267991568568),(2006,127008962699471),(2007,123160135065756),(2011,945858736420995219),(2012,127008962617540),(2013,8523427206229543993549),(2014,5172623584951930333818784113606856),(2016,999917328870719671),(2017,14647043593583743614985),(2023,1121518367436087494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a413b83551cc9 0xa0e3278603166a 0xbcc623803709c1 0x3844141868f0d1a) (w 0xbdc79d86df04fa 0x340a13ec697031e 0xa0417084bf0256 0x193c7188b35100e)) (q (w 0x1a5c4788e611c22 0x16fc012818f05ee 0x345c327818a8257 0x1b6c357827d0256) (w 0x15a436f8f3b0d2e 0xb405f81b90ac2 0x447940bf8016 0x128c6bd412b9312))) (q (q (w 0x6e646b85028317 0x9f610483a31b39 0x3c2421284811b51 0x302c17b80030d52) (w 0x1de479786ca8507 0xc393872f13f2 0xae60e2834d05ee 0xae44ef81190505)) (q (w 0x3aea15cc1c5069a 0x1ec422183b70afe 0x3e8425883750c4e 0x26244b6898d11e2) (w 0x534359860d12ba 0xba617b802d0006 0x13f20dccf670371 0x23e472d82eb88ce)))) (q (q (q (w 0x1e1c5118aeb13f2 0x6e41d78b150f12 0x139c17b80030ae6 0x6e630a83870d66) (w 0x1e7421281c10d51 0x23e458a8c2308ba 0x1cc45118aeb1596 0x35cc41d8833106a)) (q (w 0x23c41c386150372 0x1a5c4ae896d131a 0x63c17b80250006 0x1de414c86ea8373) (w 0x1c9c397895713a6 0x109469186a9003a 0x15cc2be8cc5148e 0x1acc0828c0b198e))) (q (q (w 0x23ac4768f4d038a 0x6e400088ab11ee 0xc17484e70256 0x9436f80bf0016) (w 0x1b6c05582f71e76 0x348a0dcc18f005a 0x198468381e70412 0x2152174c5731a2e)) (q (w 0xc408b81a3054a 0x24c4334866b1ce6 0x82413e85dd1b3a 0x15cc7d685bf1a46) (w 0xba41a688f11196 0x3cec34b80250dbe 0x68e36d80ab031e 0x3ee422681a11135))))) (q (q (q (q (w 0x9f47088d230d4a 0x1cc41998117116a 0x23c46b9883b0e06 0x1b7c465896d131a) (w 0x63c79d80250d2e 0x68c7d686db0156 0xba660486ca8343 0x68468b863f0f29)) (q (w 0x1b6c05580250346 0x345c2c588988343 0x2ac0c780250c1a 0x68434b88b10db6) (w 0x2fc016800b0372 0x226c2c58be48347 0x26344788375075e 0x22c40d1897b12da))) (q (q (w 0x1b6c05581b90342 0x3cec00580bf0dbe 0xb4012818f0d2e 0xc147098d2e8017) (w 0x20ec41a8703158a 0x94090834d1cb6 0xc5c41d40bf831e 0x4841a68e5b017e)) (q (w 0x3ae205fc18f004a 0x6860058025029e 0x2c0a05fc6b3017d 0x2f9430283af0426) (w 0x2ac1a680bf0c7e 0x14b44b6897b19a2 0x940c786970342 0x226a0d0c5bf0016)))) (q (q (q (w 0x3bbc31a8e1102fe 0x13dc15782b1037a 0x181459a8b8d09f6 0x63c17b869717ca) (w 0xb40f285bf029e 0x9400585170a36 0x3ee423b889a8347 0xa2416f8b311c22)) (q (w 0x68c1138fad0ca2 0xb446585bf0d2e 0x6860d0800b0a2e 0x23e458a894b1845) (w 0x20d45118aeb1596 0x68e30a83871066 0x1a5c301868f1ac9 0x3e2a0dcc02d0016))) (q (q (w 0xfdc3c48a2315d6 0x18fc23381b9075e 0x139c3598d731cb6 0x68c03d8615070e) (w 0x26344c488f10382 0x2c28d851712ba 0x63c17b8003004a 0x221c5b341a383c6)) (q (w 0x29c30182130d1a 0x1e9c6328e068373 0x1c0c3988f271822 0xd3417b80030ef6) (w 0x15cc31f81b883cb 0x2c546b98e5b075e 0xd340f287911076 0x68c36d80ab0d66)))))) (q (q (q (q (q (w 0x263434b88f100f6 0x262428d895d070e 0x940c7800b0a2e 0x1dcc62d84fc8347) (w 0x119c659829b15a6 0x20ec47c8d731cb6 0x1acc17b80030f5e 0x9bc34782668373)) (q (w 0x26fc4038235070a 0x1dec1b582bd1496 0x263427385e50372 0x7f455841b9869a) (w 0x2ff41698a73100e 0x6e40e0889b10aa 0x68c19886db0156 0x25740168025031e))) (q (q (w 0x2c28b89890a36 0x684005851712da 0x1c0c6088a3e8347 0xbdc0018e5b1076) (w 0x8f20dcc34d0d66 0x38cc700803b052a 0x84c182876319c6 0xc2f2863f014e)) (q (w 0x16041a686b305ee 0xdd40dc83af0afe 0x23c436d80ab0c4e 0x63c09083e3131a) (w 0x2f0a0dcc02512f6 0x18643fb874f071a 0x1acc31385810afe 0x78c25882f70006)))) (q (q (q (w 0xf8c0dc82470092 0x263429b897b1312 0x940a7818f0bca 0x1b7c0d181a10016) (w 0x6862dc8db68093 0x2e9a024c0491efd 0xc047a481a38cf2 0x20ec41987031392)) (q (w 0x263405f8e5b1312 0xd3435980250242 0x85465940bf831e 0x18020dcc703060a) (w 0x1a0d1c3010346 0xc33d82d91d1a 0x6843cc400785ee 0x29ec3ce89ec8343))) (q (q (w 0x1c0d086770972 0x1d1c39780431a8a 0x1fa40d187670ed2 0x18540dc87910f76) (w 0xa9417b80030bca 0x1e03d863f0242 0x3d5405184691d79 0x39845f28e31166a)) (q (w 0x6fc00389890b7e 0x215405f863f1462 0xd342c0857f054a 0x1b6c05586b30c4e) (w 0xbdc34b88f100f6 0x2634264802d029e 0x25ec090852712ba 0x148c0c780250a22))))) (q (q (q (q (w 0x1012003c00b0092 0x1a5c01683310762 0xb400383311d52 0x3ca021c20b000f) (w 0xa2425e82df0686 0x345c4548651032a 0x231c7c085bf044e 0x63c17b86970a22)) (q (w 0x1c005802d004a 0x3ccc1a189dc8093 0xb7c5988fad002a 0x194401682270512) (w 0x940a785371a2e 0xf8c00385a30016 0x2efa05fc5bf0d2e 0x12416f80bf0d12))) (q (q (w 0x89c14483e30086 0x1c68b8651005a 0xde41a1810a817f 0x2fc15984f509f6) (w 0xa2416f8b3104fa 0x16fc0c782f70d2e 0x14dc7d6802d044e 0x940a780430092)) (q (w 0x19441f185a30016 0x367205fc0071a2e 0x340f381ed074e 0xf8c0218049017e) (w 0x1de46218ad2817f 0x1aa4393872f13f2 0x331c2be8a47084a 0xd3435981051816)))) (q (q (q (w 0x23cc47b88ed038a 0xb400180bf0002 0x63c17b8025000e 0x1261f180430092) (w 0x274c266867b1545 0x2fe39487271446 0xb2024c04903c5 0x1014003804907d2)) (q (w 0x126024802d0662 0x3ce01681ff000d 0x65601281c5000d 0x14da0d0c9dd15d9) (w 0xc220d1c4bd0982 0x68420681b9802a 0x1a5c2df8d030346 0x1c2d1800b029e))) (q (q (w 0xb416f802507c6 0x686024833f0682 0x144447681050505 0x40a6812b11ee) (w 0x1c0c3988c110342 0x193c1b18e5b1076 0x168c005802d0c7e 0x63c17b80250692)) (q (w 0x1c0248447032a 0x68636d80ab0d66 0x2fc5118221103d 0x291c21286a90e52) (w 0x302c0828cc70afa 0x23dc288806911da 0x345c000814d0256 0xb400186b30342))))))) (q (q (q (q (q (q (w 0xd241f185a30016 0x6540c782f7004a 0x1b6c0558049088e 0x1b6c05585cb000e) (w 0x940c780490692 0x10c44c4049800e 0x228415c40698092 0x289c2d78897090a)) (q (w 0x7143598e5b1072 0x4ac0d780aa8257 0x18fc0128049031e 0x2c28880071a2e) (w 0x9403484e70002 0x222a034c007005a 0x15aa034c0690092 0xc450834d0d66))) (q (q (w 0x4ae44e81c505ee 0x225c28883c51131 0x3cc36d80ab0256 0x1240e2800b031e) (w 0xb41988007004a 0x10c4b5404980d2 0x2c02489590a36 0x1444088895a80d3)) (q (w 0x1c0c780690a4e 0x1a60058049004a 0x947c080011a25 0x124003800b005a) (w 0x1b1c0f2883a8003 0x446055834d0d66 0x3cc668863f11de 0x7140c785bf1a2e)))) (q (q (q (w 0x26040038069004a 0x292c5f987d681e7 0x3cc7c08331137e 0x146c0128007005a) (w 0x18fc08840f38016 0x23ac2df8d1719a2 0x940e2818f0002 0x3cc4b1800700d2)) (q (w 0x1f0a000c0490086 0x15cc4df8a4b0bee 0x2ac1a686b3198e 0x14dc00083310db6) (w 0x63c0e2804301e6 0x168c0168025029e 0x1a400580490992 0x14444ad4001800e))) (q (q (w 0x146c47740078a4e 0x43c1c8400b91d6 0xd2c4494025821a 0x146c4b540438eaa) (w 0x27da024c00712b2 0x288c63940698582 0x3ce173840c8157 0x44626181410a09)) (q (w 0x2f02095c1ef163d 0x1c4465b414d875e 0x21145ae8b48831f 0x68637f84dc832b) (w 0x68e2c985991d0d 0xb20d7c59f1d91 0x1a2427041e385de 0x82e111830483ff))))) (q (q (q (q (w 0x99e11182251371 0x9f61e3851d079d 0x3e4a141c3c7079d 0x2bc54180ed00a2) (w 0x326c517429b80aa 0x2b463c8d550742 0x17ea15cc1cb11b6 0x239435487271756)) (q (w 0x15dc2be84251efa 0x23dc47388ed0432 0xb4359800111ea 0x35a2173c8eb038a) (w 0x1a6421d82e70976 0x325c43486db11fa 0x27a43de42e7805a 0x12ec1c98a7d14ca))) (q (q (w 0x1c0c14c812685df 0x396c00e883b12ae 0x291c5d587bd0446 0x33142be8bfd1466) (w 0x8644458c0b0ae6 0x23947a682ef11da 0x23dc47382e71efa 0x447a86990876)) (q (w 0x71436d88fd0d66 0xb9e0168c9710d2 0x183c5038f890639 0x288c4e487ef144e) (w 0x20d441c83fd0e62 0x2eac363883b1066 0x251a177c1c50d66 0xbbc1a48f4d064e)))) (q (q (q (w 0x8642bb857d197a 0xb9c288800b11da 0xb464b8869038a 0x23dc47386db11fa) (w 0x139c21d800111ea 0x149c54542e78d32 0x17c6de8b248613 0x48467288fd1396)) (q (w 0xb400088f51156 0x239218bc88b038a 0x2c418b83318dca 0x23ac1da8cd5108a) (w 0x16b4445847f0612 0x714016800111ea 0x484198430991de 0x273c6b88046862f))) (q (q (w 0xc243ec87cd0e62 0x10ec18b8d2911ee 0x71400088f5005a 0x1b6c55a404791de) (w 0x11e17380470613 0x14ac6b486831701 0x11e016804710d2 0xcce1da8b05150d)) (q (w 0x3a4467a433f833e 0xccc47543419432 0x23b400088f50682 0xcfc17388ef008e) (w 0x23b400088f5029e 0xcce17388ef008e 0x10847e180610915 0x1e7c39887cd02b6)))))) (q (q (q (q (q (w 0x13bc3a787bb139e 0x33fc2bc8e271642 0x34a4509810f021a 0x714471831716f2) (w 0x23dc473833310d2 0x12c400088f50876 0xb9c477804711da 0x33a41418e86808f)) (q (w 0x2d8c01642838a3e 0x19c0ef8a8685cf 0x447a88f711ce 0x142c0d188fc80cf) (w 0xfd408b83af034e 0x186c257806702b6 0x1f443988a231596 0x260c24287d90f9e))) (q (q (w 0x2c43481050702 0x23d447b88e70a3e 0x106c34c84e70002 0x23f40d383f48017) (w 0x1f4456586db00ce 0x4141c08983090a 0x447a88f711ce 0xa2c55140678836)) (q (w 0x23941338a870d66 0x1f3c38186af064e 0x23d447b88e70fb2 0x2c47186990002) (w 0x1dec15e8ad28347 0x1b044168bfd17a2 0x23f47be86b311ca 0x11fc21f88450db6)))) (q (q (q (w 0x222c0d18421105e 0x19c47588e30d32 0x275461c41a38016 0x69e45588b51d0e) (w 0x45c474843d1df5 0x19c47581a3034e 0x21a2033c00b0d32 0x11c00580670cba)) (q (w 0x156c5b8400b8d32 0x4dc141851f0652 0x71c0e2884510d2 0x1a6400088ab037e) (w 0x3a4450c816e80cf 0xbba0d1c51f026e 0x302c10c857d197a 0x23d447388fd1e9a))) (q (q (w 0x1b9436d88f70002 0x23ac0d1886911c6 0x23b402380670016 0x88c7758e5a83bf) (w 0x15f421287571756 0x3d343598c0b0432 0x52447286db11fa 0x23dc47381a7022e)) (q (w 0x19c34c800111ea 0x19c00581df0a36 0x3ef2005c04711da 0x3a1a0d3c4310b26) (w 0x6520efc5490b36 0xd462888f30c1e 0x5043de83a50062 0x24d46bf841f022e))))) (q (q (q (q (w 0x23ac0d1886903be 0x19c2d1800111ea 0x32d43d4837f008e 0x40c2f540678016) (w 0x35fc7e787bd13aa 0x77c34c88ab126a 0x19c6f8839b0b82 0x400587a9196a)) (q (w 0x189c472400b808e 0x23f466d8d0f10d2 0x1b6c033c57311de 0x21140e38a128207) (w 0x40c5008411095e 0x11c42b988ef022e 0x212a081c52708d6 0xc5c01641958a4e))) (q (q (w 0x16ac3ec873102b6 0x17c0438869038a 0x11c429384170ae6 0xb8401641a388d6) (w 0x1ef40c4802c83bf 0x149c08181950346 0x11c42d1800b11de 0x11c2a48e8708d6)) (q (w 0x5ec66d86f68207 0x2e020c4c1c510d2 0x21a450c852b1476 0x23ac1da84a5062e) (w 0x656016800111ea 0x14ac508806702dd 0x2114434859f1432 0x6540df81c7038a)))) (q (q (q (w 0x15bc23c846b0206 0x11c2d185491d0e 0x19e2b9800b11de 0x14ac67d816502e9) (w 0x6fc0e288691432 0x3eaa081c02d1156 0x23f20b2ca190a56 0xc9c4728ce50b3e)) (q (w 0x137c25e8e871f56 0x594434800111ea 0x149c0ca4165805a 0x19c2b9810302ca) (w 0x19e00588ef008e 0x6bc47e85bd0661 0x11c03388ed005a 0x55a033c00b11de))) (q (q (w 0x336a081c4a5077e 0x14ac50c816f19ce 0x21a40e38845037e 0x11a419b4157838a) (w 0xd6411f80af1cd2 0x239417c88fd06c2 0x33dc0dd832d033e 0x1ef466d89b100fe)) (q (w 0x222c0df80011156 0x211406481c510d2 0x12645084165838e 0x23b40bb8a4302ca) (w 0x19c2d180c902ae 0x2114445800b11de 0x55e0e28869038e 0x222c0bf80051089)))))))) (q (q (q (q (q (q (q (w 0x1ef40c4802c800b 0x6d476980c30a96 0x21140df800519b6 0x5fc0e28869038e) (w 0x11c0ab888b1d0e 0x338c3e7400580ce 0x2ad435982190b56 0x23dc47386db11fa)) (q (w 0x14477800111ea 0x35cc54340478016 0x23942d587cd13f2 0xc24476852b17d2) (w 0x2ad408140679d22 0x21a401683170db6 0x23d4473804700ce 0x1400588ef0002))) (q (q (w 0x2e101802c800b 0xb2023c1f70059 0x26ec016406785da 0x55e4de802c8207) (w 0xb20b2c2f30059 0x7f40164177865e 0x656192802c8313 0xb20cfc2df0059)) (q (w 0x2b7401641a38412 0x7de573802c835f 0xb20fecbed0059 0x2ff40164203978a) (w 0x8fe49f802c8413 0xb2141c3130059 0x1e2c016401b8036 0xb7e6a7802c8517)))) (q (q (q (w 0xb2170c35d0059 0x181c01642ed8dee 0xbce6de802c85df 0xb2184c8410059) (w 0x34fc01643138df6 0xc96268802c862f 0xb2193ca4b0059 0x28ec016432d86a6)) (q (w 0xcc674f802c865f 0xb2199cf6f0059 0xc2c01643379ac2 0xcfe680802c8617) (w 0xb21a0cb9b0059 0x29dc01643439dde 0xd4e6f6802c868f 0xb2113c2270059))) (q (q (w 0x38c01640e781ce 0x25dc0008970805b 0xd562df8f1481c7 0x27021abcc5b148d) (w 0xbae35986c705d6 0xd7635d819f0d25 0x6821b1c19f02c9 0x177a0d0c50d0976)) (q (w 0x1494395438d8406 0xe8634f86ee8723 0x2b6a1d8cc8512cd 0x36441b543c58b3a) (w 0x143c4e643dd81ba 0x6540ab43e98976 0x101636f895287fb 0x1012206c5151b35))))) (q (q (q (q (w 0x10162068ac114fa 0x157400c81410a11 0x10ba0a0c4050ac6 0x2b0446e84bb1402) (w 0x2bbc36f81410a2a 0x3a0a0c4050dbe 0xbc15a8ac7180a 0xbe28a8819073a)) (q (w 0x1c62202c2c30c39 0x103653882ff0cf2 0x5b220dc615143d 0x21e043851d0276) (w 0x10ae4bf80011309 0x10de10e834d164d 0x26141778fa703ed 0x1a3c203806683ef))) (q (q (w 0x7de4c2833503ee 0x9c40c489ff02d5 0x214c04b82d3039e 0xe1c11f87cf11a2) (w 0x25ac32e8a5f0c1e 0x2a44bd83351686 0xbbe4c2800112fe 0x78a223c1c91131)) (q (w 0x25f41778685066a 0x26120fbc98503ee 0x12fc62342ef8db6 0x81610289848893) (w 0x7bc4c1836904a9 0xbd45d58747144e 0x2a8c2bb87670ed2 0x8741a68ad9164e)))) (q (q (q (w 0x81416b82dd1242 0x24e417789870d66 0x184c054897b0812 0x44bf81f711de) (w 0x33644ff40a9930a 0x2a44ad8a5f02de 0x2a64c28409088e 0x4a20fbc1df1b81)) (q (w 0x14a440a412985b2 0x8165368f3d08de 0x105422584690371 0x1a3429483990bb6) (w 0x29b479e846f097a 0xe6429484e1040a 0x542488318840b 0xbbc198842e85df))) (q (q (w 0x356c324868d0372 0xe644f48f3d1516 0x1374253856e8633 0xde4214837b081e) (w 0xc641cc89e91e7a 0xbbc24e8f408633 0x936126833085df 0x9341cc82ef0631)) (q (w 0x93425e8d5a849b 0x12fc25e81b8849b 0xc663308b7a85df 0x104c027804d0641) (w 0x16602c8f5e881f 0x105631b86650bc5 0x167c07fc68101fd 0x15842208ef6888f)))))) (q (q (q (q (q (w 0x112e34383250ad2 0x114e66b865301fd 0xf82207c059081d 0xd644d743e188a6) (w 0x1a3c0b244538c1a 0x2292231caab08bb 0xbbc45e84678ac2 0x149c24e8491187e)) (q (w 0x15ec4ec446b849a 0xcda237c1c50d66 0x275c23789af152e 0x39b219bc9850f9e) (w 0x3a944b283251a76 0x16ac2bd89af1d32 0x119c2b781c5066e 0x13241f18a0b09aa))) (q (q (w 0x149c4c285211322 0x254a233c2dd0a1e 0x3a64350840f01b2 0x3cf42d5857b135e) (w 0xe6420a850f130a 0x282c0e282dd0346 0x149c4c884c907c6 0xcda06cc24d0a42)) (q (w 0x1a842078953097e 0x36423789af1d32 0xb7426483e31416 0x2f8c2ed862f08ce) (w 0x68c287898508d6 0x3cf41cc841508c6 0x93429085271322 0x2294072819281b3)))) (q (q (q (w 0xcec04f80eb0202 0x19bc1f08d210826 0x148410283990dc2 0x149c4a986810a1e) (w 0x404717409f849a 0x195452482410676 0x254c04f86e10da2 0x14842938205081e)) (q (w 0x68c1cc8415049a 0x175434382dd0476 0x101c23580d90d02 0x3cf474c8f3d08c6) (w 0x282a04fc399082a 0xf2c12140d988a6 0x34433582bb08fa 0x2f8c21188171a96))) (q (q (w 0x195410680d90bb6 0x118c2038f3d064a 0x18344d78399082a 0x143c4c2809f125a) (w 0x264426483e31416 0x34612685270a42 0x344340844b1c05 0x26bc1cc84151e7a)) (q (w 0x261404f892d0c1a 0x282c29089910a1e 0x93429384c907c6 0x3461268527114a) (w 0x1cc43ec81c31635 0x344254885f165a 0x484231840711f6 0x143c4c2809f125a))))) (q (q (q (q (w 0x282c29085271322 0x27e12684c907c6 0x592005c00b02c9 0x2b465340d18cca) (w 0x15a45aa40d985e6 0x3ae36f88fa81cb 0x3ac478800511f5 0x3ae34d8550800b)) (q (w 0x40603f813b02d5 0x86a0c9c1a302c9 0x86e2b68e73089a 0xf02121c0cf00b9) (w 0x9363c088030c96 0xaee40b80011cf1 0x1219bc46d1dad 0x254a19dc615070a))) (q (q (w 0xe16002808d0102 0x52c11b835b18a9 0xcb619680048733 0x37721e0c0791749) (w 0xfec1f9801f0082 0x10609f8320803f 0xfce08c811d0dc5 0x271210dc21b0339)) (q (w 0x337a1fdca2313ae 0x121d1c00f0746 0x1a3c0f1427184e2 0x101e20380048897) (w 0x1c62226c1df00cd 0x4ec4a944539746 0xcec4d144638262 0xf1219dca1f0c1e)))) (q (q (q (w 0x724452405180a2 0x4ec028816d078b 0x7bc19d40518152 0xb7c17a844b1336) (w 0x2bc452417782ee 0x30c0dd80ed06b2 0x3b615e82c310be 0xb7e4c186cd0b55)) (q (w 0x16c00f86131345 0x186c1c0899b01fa 0x275c5118c5b195e 0x288c5658c7309da) (w 0x1f643e787d10ef6 0xec4d3886f05be 0x85409340fd8d86 0x24ac71282bf0696))) (q (q (w 0x230c47c8aff0712 0x107451189d718e6 0x3d4168835885bf 0x11fc42f80c30376) (w 0x3f219dc5af11a2 0x3f601d89a705be 0x372076c0ed06d5 0x30c42f82c300f2)) (q (w 0x3b41a481bb017a 0x1dec38980fd0902 0x210c19d87d90f9e 0x2864054813b029e) (w 0x5fc24c8816817b 0x35b401680c301ea 0x71c452885f05e6 0x210c0b38169017a))))))) (q (q (q (q (q (q (w 0x14644c88a5f029e 0xe5c496851312ee 0x1e41ee40bd8152 0x5dc00283c50586) (w 0x1f643e7877b0e26 0x217c0e3848911a2 0x167409d80bd1362 0x14644c8851312ee)) (q (w 0x146054805114be 0x3af4179877f0649 0x3760998e84817b 0x2c42042c0850009) (w 0x4c419440ed843a 0x247207ec51f0002 0x120bbc925040a 0x44c842df84da))) (q (q (w 0x6dc06189488653 0x138c441433b8376 0x3b8c44d43c583fa 0x119e000888287bb) (w 0x2152077c04f01dd 0x21e2235c83d038a 0x2372236c1c1038e 0x1b7c441446f8dbe)) (q (w 0x107620e858288e7 0x229223bcd711641 0x220a23cc5550a0e 0x122e2aa8507072e) (w 0x254a24bcb570675 0x23240588b5701de 0xc840e98139092e 0x662077c4ab05ba)))) (q (q (q (w 0xcc65381ab0272 0x12ac74c80af05a2 0x2c45ff82888333 0x3bc46480331eb6) (w 0x254c752833b0186 0x3be0cc84ab16ae 0x3247528c77031d 0x159c09c88c903a6)) (q (w 0x1c1c07741ab8956 0x3be42f81990356 0x3ba0ccc0c30365 0x11e42aa8507037e) (w 0x141c46e848b0382 0x122c0e289910aaa 0xaca077c5550a0e 0x10a0d5c6a3079a))) (q (q (w 0x1e9c58f87731f32 0x71435980bf07f6 0x1f1c46e86db0f92 0x18bc227863d013e) (w 0x8743fc836d0ede 0xdf417b81ab0fba 0x9e4641837f000a 0x3e3425640bf86ee)) (q (w 0x1fe42738005017e 0x11bc1bb40bf86ee 0x74e3c48b3a8357 0x12b413cc3410009) (w 0x1f2410c857b0fae 0x210c3ee81c50db6 0xddc1b6876f0002 0xeac3e381ab100e))))) (q (q (q (q (w 0x8664a983ad0876 0x12159c3b31715 0x6ac40382b3095a 0xddc3eb88dd0432) (w 0xdda159c3771086 0x3ac45943219086 0x1b6c3ee87c919ca 0xddc46e80010a4e)) (q (w 0x6ac40383210432 0x141c798433b8566 0x43ee8f1f1166 0x254c19082b306ee) (w 0x238219dc33b0f86 0x1f6c67283418db6 0x320c02f826d0656 0xacc0d5880703d2))) (q (q (w 0x1f7419d80050642 0x7a61bb88dd0002 0x3352136c34111b9 0xb4c3c688110fa6) (w 0xea41da865f07ee 0xc8413f837f0f86 0x43ee833b000a 0x1b0c0f4837711ba)) (q (w 0xacc0d588070af6 0x291467287da83d3 0x201c0f4827f8a4e 0x1419082b30356) (w 0x43ee82190676 0x23741a0837711ba 0x9fc00241e986ee 0x1f743078611117e)))) (q (q (q (w 0x1efc0d588070002 0x7a413683210566 0x7a64a983770432 0xecc3ed80bf0fad) (w 0x20ac03385071d42 0xe9c3178b1f0d82 0x210c0f685dd029e 0x1f1c359837703d6)) (q (w 0x320c0f481ab100e 0x1b6c2a940bf86fa 0xa1425d86991eba 0x141c45941eb8002) (w 0x1b6c3e48f3119ca 0x1f7442181ab100e 0x3cf40f587d70002 0xd020d5c37703d2))) (q (q (w 0x254c1bb81ab017e 0x6ae2568806817f 0x35f20dcc0190371 0x11b423541e98b36) (w 0x7b6000841e83d7 0x342a10cc1d51dd1 0x109c7dd426d83aa 0x69e34f81a684ff)) (q (w 0x28020c5c5670315 0x340c742858a52 0xace30f892a831f 0xd4218cc6b90631) (w 0x89409243218c86 0xcee3108abe824b 0xa421a0c61f1961 0x5c07342918af2)))))) (q (q (q (q (q (w 0xd460ea855a81cf 0x362016c1cb0059 0xcd400240d9801a 0xb361668004866b) (w 0x12167c2cf0009 0xcac0024047808e 0xb4e16980048657 0x12164c2c90009)) (q (w 0x25c00242c7858e 0x26e04d8004812f 0x1204ec09d0009 0x23400240918122) (w 0x2060408004811b 0x12044c0890009 0xc8c00241898312 0x8ae11580048647))) (q (q (w 0x12116c22d0009 0x8d4002422f845e 0x8ce1198004846b 0x120fdc1fb0009) (w 0x25400242018402 0x9961328004812b 0x1212fc25f0009 0x8c4002426184c2)) (q (w 0xdde1d980048463 0x12134c2690009 0x9ac002426f84de 0x8f6123823c800b) (w 0x83a120c2470481 0x91c052420f848e 0x9ae1238338814b 0x28a050c2470141)))) (q (q (q (w 0x16741d040a3848e 0xce620385de848f 0x1f6a1d0c0bf06fa 0x15cc4168fc103ca) (w 0xde43b78dcb0d82 0xea635981c506f6 0x1f241d487a90f8d 0xe8401e87f90db6)) (q (w 0x1b7c2ed8e110c5e 0x10a405f837d12a6 0x8f21d0c42f086a 0x2c147c843a9855e) (w 0x201c3e187c7076a 0x14c4299852b0fae 0x254c00087dd0a3e 0x1f6c2de87d68757))) (q (q (w 0x1f243e380eb007a 0x1b7c36d88071bc6 0x254c421837b017e 0x177a1d5c3ab029e) (w 0xde430141e783ce 0x1f241be864d178e 0x10f467f43ad8d3a 0x1f6416a8d2f0b5e)) (q (w 0x43408787af0f76 0x34a42588b7913c6 0x3e421d9c1c50242 0x201c27187db19ca) (w 0x1f741d587f90dbe 0xde21e6c9530002 0x15cc0a48fc11dfa 0xe1c11f87cf0b56))))) (q (q (q (q (w 0x1f7428d87c30c1e 0xdf419c87bf0002 0x2e2c3e386af017e 0x201c34c81c506ee) (w 0xf343eb89530dbe 0xdea1bcc3ab0ff2 0x1f6c0a483791dfa 0x1f3c60684250d52)) (q (w 0x183c097823f0e52 0x7143e18105070e 0x201c3e4851b0f8e 0x1b6c3578b8b0f7e) (w 0xdb41bb83390dbe 0x1fe41be80bf0ede 0x1a6400087dd0756 0xdb64a983cd0fae))) (q (q (w 0xdf405f81e70741 0x6aa05fc3cd0fae 0xf341d587f90dbe 0x2fe4a980bf06da) (w 0x1f220d5cc430589 0x7645eb41e7875a 0xdb605682c585a6 0x36d41af847b1639)) (q (w 0x8c405f43798292 0xdf6345800a86f7 0x6941ac81a91d61 0x3e6439186f0834b) (w 0x269c000899e8353 0xeae16782708743 0xeb616782c90511 0x2fa1e6c09d082d)))) (q (q (q (w 0x3e00c8015001e 0x5631a839f0bc5 0x2fa00cc0c30481 0x192470843fb810a) (w 0x4b405f441f9516 0x6047db44278266 0xde62ce83788303 0x10a604a8089017d)) (q (w 0x139221ac6db1321 0x2f8a1cfc569073e 0x8d4053443d8d1a 0xb4c13843d187a2) (w 0x16fc1008a58889f 0x11b61bb86ae88d7 0x2fc2237c3a51705 0x19ac2ee4479874a))) (q (q (w 0x62417a448b84e2 0x2d6c69280be892f 0x12961f681ae8947 0x1b1a195c32b0d5d) (w 0xc45c144af94d6 0xc6c15782408973 0x12f61728143150a 0xcd4262c32f0d5d)) (q (w 0x9c45d082de898f 0x2874172837a89a3 0x2141d5437b9442 0x9dc19a8001048a) (w 0x9141678268848b 0x2fa122c1af066a 0x67c0ef8289045a 0x135619a88cb00ce))))))))) (q (q (q (q (q (q (q (q (w 0x1352115c22b1d99 0x21416f4245848a 0x91419a844d017e 0x5f473f80be848b) (w 0x6de0db81bb02f6 0x16ec3078e971bcd 0x262c4ae84071312 0x14ac4b684b10002)) (q (w 0x914263c1ef098e 0xeac11582de848b 0x91404888cb066a 0x24426384d1098e) (w 0xcd400082450012 0xdc09a84d08457 0x139c004880914a2 0x14cc04e83350002))) (q (q (w 0x37d40b840098456 0x24299809d066a 0x3a3c0b940098456 0x20246418312806f) (w 0x2cac01b8133025a 0xde299800109ce 0x24c6fa8e8f02dd 0xde2048533006e)) (q (w 0x2f3418381231365 0x244c42e84b10f62 0x184c1da834d0f0a 0x101442a4093843a) (w 0x5c40df81cf00be 0x3c8c181413582de 0x25b42958135022e 0x8741a687850126)))) (q (q (q (w 0x263420484ff1246 0x25741da80090c26 0x264c000898b006e 0xde4c880098db6) (w 0x4d61a480ff1671 0x2faa115c08d089d 0xcaa122c34f0c86 0x26a216fc69b0a4e)) (q (w 0xcae08f83bf16de 0x9c21e8c64d07a1 0x8b40278289008e 0x1bfc2b48c78845b) (w 0x113e1178e0c880b 0x2fa263c4070bc5 0x2fa24dcd2d0936 0x8b413444d5873a))) (q (q (w 0x660638018845b 0xc8c118814b068d 0xd1e01b897a8463 0xd6226cc04705e9) (w 0x35b400744db8536 0x714077886c89bb 0xd643308c3a89c3 0xce426384150d0e)) (q (w 0x39cc10d44158b3a 0x101c50c82f48437 0x13b6064800e89cb 0x5c0068013017d) (w 0x286426c8324801b 0x4dc15b800e8027 0x10ca00bc51d04fa 0x11c1d54433894e))))) (q (q (q (q (w 0x13be34281648757 0x5d222ec45d0bb9 0x14bc04e8a1903ae 0x13de1a3887889eb) (w 0xa2427dc19f00cd 0x16fc1138407089e 0x2540f344fd801a 0xb3407b40898112)) (q (w 0x379207bc1cb015e 0xb3634e844f0d0e 0x9be164822f04dd 0xb7419182331cf5) (w 0xa2407981e68467 0x369c1aa844f1a96 0x1b0c2df8227080e 0x902079c3d10d3a))) (q (q (w 0xac412041e7818e 0xd561ae82888593 0x2cc21aecbd902c9 0x1cdc72e44ff833e) (w 0x54e64483f302a6 0xb20f3c1e70365 0xb221f9c59702fe 0x10f44fa42c980a6)) (q (w 0xff200bc51d002e 0x120405543fd827a 0x36c402d83a88157 0x10f615986c08753) (w 0x1bc47cc81191a6d 0x323a28bc2f70006 0x18d400786b90b26 0x19347d683a90686)))) (q (q (q (w 0x36404584dc8a5b 0x15262bc8ec48a63 0x10522a5c1471b25 0x101c002454d874a) (w 0x142c02b804d0a9f 0x804138404d87aa 0x8bc1aa4057812a 0x346d885bf044e)) (q (w 0xa6e14d8fc0812b 0x3c2df830b06a9 0x11ec02a80c70dfe 0x12ec34f850b0376) (w 0x36415c430b801a 0x136c18540d98396 0x2fc6c181470a16 0x1a7c17981cb01b2))) (q (q (w 0x3410682090976 0xae60ea8d6c81b3 0xc2e25d85131ad1 0x72c6b684ed01e9) (w 0x25c1aac2d301eb 0x11ee24c800e87ab 0x136e1698d6d01ea 0x18943108e5b1ead)) (q (w 0xcc2cd8ec289db 0x72c0a484990192 0x5f419e4551801a 0x5ce09b81728aa7) (w 0x2b40578359036d 0x7240b9455b801a 0x136a0b9c335012e 0xf5442f43358396)))))) (q (q (q (q (q (w 0x217a1eac47f0912 0xd5661f8c4d06aa 0x214443a8e0502e5 0x5ce27381c7038a) (w 0x18dc0fd80450bc5 0x9fc40b4045859e 0x165400741fb9f5a 0xb3e2cd8d1484ff)) (q (w 0x136e4d8826d017d 0x15760438db3017d 0x122b5c6df1315 0x4425e40058402) (w 0x19c2100c6990002 0x72c26085950536 0x20405f429b801a 0x301433f82ac897b))) (q (q (w 0x285c39f456d8982 0x255c0ad45838902 0x3c6c7bd45859f86 0x360a2c5c96710be) (w 0x16340d045938d46 0xe2403841a18b12 0x15a42b0800e80e3 0x1016202800e8ac3)) (q (w 0x1b0425983810681 0x288c4eb84cf09a6 0x134e45a800e8967 0x1c61c4845700e1) (w 0x3f0434882c918a9 0x3014007405580aa 0xa22164c5150a12 0x345854289801a)))) (q (q (q (w 0x10be006842e88af 0xbca284c00d13a9 0x3474c42f3801a 0xc9600683248ad3) (w 0x2f3a2c4c00d1651 0x342474599801a 0x16960068670891f 0xd622dcc00d1a45)) (q (w 0x347444359801a 0x175600687108b8f 0xd421b3c00d06cd 0x340164351801a) (w 0xe460068390805b 0x2f22edc00d1499 0x340db40bd801a 0x4e0068012836f))) (q (q (w 0xeb2251c00d0945 0x3411643ad801a 0x10560068414845b 0x3ca0d2c00d0349) (w 0x341f940f3801a 0x36006854c87e7 0xf3a2a6c0550375 0x1a342a543cf87a6)) (q (w 0x1cfc50a87648a97 0x307453488168bbb 0x2dc426183508bef 0x26c4136895286a3) (w 0x12441e383cc84db 0x4dc2fb43cd8a3a 0x15360a4854c8bef 0x16a425a83b911b1))))) (q (q (q (q (w 0x1e343ec84cf18f6 0x1ca439687311446 0x1ec481815d0702 0x19dc414407180e2) (w 0x288c53884cf18e6 0xf9439487270902 0x1ec481815d00e2 0xf960f4842e80e3)) (q (w 0x16340d08563001d 0x10be7bc891e8343 0x31ca088c1110ff1 0xb442cc45638f5e) (w 0xa6e2ca829b05a3 0x6ea2c6c577148d 0xa2200cc30f0032 0x232456a430f82fa))) (q (q (w 0xcf4062830e8b53 0xcc65b8ea512a6 0x3352062c4990192 0x3a52187cca3136e) (w 0xcd478d41c38386 0xe1419a433d80be 0x7fe1d281fe8bf7 0x330a1adc35b1a99)) (q (w 0x90a2ffc4a905a6 0x2b2436242438796 0xed43098ad08797 0x181e6f081b68c07) (w 0x180e03c84890c05 0x180a045c08b1da1 0x3a740b64603838e 0x187e3318b7c8c37)))) (q (q (q (w 0x16aa312c0970669 0x2446f0462d9c4e 0x195c755463382de 0x3b61da80ec8c77) (w 0x1e1426689131c55 0x18f61da84b110ba 0x2faa076c61301d9 0x2a443b465b8c7e)) (q (w 0x124e249800e8cbf 0x21b2330c4850f71 0xdcc4d2417782ee 0xdec09f80be86e7) (w 0x21d21bdc37b028a 0x15f42c1442f885e 0x2b464d83348b07 0x28a44684663811a))) (q (q (w 0x19c624c8bdc8cdb 0x2fa25ec08d0979 0x274459d46638cc6 0x31c21b7c36f06e2) (w 0xdc6310862314c2 0x12a42088c27017d 0x188e04f8eb48823 0x160432083bb0795)) (q (w 0xf2e1d784108777 0x44b88d8d085d 0x112622480be8823 0xb7e43982df10d9) (w 0x9a233bc6df09ed 0x1a2e109886105a6 0x111a349c58f0a99 0x31ba223cd4b0cae))))))) (q (q (q (q (q (q (w 0x127c24946578ad2 0x127e1638b928927 0x1a56223820d001d 0x1ad43ac8d7102f1) (w 0x12de4e78575096e 0x27bc17782ad001d 0x159429082e31b3e 0xbbe08d8b2085c7)) (q (w 0xb22171c1cd05c5 0xb260a486a71b32 0x1892020c2e50081 0x9f426942e5841a) (w 0x396a13ec51d026e 0x10ec15945218be2 0x6e61e981b88c4b 0xcc2b485530511))) (q (q (w 0x3a1e9c0c90932 0x2fa072c3f101ca 0x2bc05685690332 0x6664b2817f1936) (w 0x1bfc2cc8e031751 0x6660cc85610b42 0x3cda2a9c07f017d 0xa6c20245a1907e)) (q (w 0xa6e0a4823b0aa2 0x11ac04a84bf0541 0x25602d8e6b0d3a 0xa9c05d80f103b5) (w 0x2fc05182410412 0x153402a80591f26 0x12ec1d282cf1f82 0x195c2b481490d4e)))) (q (q (q (w 0x1a64236405585ba 0x339448e40bb8a22 0xa22078c96112ba 0x168c37042cf86c6) (w 0x347c45243a58d86 0xe940548991080b 0x159446485b68caf 0x1254452852503ae)) (q (w 0x14946bc8d41001e 0x220c32b83a5006e 0x2f415c847a874b 0x109c0fb80bf00fe) (w 0x8340e482f30a62 0x171c3b5866e80ff 0x193423482db0d62 0x39ac02d83a90d3a))) (q (q (w 0x27ca15cc22709d6 0xc2c23c80e908c6 0x11a632f8dc90976 0x122403c82c301d9) (w 0x10364e9840c81db 0x3b442f807f1149 0x68c52c4479935e 0x61c0b38c9c892b)) (q (w 0x37844a981bb03ee 0xb6c2188689092a 0x1a74275847108ea 0x16fc735805b0752) (w 0x259c17b84791346 0x8142738347135e 0x13944d784690dba 0x8543aa4167874a))))) (q (q (q (q (w 0x59c4414205860a 0xd1e4c18a4682cf 0x27e43ec82450d6e 0x1acc2c187270e62) (w 0x254c0268816874b 0xeb4104800d041a 0x1a7c25d88a506c6 0x36203801501d2)) (q (w 0x3c6c026c2d30a9d 0x344d740e980be 0x364c284050ba6 0x18a43ec834b068d) (w 0xcf40ad87270e62 0xbdc00188a50c92 0x53c273853d134e 0x4840e286471a52))) (q (q (w 0xed41a3c99112ce 0x26bc27380951346 0x259c0b3800d0c1a 0xcf204ac991013e) (w 0x734393815b07e2 0x2f54090834d0c52 0xfc42fd4431914a 0x6fc45283f187ce)) (q (w 0x1c9c786885f0862 0x4844b383b50c52 0x33cc0b3809f001a 0x1822234c095080e) (w 0x254c11a81650d0a 0x8d621883af07ce 0x70445283f110bd 0x16fc2358235037e)))) (q (q (q (w 0x3420384691346 0x3604a8167013e 0x68204ac43f0681 0x6862868b51180a) (w 0x2d4c51381911975 0x5740a987410e92 0x184c30e83a516ce 0x1ec17b8003043a)) (q (w 0x174a0c8c34d038a 0x220428542359a3e 0x294c5fb81170f22 0x217c24482c30b0e) (w 0x874309859d01b2 0x12ec006896700f6 0x347c4c881c5013e 0x8d44d7869f02ce))) (q (q (w 0x1ae427c864881b3 0x7ec735864d0752 0x8d44d780d91346 0x2614452800d05ee) (w 0x13c1eb80a681b3 0x171c2ec404f8146 0xa8416d844d13d2 0x39ac1d4826b066e)) (q (w 0x18344d7869d00b6 0xbdc113864f092a 0x3478f89a30b7e 0xe7c324800f12ce) (w 0x36427385a30a7a 0x16e04f8167029e 0x13c3028ebd0479 0x392027cb991c62)))))) (q (q (q (q (q (w 0x12ac197804f0c9e 0x9ac15281cd10be 0x4840a782f7069a 0x1b744d785bf092a) (w 0x268c02d899109ce 0x340b380d91e3e 0x36452809f12ce 0x11bc0a1814b017d)) (q (w 0x13e353850d0342 0xb7411b81451cd9 0x394052805c80b7 0xd6c11b80cd07b6) (w 0x15940cb817d0512 0x24b202ec145039a 0x220c00680a5872e 0x34196892c819b))) (q (q (w 0x261402785d281b3 0x1ee2072c00d125a 0x91c42f83af0912 0x184c03d81490536) (w 0x8ec4d1896701b2 0x2644077809f019a 0x50e006892d009e 0x3ebc13b805518f1)) (q (w 0x91c02c83df0482 0x27c0a4835f1f2a 0x3340a782dd0476 0x34496804f0d4e) (w 0x36407289af0286 0xb2c062404f930a 0x7dc0cc856907a6 0x229408b81cb01a2)))) (q (q (q (w 0x9744e5858b0c7e 0x184c16e86c30af6 0xed42d180ef09ce 0x34496823b1346) (w 0x259c06c807b009e 0x254a02ac0cd013e 0x205c02d844103fe 0xe7c3248965064a)) (q (w 0xd7c35082dd01a2 0x26bc452800d125a 0x139c2d1853d00aa 0x27c02780cd029e) (w 0x1741ae895280ab 0x7344b2856505ba 0x53c11d82dd01a2 0x27c02784e701b2))) (q (q (w 0x2644006892d019a 0x21ca006c8a500aa 0x442027c00d0cba 0x1a644e085731afe) (w 0x34441d7871880ab 0xc1417f81170cf2 0x20ec41a87030fde 0xd3410e861300aa)) (q (w 0x2e2c01e8aa110fa 0x13a02ac6990002 0x13e006809f0d32 0x3405d846f00a9) (w 0xf4442404f809e 0x381432f804f0db6 0x1582027c00d0992 0x12ec26f820907ca))))) (q (q (q (q (w 0x10da02cc89500ab 0x1acc30981910c42 0x17402a889e80bb 0x31402a889a818b) (w 0x154447405980b2 0x27c00085c300b2 0x34288846f0176 0x134a02ac00d0dbe)) (q (w 0xa3c00a86ab1abe 0x1a6425d84c90db6 0x154006851108de 0xddc189846c802b) (w 0x135a02ac00d080e 0x1b6c4ad898700ba 0x44bf85c3013e 0x544908055001a))) (q (q (w 0xddc17a4055809e 0x2ee0068059880e 0x1744c386db0019 0x1c291897b0176) (w 0x54490897f00aa 0x13c00680010b86 0x13e41f8942802b 0x1566c688730812)) (q (w 0x10240ea8e810859 0x132402a887d10b2 0x15ec07d834d0002 0x227c6c6889480ab) (w 0x137a02ac00100aa 0x15433b40c58aca 0x188c00640cd89ce 0x36478f856a81b3)))) (q (q (q (w 0x27c06685cb0002 0xd3400a800d0176 0x21f46c684f6819b 0x262a06cc4e71416) (w 0x3642e580f11e3e 0x27c066852b0a46 0x5400680010992 0xc22066c34d0176)) (q (w 0x132436d8885051e 0x19ec50d40e5801a 0xed410e83030cf2 0x44606680e481e3) (w 0x44404f86db06e5 0x400a80bb019a 0x274c70c40cd801a 0x180c41f8eec8223))) (q (q (w 0x1b7c19980090af6 0x170c0bb8aa101ca 0x21b42958001124e 0x33405d8015001a) (w 0x19843218a468013 0x71412e85830422 0x1acc30983b500f6 0x24a40018ed501cb)) (q (w 0x24745468001124e 0x33405d8015013e 0xfda004c009001a 0x1d0403982570052) (w 0x138c00640158f0e 0xdc407240098012 0x36309857b06de 0xeb2014ca191105)))))))) (q (q (q (q (q (q (w 0x101c042827109f6 0x2fc04884d0813f 0xc4c27e809f0177 0xa44418407089a) (w 0xad4277827c813f 0x72404380be819b 0x229406681a30412 0x1a3c10d85e0810f)) (q (w 0x24360862f02ca 0x26ca066c6b30b46 0x19e433d82d918c2 0x28b455183050d6e) (w 0x209c3818a7113f2 0x50e1a6882d1042 0x12d45518ae5003d 0x1acc2598dbb0cf6))) (q (q (w 0x4a4182401f8702 0xec00f87631546 0x68c3798485017e 0x1b0406687550566) (w 0x177421b86430286 0xd342e1821d0c26 0x1d842fb401f8d66 0x341c1b186350512)) (q (w 0x89c7d686a30b7e 0x307410d8fb8819b 0x1824328805315c2 0x68c05f83d91c62) (w 0x268c2df86a3019a 0x4dc10481c9003e 0x24b44d78967114a 0x240438977134e)))) (q (q (q (w 0x21e04f85a30006 0x14740e482090ab9 0x35446840cd826e 0x137206ac0790586) (w 0xfcc2ad808b194e 0x17542ce81370412 0x2294094c36303aa 0x3c24c80ca8297)) (q (w 0x175414481691ada 0x6040ea83510306 0x2fc45284c305da 0x19940d1846300a2) (w 0x184c06a885f0296 0x268c10e801712ce 0x21c34f892d0a5a 0x2d2a00bc09f0012))) (q (q (w 0x21e45281370a3a 0x9b442f866d1c51 0x32e4528209026e 0x68c0808209017d) (w 0x32c4d7812903aa 0x22944b380d510be 0x14b44d1821d0c26 0x21c4b380cb135e)) (q (w 0x2404f8017125a 0x19a00bc883130a 0xeac2118359062e 0x21e203809d056a) (w 0x2ec042813302e1 0x21c29a831309fa 0x168c2038029089a 0x24b42de89af1106))))) (q (q (q (q (w 0x5c273800912ee 0xcfc34780d0810f 0x3fc1988606813f 0x31aa065c3590392) (w 0x71c0bd8ab91d3a 0xaac6f0885f0366 0xe5433781a30baa 0x108c61f8635056a)) (q (w 0x195406585730b2e 0x27c19283590502 0x25dc25888a50392 0xd6474d40cb8012) (w 0x77c0bd80d1064a 0x33dc29880bf1bc2 0x4060e482f307e6 0x268c3e789d70571))) (q (q (w 0x16f44d780ed11a2 0x139c0048977125a 0x404452412992ce 0x32c29a812910be) (w 0x26bc44185a3010e 0x244bb892d0b7a 0x25200bc01709ce 0x31f42d585af0aee)) (q (w 0x2560c980be810f 0x1172065cc0d05e1 0x6c2080c9d70ed6 0x396c62481ab090e) (w 0x1f3c4198ad30842 0x15f408087730ec6 0x7141a682511816 0x4a64d386b3080e)))) (q (q (q (w 0x90c029865308f9 0x310405f85db001e 0x1b341ce84290a82 0x269c27384150412) (w 0x101c15a8573135e 0xfc3a98e7480a7 0x20bc02989850aea 0x108422f847f134e)) (q (w 0x4a44b381c50b56 0x2f60e580bc80a7 0x259c029885f189a 0x108423f8129135e) (w 0x72c073838480a7 0x14c468885f017a 0x10842d5847f0ae6 0x14e0e28129135e))) (q (q (w 0x318c643810d099d 0x268c08086750ce6 0x101c4d3896701e6 0x3ce00489771446) (w 0xd6456386550db1 0x13341bf8423064a 0x117435886730c6a 0x3cc1f18101008a)) (q (w 0x1f3c01187031446 0x101c0e280530fb2 0x4a44d7800912ee 0x14e04386c0808b) (w 0x7943ec882d1076 0x78a043c1c50d66 0x1994079c359062e 0x16ac2b989af05ea)))))) (q (q (q (q (q (w 0x5c0a7826b038a 0x244bb89a7010e 0xc00b80450b86 0x145c0214129925a) (w 0x8c3bd87310f4e 0x4a4021c1c50fb2 0x1144d3800912ee 0x5e00b892d0006)) (q (w 0x1ffc39489d71919 0x16ac4c18cbd0196 0x2292022c7650d66 0x2742454017802e) (w 0x3ec0274129880e 0x2a44bc86810252 0x282c01e86db0d5e 0x242178875153a))) (q (q (w 0x109c0b7404f87c6 0x102429981c90253 0x4cc2de88a68267 0x20945a5888e8267) (w 0x197434083310266 0x102401e86db0152 0x4ce00b804f0a66 0x2fc51981e904fd)) (q (w 0x2520a5cbe30662 0x52c347868d14ca 0x146c43181678412 0x16f454f41698d32) (w 0x4cc43681690cbe 0x1392027c017009e 0x244ac89790822 0x4ce36d803d0152)))) (q (q (q (w 0x2184453832709b5 0x184c07880ed022e 0x16f44d2896909ca 0x13c00081330db6) (w 0x5c204803d0152 0x2474684892e82d3 0x1b6c0998169124e 0x13c000803d0152)) (q (w 0x16400b4133802e 0x72c104801e82d3 0x184c06a8863107a 0xbe432f8169043a) (w 0x21f443f886d0006 0x13c43980170002 0x7e004813310ea 0x2a7a027c6371699))) (q (q (w 0x7e00b8133003e 0x75467d8ce7017d 0x45c2e684188267 0xe8c2f188b50cd2) (w 0x2db405f81a3073a 0x5be0a5868d14ca 0x9c405f80310719 0x82427d83ad045a)) (q (w 0x1a640b34177880e 0x25ac024889702cf 0x2a6400483e30c1a 0x77c05f417d8012) (w 0xeb40338057045a 0x15e203837709f6 0x21c61a89fb09d9 0x2fc3478192810f))))) (q (w 0x229c51982090296 0x16ac4c385730a36 0x26ac4d280430766 0x15c04381c50002) (w 0x15e36d85c302fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,8449401510561984847912),(3,1121515618521759816),(4,1876181),(5,11946795141),(6,38387195238940657974583321),(7,14631420108),(9,1148513573028438056),(10,124523196671875395038265349),(11,136354811265121),(12,4665503911648129457602633107906601),(13,136903627808969),(15,125906295988248),(17,1589817399853654021),(18,462801633311871894194208710472142952767494),(20,136351857311768),(21,71949901207719210303753521090372108293),(22,1148539961307512977),(23,69219305176157872622583941),(25,7674624745370176069774),(27,123155570753623),(30,16711868569),(31,262472607989657013525521047569),(32,1107989974220062867),(33,106691614727630547883204633),(34,479138676269297477410435337140748536774681),(35,11611185192),(36,1121515609998917704),(37,14021110830164813267021),(38,1031415583864848424),(39,8449401514412154790033),(40,1148554254690082902),(41,7748821409414953139532999556612128),(42,41376602896702803017405187641793912856),(43,75264081785073280945152025),(44,16711983144),(45,1148522370866471047),(46,314467903508127370567257235481),(51,12349489316),(52,217710416240657),(53,10330559504839539302405),(55,10330559509787341668357),(56,1416241617112322320975169039502359455408005140),(62,17114792032),(63,1148535013505179793),(64,79723788034088),(66,84121834545192),(67,314466996703028148109299752985),(68,8523301065852458090536),(69,1116976830026489993),(70,79723788017704),(72,84121834528808),(73,314468810313127516583399710761),(74,125906027954310),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,1876141),(80,7379346223155702169641),(81,7379382251952721133609),(82,16644251702),(83,130857387475110),(84,14362550358),(85,1032474032877278137742098857990),(91,8117504253867792375965),(93,569508035374330716687237693480),(94,1148532264726044808),(95,9798992004),(96,1216014784571498502),(98,1013428677710069917),(101,32156158298488715122105975832774935375077676679193),(102,118210990153881),(104,15369388205),(105,113260906021007),(106,3837359656630367862801),(108,38219848675879470237024666455193755672),(110,905324690909896839),(112,213862125658167),(113,14227914836),(114,2576128494085509559739884614524953),(115,9408839364680615092369),(116,74961850325703955430187017),(117,16711876791),(118,31133418915280304348667921),(119,1499169),(120,31435871731112846156963862),(121,140202632216748),(122,8043717261627418091656),(123,7674624743720103247912),(124,948327659004252305221149712408),(125,4685909891718528180241),(126,1121514518138265747),(127,1148548762098712766),(128,229263543664762),(129,12349448325),(130,3726679198787596525600),(131,402911936814955975608992307457888669081618),(136,124825649627337668176429078),(138,8301940144665598804103),(146,31435871780660140451487751),(147,2287643989510319243286),(148,972878685320454276),(149,8449626666350674223124),(151,31435871776152142173732896),(153,7969822188495894102161),(154,631423777755140872549398274111),(156,1117016417478754461),(160,123709488275657),(161,518611430832136244506332579974539439956006),(165,8449626718036446224530),(166,7969930299075065339973),(169,49183545462248624233591164690885697557),(171,1107989974287310998),(172,32038969437731422594195460),(178,1458340),(179,9187509991783710400669),(180,125906295988264),(183,334875902583115640624385174438828581322777),(185,616559127149050268944202792993),(187,1031442524517146664),(192,945858736622321811),(195,2056376),(196,11074052136),(197,8302034751047588880529),(198,436893148481191968),(199,7674683292164526555269),(201,15369388165),(202,12416639129),(205,172883715272965400055271010415038276583479),(207,1532083),(209,15369281669),(210,1148522918877257861),(211,9408875425917187055816),(212,122416283404793580322078724),(213,115457101795689240354684944),(214,15302664292),(215,16711606436),(219,67102393526067036201074820),(220,8523377664984241242311),(225,10330613544186575724551),(233,125732085661053922656460825),(238,2150190459327278674972664356052996),(239,1466515),(240,123324453603624736397033538),(241,1507506),(242,1072094461327004662373011423257),(243,4665424676533369262663500282511401),(245,123155504037921),(246,9187478466036428816584),(249,160531382312964),(250,160535408844804),(251,117108525678739),(252,1724948479425716256),(254,17114259609),(256,9187446923794593243177),(257,15235219620),(258,122112945239818895620382742),(259,68916741670855888661446813),(260,14429692051),(261,11437445230550092996630),(262,140202431127709),(263,1026915284114505769),(264,436899197473046560),(267,8043753310768690602117),(268,7969700589106730508421),(275,15504023725),(276,2251607453362558651177463149805572),(277,828752501121523752),(279,127005338427432),(280,118209782013992),(281,140203236188200),(285,15504023735),(286,819750800901324841),(287,15385413276986585555012),(290,210015244574767),(292,31133566412661804285370376),(293,3800484190580992712745),(294,65139433208091310841994807934703960110),(295,99135754568056224505602065),(296,572010485298741280),(301,15906668685),(302,38387453524891685003911241),(303,101716034101288),(304,91820295004200),(305,16644030560),(306,101716033871912),(307,262474421304599455325080461333),(308,828759099600830504),(309,1116994424628510761),(311,1040432680737505320),(312,828759099466383400),(313,262470492148165809933201719345),(314,567511831393255470),(316,136903627710504),(317,6288240255593688089911211380121622),(321,140202162454711),(322,959382182840967301),(323,103374594950229797806350343),(324,12483674284),(325,125906430910637),(327,139649050722388),(328,31435650370187261385113608),(331,108210667240147478122979360),(332,1396146124343336982),(337,4685909891720541372436),(338,279245718563242001),(340,61029741084711),(342,1126023616599310493),(345,59930095222830),(347,1148538315999994006),(349,119860593524838),(354,8301741978034784763944),(355,97318524297256),(356,557140121031371559899413872797),(358,1148544913472086056),(359,11678351524),(360,8191178624776166097041),(361,11879456808),(362,186922815889476),(366,1499315),(367,75263491268572795797569560),(368,125906430869637),(369,123709353959581),(370,9408798830634432864296),(371,136901949841558),(372,4685968444013859553312),(373,7748194937404992988558750296588350),(375,119989097627472091896922116),(377,140199612096657),(378,1507492),(381,1040435979809603719),(387,31435871731117794429165575),(388,136903493189785),(389,118211795853465),(391,3579091728798478155793),(393,16577396900),(394,9408956488511255027847),(395,1148539963522310316),(396,1148553160816287934),(398,58492928527080002236423593118987919380),(399,31132127499066211769253910),(400,38387896246749454301323311),(401,12416639016),(402,140199410892957),(403,1507475),(404,15503982688),(405,31133049957863237821300743),(406,15369429032),(407,2023608),(408,125909249630341),(410,981871040161447976),(412,125909249589288),(413,33551455035463848864268334),(414,74961444497329386017726473),(415,15369781421),(417,71939794170730649237487798),(418,228704928792601),(419,5030592243225893099462214679855129),(425,14161477796),(426,9150566955790159380496),(427,1032474033024874610529271300142),(430,990889785295085701),(433,1532068),(435,1148544913069760644),(438,8301741978034516303912),(441,628943060570866151695617171481),(442,314468809722822690777894035481),(443,16711622696),(444,9408807852129016610960),(445,1148519072331235368),(446,16845742213),(449,8781677114163687981231),(450,1116972981668618280),(456,1013427026496037017),(459,1499289),(460,968374537145409671),(464,876646),(465,1031444175261040773),(466,5699671567436432561675159745314848),(467,954875284611965060),(469,101166680703016),(470,12483698728),(472,84633957858827069777190932),(473,2150190462954831095240876706045977),(477,4686022490507453284431),(478,108202698242201285713911815),(480,31434764813860839572635665),(481,12027736546106405347334),(482,17114259480),(485,7969952817073873887303),(486,968387732828266536),(487,1040450275608486041),(488,1148544912062472232),(490,614084151735684356859524358184),(494,123155772538913),(496,77077507525141292794757254),(499,1343635),(500,1148536116775346377),(502,1121514519010779269),(503,314468810091798113996593709081),(505,140202430668945),(509,689131016531509288),(510,1108003718585311385),(511,990909030104375495),(512,8818480503926320889992),(513,3449113),(514,136354543100117),(515,15369281576),(516,16711622809),(518,1022569908321378652671854321702),(519,609129370887500983591545225351),(520,5050844916272896769773550717706264),(525,15385039467770273931300),(526,12913153249393488019533),(527,67707815851239060127588448),(528,193520556703769),(529,140204377366732),(530,15053020595190753755202),(531,10268893316),(532,110510717607976),(533,14362132566),(534,4685896380920115945494),(535,1121512861085384728),(537,1013430876867469472),(538,17114595424),(539,38387896273771601955577897),(540,1040457423105220809),(542,1711434935321591854),(545,4501460464282242752585),(547,1148544912465666238),(548,8412688192242478792836),(549,1859768),(550,12349374611),(551,1108012517094187048),(553,93997819861729392307134505),(555,140204578291884),(556,3579091736498885025817),(561,1117010915356762244),(563,15503392792),(566,136905708208168),(569,15100739608),(571,983027757818548724374880436228),(573,119860794851473),(583,1013428127551529143),(585,119860794826897),(587,12349120552),(589,8449622213886123122834),(591,7674633752568625430568),(592,8302034753247350726816),(593,4990007617582904154594447344156804),(594,1121514519010926725),(598,1026874047126118425),(599,4686022494354065981472),(603,15238280673311429681177),(604,972895731307323525),(606,80274080735272),(610,16711876792),(611,129757741613096),(613,208915397189701),(618,1031434828808077446),(620,12349448232),(621,6789108968389319213201),(624,83569393713185),(625,2039991),(626,15369183272),(630,25636626539),(632,136904230830134),(633,1013431426018943109),(634,1013420427614298152),(635,123159664394264),(637,12550865060),(639,1108009767845683387),(641,999917878962077846),(643,16711622839),(644,981902929958609095),(651,1002816060207582233216747094020),(656,115457101795687592563761191),(673,20937430271891785886033951411335774216),(675,8412679151501206798377),(676,12986944724889436946449),(677,9076820523440733282439),(678,569519521387264314459261501481),(679,1031421082832273448),(680,968387731620339857),(681,689131017068421252),(682,1507511),(683,9076816015442857910427),(684,9372053999211693621403),(688,121510330744989),(689,130567899610972431472295942),(692,12819292332),(694,8302021240249377857686),(696,31435797944143150066507784),(706,8052809881137044397161287738605572),(708,67102135280663800793243798),(710,314468810091802612647814774830),(713,1040453574143393927),(716,8191178622027387027601),(720,972878684850028560),(722,8191322743263783526545),(723,14942785995908504469570),(724,74961702841850857367634065),(730,1012738016197838503595624103961),(732,1040453574210543748),(734,572010484829167671),(736,15436906723),(740,572010484828979232),(743,8782545830989163036153277271318553),(745,16644833407),(746,12483698833),(747,75264745530076767558377497),(749,968384434159108228),(757,9076816019291618295955),(764,108202919607636518232317959),(765,9150566931600166232104),(766,107606942560391631863455812),(767,9150490370406500933672),(768,93695662009130803683049476),(769,31133418946813199529615377),(773,13208364209366676987945),(774,572010484828921881),(781,74961370714858347658657938),(782,314468205850073573737623715848),(783,1148553159608246462),(786,112707257532462),(787,572008835561480217),(788,15237402456538739040278),(789,12544240881519320178708),(790,980554900497293905711617032224),(793,74961370638297153993252904),(797,1148544912465666214),(798,11601851327384144250604490246502247942785698250758),(802,3547433),(804,120411020501149),(805,1648386740299874350),(812,64078676821784238792040472),(813,210022760964158),(815,14362001432),(816,31435650325147966375198728),(817,64381203559728006187499560),(818,15369347237),(819,8523413693781125963953),(824,1071978770998018193),(830,1927607717301207090),(837,76773578686007688514822160),(841,569520428081629025431142531113),(842,77077544355573548006752413),(852,1012719580079089380500709834777),(870,311992929939422362203222278210),(883,279245718563225617),(885,1441205211233648665),(886,833265998501306502),(888,1823994134176776196),(890,1842008532686258180),(896,26374651950),(897,3547447),(898,477411250738151442),(899,120957017759891),(901,3318029),(903,3318031),(905,3547409),(907,3252501),(908,108202698242201285109932073),(909,120960709206169),(912,25994340335139282386731012),(919,3514649),(920,3547417),(922,3318043),(924,3252517),(926,3350821),(931,3481897),(934,14352044320389790793794),(935,14499618272979467206722),(936,14093884496543828656206),(937,14942340130748496445506),(938,27112849454),(939,27448393774),(942,1878052727767605274),(943,12618036865012607426579),(950,31434358922440823179313160),(957,3547457),(958,3252551),(961,3252585),(966,3481929),(967,89464311009554755215458329),(971,14610298737421724516418),(973,3318111),(974,262472305868950137102397882384),(980,136903627808964),(984,4685864854624353722423),(988,31435650338658765257310216),(992,32039670540121858879045636),(1009,74961370638297153993244804),(1011,2924897),(1013,13245230645675735433224),(1015,3449191),(1031,1265563178176782358),(1033,1040455222470844551),(1041,1121531561441304760),(1047,1585320400316006417),(1051,446468079780808867878660240621650149703686),(1061,972891882211819653),(1069,68916741666351189388239046),(1074,1720444884026662999),(1079,548888),(1092,9371972920119111884869),(1114,1108005919353659542),(1116,127001042673703),(1120,74960779977662785447960598),(1121,186923084324932),(1124,136354543165644),(1128,193520556646417),(1129,1860056471401062422),(1135,10367642179909597126688),(1148,1531279404750774345),(1153,3136252754899148898312),(1161,12618144960200965808201),(1165,31435650338658765123092488),(1190,31435871731111196889497625),(1195,14647012062339038109700),(1202,117110270566547),(1210,107598235323386772274356229),(1217,1585320400316342304),(1228,32038969437725924901666820),(1238,15089828501747556081668),(1248,210015244501054),(1252,3416421),(1255,3383639),(1257,3383607),(1259,3416445),(1261,4501460470880117825568),(1263,10330505466592283009046),(1264,11806353090425982754833),(1265,8782545827966774614565968322756633),(1266,28412966877236173258014740),(1269,38387453520386983515840553),(1272,186922815889428),(1273,9408839395470833500310),(1275,26575978542),(1276,3383679),(1278,87971467518092),(1285,119302649348120),(1289,3579091736498884837398),(1292,12416393256),(1295,15385052987366054633508),(1297,3416405),(1299,3514721),(1304,589329277375936477927898816520),(1305,999917878962102407),(1306,1720444884831944759),(1310,828748653367836808),(1313,120956816400531),(1315,3911115110478942584878),(1330,9076770979996205916295),(1335,123709488152729),(1336,3383655),(1338,1148553160883421371),(1341,13134550210374361784393),(1342,118211795820677),(1343,7969930301278451204229),(1344,4501473983878291660877),(1349,972894631259349149),(1350,136901412503606),(1351,29319919505397767626555414),(1352,972888030699503761),(1356,136903425769556),(1358,1121512867863625752),(1360,136901613240344),(1361,1396185707164614694),(1376,123709488177287),(1378,3449175),(1381,3449161),(1382,222109872504895),(1383,4686022494356415168544),(1385,1441221703438303264),(1387,3137847),(1388,38387896201690914952200230),(1393,3449129),(1397,1878058225996832845),(1402,945853788819996819),(1403,3121495),(1404,1143998428126150782),(1405,26297162157932335384018966),(1406,1026939476592099475),(1407,25502253147),(1408,139654687866976),(1409,26297272838396777641328665),(1410,572010484829167686),(1417,8302007711854417354902),(1419,1121531561441165465),(1420,1531279404348096585),(1424,1787965337157812228),(1427,314473646274736963220564008998),(1430,10330613552982870114321),(1433,59379332571156),(1438,8412616117598292582454),(1440,2150175607069896720337864199553028),(1443,10957834409676634619940),(1447,255041945365640247503338283028),(1449,1860056471401062438),(1451,990879889489010821),(1455,436889297707237393),(1456,3579028655863706583048),(1458,3800484194429417726025),(1459,18740379517029239962648584),(1460,2793753),(1461,1265558230038773780),(1465,1148555359906676919),(1467,139654687866934),(1468,3136315805293932101652),(1470,1148553160883396798),(1474,1108012517093875847),(1477,136903627808952),(1479,89464347903039054343880729),(1482,210019539738718),(1484,74357719596934553090506952),(1487,2810153),(1490,31434358890913976117501960),(1491,13134536697924534214661),(1493,4685972950911753486402),(1502,13208765030283403345958),(1508,1040457422433992870),(1509,99135754568056224505733137),(1513,1040432131183337622),(1514,16644841598),(1518,8781650092566125265041),(1519,3800484190580992712726),(1521,125909249663177),(1525,210015244632126),(1530,136903627710648),(1532,31133566403654604560826376),(1535,936844940499099788),(1539,7969961828125110313095),(1540,210562987048992),(1541,572010485097414688),(1543,1396163717401862163),(1544,1396149973036507155),(1545,38386973864499874327953428),(1549,886471457437845056170932953120),(1550,136354408882380),(1551,62870636594536924620849285),(1556,31133566403654604560670725),(1558,3137817),(1559,13023973324872827199510),(1561,68916889244808477934878877),(1562,3113067),(1563,120960709206217),(1566,8523368657784785150088),(1567,136354073288905),(1569,1720444884831576111),(1571,8412688192243150422148),(1572,14094708658021262041135),(1574,1117003217700716560),(1576,8265136754348713410696),(1577,210015244501039),(1581,229254953082957),(1582,1148547662855405744),(1583,124826092322162294569361431),(1586,10330559509787811454981),(1591,968378385771675814),(1594,1148544913740849353),(1595,8191210155471317213326),(1599,1616826354777866278),(1600,3099350254604404178948),(1601,108312969494662),(1603,51509735027119074550266493384966422532),(1604,10920940888539839766533),(1606,1711567977705144396),(1607,1148555359436914878),(1609,208915397386317),(1610,10367538570177045381128),(1614,8265123248502197600412),(1615,37887298265750795507885342006801834129),(1616,136902620463176),(1617,10330613570575056158737),(1622,59485508650031222213458178638443257922),(1623,1711554781082427469),(1626,136903963369685),(1627,7674638256168252850309),(1629,222108462751785),(1631,127008761110703),(1633,74961075566961964667256977),(1634,119688342092277903713206338),(1635,4686022487209387999264),(1636,123709488275639),(1639,1531279404347629573),(1644,7969898764533436194949),(1649,1878068120661958733),(1651,7969822190145161535621),(1660,972878684849627145),(1662,972895729361354905),(1667,129757876101284),(1670,129757876101316),(1676,255044968012293734397450125334),(1679,123709488275613),(1684,436899197472735254),(1685,1531276106215890964),(1686,1031448023216103557),(1687,12617964804669589348377),(1700,1108012517094449353),(1704,140202162692249),(1705,31435650307130816536387592),(1711,9076770979996205965462),(1718,7563957791726800871560),(1719,1441205211233591313),(1721,210015244501047),(1722,12618036865013211799574),(1723,255046176163273530137538510873),(1738,1396163716931960851),(1740,68010268680581851062206621),(1744,1071983719337238694),(1745,8302034751047790600349),(1746,1396185707164614678),(1747,127008962617545),(1750,170979897286676),(1751,8301863581822666064008),(1754,1148518522240155798),(1756,71637267500358471861739718),(1757,1878068120527716429),(1762,1148548762367180998),(1763,140203236311206),(1764,119311306506264),(1765,572016532814282784),(1767,8781650092015966797969),(1768,572017632325910560),(1769,981897982155882520),(1771,7416370328338242347144),(1772,10330613552982870097937),(1773,8302034753246813823129),(1774,108097937136992260),(1775,40877614983828106289944744062851145801),(1776,136349710737540),(1781,1261030437329993745),(1788,3210030736638981873668),(1792,38387305910397901178683438),(1794,1121515609998917656),(1796,130855843766437),(1797,136904231075936),(1798,1108012517094187174),(1803,99135754568063921825587268),(1805,115154243070420634778779670),(1806,999917878961954963),(1809,8191327264454791602311),(1811,119687567288493311217205314),(1813,262470492295739760873408970758),(1816,1108016365720846471),(1817,262474119257666047147497807878),(1819,1544748417559986184),(1820,13208422760010325221414),(1822,1010197459362780702218998349890),(1823,14647106643980540108804),(1829,8296352310013454361379438493581316),(1833,1531279404348096589),(1834,160531382312981),(1835,14094852773211485651023),(1836,4665484110048257434146167671890056),(1837,1720444884832075831),(1838,732948758679150140506897448964),(1839,127007486189734),(1843,10920940892388331790341),(1846,9408695262138332397718),(1847,25502253107),(1848,99135754523020228232028167),(1849,116561655931021),(1850,222108462866487),(1870,1117003218775326857),(1872,129661980063560699528552469),(1874,136351724003460),(1875,15089819494548301324294),(1886,936844940499099784),(1887,9150575965739267915933),(1893,10330568516987066195975),(1895,15975348768584748933125),(1900,1261048029516038161),(1901,7859249834636969451655),(1903,3579091736499086163988),(1904,31433842382079911780335633),(1905,85772108308513),(1906,972891882211549317),(1909,1724912745834659862),(1912,1022421581367271574),(1913,812120100794327292644304298005),(1914,240186664672854735527751106568),(1916,38387305919409498479935534),(1917,3579028655863706599444),(1921,8781663611061588770958),(1922,84628386433217748785111057),(1926,1261048029516054545),(1927,4828673498901657855899708563868053727231492100),(1933,1117002668414541833),(1934,31435871731111196889522201),(1935,3800421132487614603289),(1940,1441182120482775072),(1954,119860794826885),(1961,1108012517295775942),(1963,876598),(1968,25994340335148078815395844),(1972,1148544913740849359),(1977,999917878962077875),(1991,75264044945690460454854788),(1994,1148536114761842854),(1995,257503921063106825663432237064),(1996,14942245541958624911366),(2002,14020011941960398577737),(2006,127008962699471),(2007,123160135065756),(2012,127008962617540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c00b851b02cd 0x7c00b800300ae 0xd3c382867c82cf 0x37440868ea10bda) (w 0x15ec1518b0504a2 0x5f625881c50d66 0x249c0b38921151a 0x2402b891f1252)) (q (w 0x5c00f80010006 0x14dc0bb889680af 0x101c1bb831308da 0x59e004814f0b46) (w 0x25640b3805d1531 0x17600485c301c6 0x17402c80871941 0x2da469541678b86))) (q (q (w 0x152c007417782ba 0x39cc05880a30bbe 0x31c5ff8ebd196e 0x241b182890baa) (w 0x782051c09f0396 0x1d0c01d89d71d4e 0x7bc0d1878f017e 0x53c2e182090146)) (q (w 0x1084240847f1306 0x71402185ab0ae6 0x1b342a08177114e 0x23444c1848110c2) (w 0x261c02184210b56 0x7141b989ab134a 0x1b6c03d85c3010e 0x16404381670bae)))) (q (q (q (w 0xc00085c300ba 0x17600b801f00ae 0x3e644ef8acd0749 0x434087800d0e42) (w 0x1c60e2861300e2 0x2b45ff81a3059d 0x35423f88490396 0xee410f80bf0f72)) (q (w 0x82404f80710076 0x7140068921111e 0x4493861300f6 0x24a4004891f002e) (w 0x24740b48a8d0006 0x7c00b805700ba 0x289c4c180ca801b 0x7143ba87790806))) (q (q (w 0x2d840558728802f 0x147c67e401f82ba 0x20c04780be8077 0x188470d8c3480af) (w 0x17610e81210766 0x8f415885b11e05 0x193c40983c91cbe 0x20e36f897680e3)) (q (w 0x21e006800912da 0x52a047c47310f1 0x28e28a868f03be 0x2ae00684e5011d) (w 0x3427b803d1321 0x126c10488a4815b 0x8642a940b18dbe 0xb5c55140c782da))))) (q (q (q (q (w 0x9643a0816513a6 0x28442f81a30586 0x5b40638e2300be 0x75c09b858f0412) (w 0x87445286df0a32 0x1b7c05889670c26 0x27f2050c6df17aa 0x42c3468be30172)) (q (w 0x2a4405f81df02f6 0x14bc0eb809f022a 0x2294058cd2d084e 0x48c31e40b98dbe) (w 0x184c3d880f1060e 0x2e436f89a712ce 0x197c258821d069a 0x32e36f8bd48173))) (q (q (w 0x32a078c21d0819 0x2ac05680a10172 0x23e006808f010e 0x262a050ccd90251) (w 0x2ae047800d0652 0x22d42dc81a30745 0x3eb428c81370b1e 0x7bc0b240ad8d46)) (q (w 0x2fc08485588173 0xa240cf835d032e 0x16fc5e48e0d07b2 0x268a084c6a3044e) (w 0x672056c6df015a 0xaec09c8fb908a2 0x42e0eb86df1346 0x1a0c6f08af5017d)))) (q (q (q (w 0x3c0a08ac1930d0a 0x164432780cf07ae 0x1a0c156810a819f 0x33c08a410b8cfe) (w 0x1b7c4d186850216 0xa242ab81968217 0x2409c8b990ca2 0x2bea08ac2270b7e)) (q (w 0x8f415781bb022e 0x18141d784750426 0x193c2c88f53019e 0x75c058810b022a) (w 0x26bc1a685bf0962 0x1b7c4d184e50dba 0x2b432f88a5015a 0x2ac36f808f010e))) (q (q (w 0x21c233887c810f 0x54c2674087811e 0x23e17f83050cf6 0x15c53284d50831) (w 0x52c0f5868d0952 0x53c28d820902de 0x44c58059043a 0x2ae0068699069a)) (q (w 0x23e3a087a5011d 0x1d1c3c781ef0201 0x10f2056c7630ece 0x2c63a189d71b76) (w 0x2c43c781530255 0x15cc1d7850b0d1a 0x19ec08b8b5301e2 0x2b45518305011e)))))) (q (q (q (q (q (w 0x170c30984370c86 0x874004896d0006 0xd34000898b00b2 0x21c4c886990d66) (w 0x2ac44d4059801a 0x344c8805912ba 0x344c88e0b010e 0xed404d895c80b3)) (q (w 0x84c5b38b0303d6 0xd34138826900be 0x1b6c27d8993075a 0x25b40a7840706ee) (w 0x484000898b0012 0x288c6dd8024811f 0xeec1df87631b5a 0xd343598375060a))) (q (q (w 0x3c7c10e84b10242 0xc2e1808f1c16 0x25b4000898b131a 0x1644bd8009001a) (w 0x166043800d1322 0x23e20380a302c9 0x3c32055c6b30201 0x2bfc246882118be)) (q (w 0x1bd43e0862f0f46 0xe241c08e2b098e 0x3a41fb83f906fe 0x8942f485f10bde) (w 0x269c00680030426 0x259c0048977010e 0xacc3cd841c815b 0x592067c6c10eaa)))) (q (q (q (w 0x19040568aa305ae 0x1e2439486b317d6 0x1b7c05587631822 0xd34043840700b2) (w 0x101c04780ab1066 0x16436f8bd500b2 0x18d427f82ba811f 0x1a8c2278d070512)) (q (w 0x268c2df82271f5a 0x16436f808f080e 0x2fc05182e0811f 0x1b7c1358ac10412) (w 0x3e642b140a3829e 0x2d9c65d811d03ca 0x2b603d834d0eda 0x19ec0588369171d))) (q (q (w 0x35ca058c6b31546 0x1c0c4eb883b019e 0x190405680b10ec6 0x259c30984370c86) (w 0xc2e1821d0146 0x269c35984e7001a 0x23c0048977114a 0x28e04380590dbe)) (q (w 0x2fc41d865b1c61 0xbd40d1832703ca 0x1002058c5bf069a 0x34341a18b851ce6) (w 0x2ccc170862f017e 0xc14551815105ae 0x1a8c2df834d0012 0xda412940e9837e))))) (q (q (q (q (w 0x1d9c055874703de 0x12ac10980e90ec6 0x704104885f0212 0x4e403d80b1037e) (w 0x10e47d686a312ce 0x269c45280a31346 0x9ac00486c312ee 0x164047814f0dbe)) (q (w 0x1424425408f810e 0x10cc6cc80bf0abe 0x163c25385151582 0x2f52051c1cd0412) (w 0x23e02c86df011e 0x1ca4058cce31c01 0xeb42a740e98d66 0x3a40ad805f06c6))) (q (q (w 0x48420382130446 0x338c01240e98c4e 0xefc3b18dad1446 0x960908b03060a) (w 0x70442f8c4d0099 0x170c012821301d2 0x269c1f186b3069a 0x244bb86270b02)) (q (w 0x341c335854e809b 0x8bc16740e9880e 0x102c2db4101880e 0x40472f80e90272) (w 0x268c2df82270672 0x189c2b981cd009a 0x129c36f8985114a 0x88c058404d8006)))) (q (q (q (w 0xed46ba8b030f66 0x12c409086b3069a 0x8bc00240b18c4e 0xe9c1d682890062) (w 0x341c19c863506c6 0x2c44d185bf044e 0x25dc4d3898512ce 0x24203804d0dbe)) (q (w 0x21c02c808f0006 0x9610e8024800b 0xaec33f86830559 0x3972018ce5f0c12) (w 0x1fdc39b80650c2e 0x43c3a7874d1c66 0x1d9c6d68ce30e8e 0xc410983050ec6))) (q (q (w 0x944d185bf1b4e 0x189c1d7857f0b02 0x2614452812106ea 0xd3400185c3134e) (w 0x1404183e30d66 0x21c02c808f0012 0x2f72012c0590dbe 0x62c2d481390c9e)) (q (w 0x268c42f85730956 0x3c7c1528627075e 0x259c45283750242 0x25dc4d389850a76) (w 0x1b7c018c34d029e 0x23c0048005004a 0x164065808700b2 0x96046836c800b))))))) (q (q (q (q (q (q (w 0x1cf437a821f1cb9 0x1664008c8c809b 0x136087810d0099 0x1449186df1259) (w 0x38dc3af4005801a 0x244a006c6f5135a 0x34212805915ee 0xcac5a783890702)) (q (w 0x1ec25886b30776 0x338c26581d2801b 0x1345cf8e4a8107 0x136086810f0962) (w 0xa22041c08300b1 0x31fc71c4087833e 0x2fa046cb270cea 0xcb4002408f8e0e))) (q (q (w 0x32e00489768163 0x37aa074c00509c6 0xec2080c075192a 0x387405f41099d4e) (w 0x5242c78ac1005e 0x734349402f891e 0xe5c00240a38146 0x1694332804e8217)) (q (w 0x1415e82c310be 0x32bc5d5404f8162 0x288c4eb8a270842 0xdac25787730ef2) (w 0x302c4528573009e 0x1acc4a880ef198e 0x268c074810b1106 0x4564c880050476)))) (q (q (q (w 0x289c029412986ca 0x1d043a489d713f2 0x7d2029c6b30e86 0x14c12a82590042) (w 0x2c42e189f70e72 0xd3c63782130252 0xb744c881150692 0x254417b8f5701de)) (q (w 0x163c0274021800a 0x2702027c021114a 0x19044fc89d7019e 0x12bc3b887730c86) (w 0x3bc2e1804f06d6 0x1acc17b84e71eae 0x168c002823b1346 0x28c452404f8042))) (q (q (w 0x8ec010804f0692 0x3192010c0b1000a 0x7bc0fa80ab0e52 0x2c400280ef0b86) (w 0x640e588a4809f 0x94c03a885f0147 0x27dc0298739009e 0xbdc7ab80ef0b86)) (q (w 0x2c4085888312a2 0x52418d834f0252 0x264463782130d4e 0x4541a4823b01d2) (w 0x372a027c00505ba 0x13c2b98c1d0c4a 0x170c4c88115069e 0xba027c00501de))))) (q (q (q (q (w 0x184c4b3804f0a2a 0x8ec4d180b10042 0x167400c4021800a 0x72c141835f1f2a) (w 0x8ec16e82c310be 0x844d780050162 0xa543ab80588033 0x34436683250a8a)) (q (w 0x10842d5845f195e 0x1de451189d7144e 0x229400c86eb0ee6 0xb742e1810b1106) (w 0xbdc2738f5701de 0x844d78951000a 0xc9200cc0e91322 0xbe00282dd01a2))) (q (q (w 0x82401783990129 0x1a9c1fe837903b6 0x1674051800505ba 0x641a482831f2a) (w 0x14058823b05ba 0x26bc36e8021135e 0xa2c2b440198042 0x524010c2e7000a)) (q (w 0x6600280190a0e 0x141c010404f930a 0x138c0274021800a 0x42c441404f800a) (w 0x269c0be899080a7 0x1411d82f71346 0x16602780cb00a6 0x6da04ac1cd036d)))) (q (q (q (w 0xcc45f1833f1192 0x14340830d0622 0x103c04740a3839a 0x1416e83950ace) (w 0x27c04a408f839a 0x64a047c08f1192 0x15a204fc00505ba 0x2ae00282dd01a2)) (q (w 0x28c253809f011d 0x23c04f8ea4811f 0x20da051c0050156 0x273c5658ecb1226) (w 0x20b441088270e62 0x34086804d0106 0x2c42e1807b076a 0x3635984b10776))) (q (q (w 0x2547788be31191 0xb841458ea50107 0x344b380a30156 0x268c4a880ef05ba) (w 0x22944d380050476 0x14c065804f00b2 0x23c1458082801b 0x259c055809f1d4a)) (q (w 0x268c452800d0c26 0x2c4002823b00b2 0x1a8430f8c3e801b 0x108c0de405986be) (w 0x2fc337817b0c6a 0x195402d82a70562 0x141af82dd1cda 0xcc41f0884a8107)))))) (q (q (q (q (q (w 0xbc02d8083011f 0x1402c835f0476 0x5140478ea4805f 0x8ec4528059005e) (w 0x53c29c800506be 0x344d7801900a6 0xcac00f40098012 0x8443308425009a)) (q (w 0x1ec1da86130522 0x170c4c8800912ce 0x12c402980b101de 0x8ec4d189510196) (w 0x1b7402789a7000a 0x2fa004c00d135e 0x840a2813f05c2 0x14004850705ba))) (q (q (w 0xf3424b8c46800b 0x1c6c2b085130976 0x5fc19a4009800a 0x51c0618081036a) (w 0x824331800d8396 0x861b481068033 0x22017c18900cd 0x12f419a40099432)) (q (w 0x147404e8170809b 0x23e462d82ea809f 0x18406040539446 0x78a02dc0df01b6) (w 0x199c61e4061833e 0x62405d82710406 0x13c09d813108c6 0x13e28e8a19013a)))) (q (q (q (w 0x19ec25a899915b1 0x288c20d84cd03e2 0xe1c1a68d731066 0x82426d40678d66) (w 0x2060e3885f026e 0x20e0b5809107f5 0x16b41b580d702b5 0x234c61787710e4e)) (q (w 0xd5a047c1c5069a 0x10840c687cf0582 0x31241144095838a 0x1c0c4fc8b5306d6) (w 0x8c086811d0ef6 0x304c04787d90f9a 0x7141a685ab05d2 0x12bc5d58618811f))) (q (q (w 0x121c66282730f06 0x71460586b3012a 0x23e047857d069a 0x310a04ac5fb10bd) (w 0x109452386a9185a 0x5c1b586b3020a 0x15a200bc1c5069a 0x82418d80bf0206)) (q (w 0xc8c35382dd0292 0x1f9c4c1409f8462 0x62411540a394f6 0x15cc055c00d017e) (w 0x23446b9883d0163 0x8243e7883310da 0x183c1c3823f013e 0x381443d887d10e6))))) (q (q (q (q (w 0x1abc28d803d0002 0x30600283770d32 0x30e0e2834d04a1 0x183c2d5823f0f9d) (w 0x174c06180c08197 0x1404f8924819f 0x35e1bb855481a3 0x247459e81c50195)) (q (w 0x33c068891f124e 0x1abc28d8b8b0002 0x35c06083770d32 0x66a065c0050ba6) (w 0x183c35980cf8146 0x25cc0b980490b76 0x35c00180e312de 0x19ec6434049800a))) (q (q (w 0x27e46dd8c11048a 0x1f3401184250e06 0x11435487d90f9e 0x7141a686b3074a) (w 0x144cb895f132a 0x2bac54083448047 0x16ec3598321148e 0x23c055884e808b)) (q (w 0x258c4b08209008a 0x1a64357851b0002 0x36e06b800306ee 0x8fc41984ed002d) (w 0xc01180db070e 0x124000851b01ae 0x2e2c34c86af0182 0x267c00b40df86ee)))) (q (q (q (w 0x15cc06d80df0c1e 0x15f45c580490046 0x35c00180cb0aee 0x1a64357851b0182) (w 0x8e2e9800106ee 0x1e2412780ab1091 0x2cf43078209047e 0x34448f8927123a)) (q (w 0x35c06585730046 0x2e2c357851b0182 0x174c1bb80010d32 0x30c43b4023800a) (w 0x183c06740498152 0x15dc2be84c5000e 0x260449c83770092 0x10ac2dd86b3038a))) (q (q (w 0x14054887712fa 0x39646b68c9e800f 0x1260e582d30952 0x256c214808f10a6) (w 0x15f400b8327008a 0x1c4b58c0b04a2 0x24e41bb8001069a 0x2a443b81c51302)) (q (w 0x142e9842b12fa 0x1c2718920800f 0x2252003c5d30046 0x225c450889d002e) (w 0x9442bb857d10c6 0xbdc0018ee3069a 0x1c5c5803d000a 0xddc34c86af0a36)))))))) (q (q (q (q (q (q (q (w 0x1444e40178ba6 0xe1c307823e8047 0x225c44a889f0f9e 0x20cc12240458b56) (w 0xe1c307823f1df2 0x22540828891113e 0x13840118045112e 0x3d5c28d83770002)) (q (w 0x2e2c01e86af002e 0x1c2e983770d32 0x14a003c0071132 0x43c76c401793f2) (w 0x2b4c60881ab0b0a 0x1dcc3b187291066 0xe1c359823f13ee 0x2c46b94023869a))) (q (q (w 0x7ac104823f1066 0x35c49183210046 0x21e4359898d127a 0x2e2c4b68387007a) (w 0x1abc28d895d0c1e 0x26244bd869906ee 0x142e980011316 0x7b2003c0071136)) (q (w 0x311a011ccb51f5e 0x11600284bb0a22 0x21ca00dc01b0ba5 0x11425683ed0612) (w 0x142e980070036 0x23e25688628037 0x2e2c055c0050812 0x20f2058c5d3000e)))) (q (q (q (w 0xd3410e81eb0782 0x21f44368c510c22 0x420484ad10f6 0x2e2c00280070ba6) (w 0x81c25284b9006a 0x12ec26f80450f52 0x6c1f185d30a22 0x1294251401b800a)) (q (w 0x6e00d80b0806b 0x45c1d784530609 0x11610e85050a02 0x13040b28f451dc9) (w 0x28cc05f80450d22 0x1d743a940b18412 0x20cc16c843b02f2 0x16544e08ad91ba6))) (q (q (w 0x1cd405885730b36 0x21fc28d86990eaa 0x1acc19085bb043a 0x21ec4f586410c22) (w 0x1c256887d069a 0x2a8400285d30002 0x10242568003153a 0x174c00d80070a0e)) (q (w 0x146c34c86af000a 0x2ac35740b18ba6 0x1a64003851b0162 0x33e430e40ab8ba6) (w 0x2472058c34d063e 0xb0c0e380b10aaa 0x257c3088133109e 0x102407e8895000a))))) (q (q (q (q (w 0x258425688730a3e 0x174c00380010156 0x18c42c640ab800a 0x21fc0a18fa500ce) (w 0x87404686410c86 0x141a6887b0c22 0x21b454e887d0163 0x141c20484ad0006)) (q (w 0x6c00385d30002 0xea060c0050156 0x30e2e9803b8392 0x443e886f0161) (w 0x1c25688750ba6 0x155443640b1800a 0x1c25680b10197 0x6c05580c10186))) (q (q (w 0x14047401b800a 0x174c003801b007a 0x15cc41d8a348037 0x87418280450e06) (w 0x80401a403d869a 0xf449182dd0a0e 0x15846af86b3022e 0x1a6425d851109be)) (q (w 0x262c4c486110b76 0x1c2e980010036 0x102401d4035800a 0x1d45d2403b8ba6) (w 0xf643c885503d6 0x10646eb8c83059d 0x12a402b8c071d7a 0x1160e582090a36)))) (q (q (q (w 0x15cc3568f7302c9 0x35dc0f78067075e 0x257403d838717f2 0x263449e803d008a) (w 0x262401a896d0c22 0x8741a6803b10f2 0x6c4c585071246 0x1400385d30002)) (q (w 0xf431f867080cf 0xd344c48611011a 0x2e3a047c005043a 0x2b411f83690e86) (w 0x1904022895d070e 0x263449e808d007a 0xd44b689890c22 0x8741a6803b10f2))) (q (q (w 0x174c000801b1316 0x248a01ac005000e 0x6c03380350aaa 0x151a00dc01b1136) (w 0x6c4bd80070152 0x144cd4007800a 0xeac04381e28037 0xddc262403584de)) (q (w 0x21ec07c887c8077 0x15ec6b9803b0a56 0x174c0028001000e 0xddc19788228077) (w 0x1c306803a808b 0x19e29984c48077 0x244c5d5408786ee 0x38c4b7860f04ba)))))) (q (q (q (q (q (w 0x196404385bd12b2 0x275c5628a270096 0x35cc41988351072 0xbdc00186b30af6) (w 0x1a043c007000a 0x174c01d80870c1a 0x1a0c0c48f8e8077 0x141bb8b170612)) (q (w 0x377c07c8b94810f 0xb7c16e869b01d6 0x15ec43d887d10da 0x23600283770002) (w 0x21e0468045010d 0x23600285551249 0xed412e82111755 0xc493891d0c1e))) (q (q (w 0x2344ed81e305ba 0x1140e283770002 0x1c043857b0d66 0x282043c03b0ba6) (w 0x19c436408d8392 0x2d9448e40a18aaa 0x2a60028925124e 0x42bd80a10aaa)) (q (w 0x5f449340a1885e 0x35c055c929123e 0x1c1bb80a10002 0xee2e9803b010e) (w 0x44c039838b0055 0x1d5438b8e3f0e16 0x3ec091886f13ee 0xae2bd8d731076)))) (q (q (q (w 0x2b6412a82d70171 0x185401582bf042a 0x12c0fb80c71416 0x19144eb8a27022e) (w 0x20cc41c842d03aa 0x35cc1a6885f1076 0x132444189a701f6 0x1acc2bd899b114a)) (q (w 0x1c44180a5000a 0x7142e4402b8076 0x16ac25b87cc8097 0xbba043c57b1756) (w 0x2fc7658a8f003a 0xbec46f846508c2 0x219404389a30ea2 0xb740e289db12a2))) (q (q (w 0x15ec4cd860d125a 0x259460480050d66 0xd2456689f70e6a 0x24b40e289a70096) (w 0x762bd88a50c1a 0x74025c1f918a5 0xac003857b038a 0x16f4052401d8076)) (q (w 0xae00389771106 0x25444d383ef12ed 0x1c2bd801d0056 0x10241978b16803b) (w 0x149c075886d0057 0x7dc1e58718814b 0x218c41e85bb0c22 0x4015887b10fa))))) (q (q (q (q (w 0x1fbc00281170a4e 0x35cc1a68835085a 0x1c2bd80a501f6 0x362052c01d0076) (w 0x400380550a56 0x180c42440558992 0x223c48e89270266 0x42958afd01d6)) (q (w 0x15455080cb000a 0xec003857b014a 0x21c5674055803a 0x276c1288acd0e6a) (w 0xc4928929124e 0x15ec0e2860d0d66 0x429380eb000a 0x3944934087800e))) (q (q (w 0x1834001891d1252 0x1c02a808709c6 0x15600e80010076 0x196420485330b41) (w 0x282043c3e301f6 0x7402a80871542 0x2aa043c0070076 0x4003860d09c6)) (q (w 0x29620889588143 0x16f40548aa10aa9 0x15ec0508087014a 0x74000803b000e) (w 0x1a44623401d80aa 0x18a429083048077 0x13dc09089d313f2 0xd3400384e7003a)))) (q (q (q (w 0x29ec1908e0080ab 0x24f4022895d0c1e 0x189c4c485bb131a 0x1f7c00384e709ee) (w 0x74000898b00aa 0x56a043c0050d66 0x105c20f805f07ba 0x149c25483af011e)) (q (w 0x18444ae803d1e3a 0x1c9c0438f1f043a 0x4841a6857300aa 0x139c27b89890c4e) (w 0x262c00386b3006e 0x13c4002801d0002 0x380201bc01d1322 0x263449e803d9ca6))) (q (q (w 0xdc4b680070962 0xde002801d1312 0xdc12282231dd5 0x154313834d0f4a) (w 0x4844c880011316 0x7435984e709ee 0x744c884f1000e 0x7600281ad000f)) (q (w 0x2fc42d83c709e5 0x7341048da30866 0x1456084a70a2a 0x15636f8006806f) (w 0x33f2043ca190721 0x1c28c8a1903a2 0x4e4250800e811f 0xb0c12489a3079e))))))) (q (q (q (q (q (q (w 0x5b4063805f10be 0x1b7c28c856d0412 0xebc09b81d10b1e 0x1c36f88a514de) (w 0x2292047c08f003a 0x24b409e81951626 0x23c36f80070a32 0x1c32f8473000e)) (q (w 0x9400680be811f 0x22942c78036801b 0x65a012c0070282 0x193c144800f030a) (w 0x96c057866f0ca2 0xb4c25582c51ada 0x2b4a050c00503b2 0x20cc3b987551892))) (q (q (w 0x1cec0f98a1f0ec6 0x3c6c481810f1f32 0xe1c4d382f70006 0x29608e896712ee) (w 0x36104858f0019 0x3c3439480170e4d 0x3442f81c1014a 0x1c2d18d1f12ee)) (q (w 0x259c4d382f70006 0x23c452834d004a 0x1fa42fe4017803a 0x82052c1e50f5e) (w 0xc08c823f0e86 0x861c380a505ee 0x20ec381873104f5 0x36940378158814b)))) (q (q (q (w 0x14c3b18729060a 0x168c4bb8021014a 0xd344d38003000e 0x10140a782f704d6) (w 0x944b38007002e 0x14a00bc01d011e 0x168c3b187031076 0x8617b8003000e)) (q (w 0x5e00386df002d 0x7342c785150591 0xf047b082a4804b 0x169409c8ebe80a7) (w 0x163c029885f0aa2 0x27c0e680ef12a2 0x1c496802512ce 0x2fc005858880a7))) (q (q (w 0x31bc2a682fb0472 0x43c08680530692 0x259c03d83871206 0x8240e6809f004a) (w 0x25dc0a482dd0b1e 0x24b407780071992 0x1c00b86df114a 0x1a2005c01d011e)) (q (w 0x1dec3988ad30b0a 0x324c17540178382 0x1ebc416883b1186 0x240c608810f002e) (w 0x3c6c1a680210382 0x27c006892d10be 0xdc4b38615070e 0x168c68f89770b1e))))) (q (q (q (q (w 0x74359808f000e 0x22944a889a70016 0x2612005c0070dbe 0xfea005c00b00aa) (w 0x125c6f08daf064e 0x229444180071432 0x1f7c53d8e00801b 0x259c31383b50c52)) (q (w 0x16ec19088a505c6 0x4844a889a7000e 0x74359834d0016 0xc141548bea802f) (w 0x861a689d313f2 0x217c38383850141 0x15940e687271e1a 0x9600382e312ce))) (q (q (w 0x18a418288b917d5 0x229201bc9d313f2 0x964d18037004a 0x2c1a68121002e) (w 0x14e0068323125a 0x18a418285f117d5 0xf202ac9d313f2 0x7419080550f4a)) (q (w 0x12c4359834d0242 0xb1201ec00b0c4e 0xb4c132866f04b6 0xebc42f80a70956) (w 0xa7c5698b030382 0x2fac31f833b1886 0x189c2bf8581114a 0xdc4108c930ee2)))) (q (q (q (w 0x269c4a8803d1346 0xc8c4968121069a 0x34359805312ee 0x1400e80070016) (w 0xf0c753862a80d3 0xc145238d2f0442 0x20ec41a8703158a 0x1e5c212877d00d2)) (q (w 0xdc41087a51926 0x16042bf803d1346 0x14c4bb84b10c4e 0xd340908951134e) (w 0x24b4005801d0d66 0x2292029c00d0646 0x1c307896705c6 0x4840128069803a))) (q (q (w 0xc8c496800b069a 0x2c0a037c053001a 0x82a047c5e90bce 0x396c41d8e010e06) (w 0x1544108c93011e 0x74359834d0242 0xfd2047c00b0c4e 0x554753879d076e)) (q (w 0x1aa404fc62b1e1a 0x10943c18619070e 0x1e1c3d28c930f2e 0x268c01b88210e4e) (w 0x189c2c0857f011e 0x1acc029806f12ee 0xc8c4968121069a 0x2c00e80070b46)))))) (q (q (q (q (q (w 0x14e4a889a7001a 0xd340128069002d 0x5e005800d0242 0x14c00b85551259) (w 0x96047803c802f 0xf66218ad70531 0xd54661855f0e0d 0x217c16981cd094e)) (q (w 0xe1c779862a80d3 0x704034879d12ce 0x168c700803d15a6 0x15fc2c088a5000e) (w 0x1e943c387710c4e 0x268c01b88211926 0xd344d38951004a 0x1acc00b89770242))) (q (q (w 0x1a600e800b001a 0x18645698387013d 0x1e0c7008069007a 0x1e946498797084a) (w 0x1dc441087270f0e 0x15fc01289a3006e 0x4841a686270b02 0x269c00e80070b46)) (q (w 0x5c4bb86b312a2 0x3a92006c00d0016 0xcbc17a81570312 0x5c26c8568802f) (w 0x36029800d125a 0x83a00bc6911865 0x6741ae8165051a 0xde3488025800a)))) (q (q (q (w 0x14940e88565018a 0x220c00688a5000e 0x1acc6498baa807b 0x3c4274805480a7) (w 0x268c30880531042 0x15fc6ed813900e2 0x743648e5b0ae6 0x220c1a686b312a2)) (q (w 0x2294005800d125a 0x14e0038967094e 0x133c1c78df90c01 0x20cc3818a23099a) (w 0x25444d380531076 0x25dc258834d003a 0x2c006892d007a 0x9640398e3e80a7))) (q (q (w 0x1ebc3d286450042 0xcec15f82151632 0x1b2472d857f0f2e 0x110c3d88615069a) (w 0x24c00e84b10d66 0x24b401e897700a6 0x2544005800d134e 0x377410a8c888043)) (q (w 0x18ac47c8287148e 0x19145118ac5181e 0x20ec41988350e06 0x18543d884430042) (w 0x1acc4a889a700a6 0x25dc258834d003a 0x2c006892d007a 0x78a010c883072e))))) (q (q (q (q (w 0xb8c2b28005002e 0x1c1c6614017839a 0x175201ec139039a 0x18fc6e7803d00c2) (w 0xebc72d885f0ae6 0x129c05282a50c4e 0x5c4bb803106ea 0xd3413586b3114a)) (q (w 0x269c00684e7000e 0x844968121029e 0xdc61940178016 0x7342b280248063) (w 0x1c00682dd114a 0x395c71e4025802e 0x273c4fc8ce31382 0x47c3b887730dea))) (q (q (w 0xa941b5810f021a 0x1acc25882c30dce 0x31947658476806f 0x20d43988ac513ee) (w 0xf602589c11076 0x1c1c75282d11985 0x63c752404b96ae 0xcc2b4859918ee)) (q (w 0x15cc02581390192 0x269c01b885f007a 0x22940e680ef12a2 0x56a019c007094e) (w 0x2dac632404b901e 0x46c7cc86f1071e 0x3e62029c4b1023e 0x12e02589e500ca)))) (q (q (q (w 0x2de43948ecb1f31 0x14c0258e0119c6 0x1acc258834f159a 0x15c2025c01d0016) (w 0x185403d84430f3a 0xcc2c0857f12ce 0x1acc0258037007a 0x3bc01289770962)) (q (w 0x269c4a88021002e 0x7400385a3001a 0x1e00386df0016 0xa2005c63302e9) (w 0xd4c142400d86ee 0x14a40b88de10312 0x93200bca19013a 0xb1c192401d800e))) (q (q (w 0x13c441402181ee 0x69c2b74025930a 0x372418580090e36 0x11fc60f84628013) (w 0x2040ea85af02d6 0x217c1698097114a 0xe1c11f87cf11a2 0x259c307800912ee)) (q (w 0x6c2f285a3004a 0x261444189af001a 0x1c4d7807d000e 0x962b08c368013) (w 0x137c64e81df0bd5 0xfa40128315017e 0x5042878a7d0976 0x1c4d789850d3e))))))))) (q (q (q (q (q (q (q (w 0x6a41de801c8053 0x333c51187550e02 0x72019c5bb1446 0xcc38087cf1836) (w 0x760e285bb052e 0x14240c480b50071 0x230c1bf84130bb6 0x11fc24186cd0a82)) (q (w 0x316c51385ab0842 0x7143f687f31446 0x104a019c0070852 0x230c1bf8267177a) (w 0x108460d847f0d9a 0x100c513831d0b56 0x1dd43bc8a2318b6 0x7142dd801d0ee6))) (q (q (w 0x2bfa00ec00707c6 0x288c36688c30b8a 0xde0038c5b13ae 0xda01ec34b13c1) (w 0xde2d584210906 0x255c0e187310fb2 0x1d545118ccf0352 0x12e0e2803d13ee)) (q (w 0x1ac28b89570385 0x1d544fb804b0e52 0xda025c1c5007a 0x12c3b98779144e) (w 0x10a442f8033003a 0x269c00182090bfe 0xa44bb81c5130a 0x170400d8009125a)))) (q (q (q (w 0x330a00ec0050bca 0x7403e40218042 0x764528007135e 0x9c39889571945) (w 0x23445af891b0fb2 0x269c244803d13ee 0x62014c1c512ce 0xa400cc85f0396)) (q (w 0xc106859d067a 0x183c4c2892d135e 0x2400e801b12ce 0x167400c4029800e) (w 0xa43bc8a2711a2 0x744b38985135e 0x122404a4019800e 0x259c104833d1236))) (q (q (w 0x25dc29f8387034e 0x26bc0a785e50032 0x6c4b3860f130a 0x2400e81c50b46) (w 0x26bc03e88a5000e 0x45c4604009800e 0x21c58984f512ee 0x220a00cc883001a)) (q (w 0x62405d4017802e 0x3740b58de1025a 0x220c04e800d0392 0x20a00ec5e5114a) (w 0xc5a014c1c903ee 0x217c0e38a8f0ae6 0xd8413b82e507aa 0x1c4d7820d0026))))) (q (q (q (q (w 0xa408b8de1005e 0x14d4006888312ce 0x139c2d181c90016 0x744b383b5001a) (w 0x290a005c8830012 0x24404280bf0b66 0x25dc5ef81171b5e 0x2c4c880870032)) (q (w 0x220c00680090036 0x2e452801d12ce 0x662bc84831a31 0x395402d84450ba1) (w 0x1f3c77d87131392 0x18c441784870fb2 0x384523870f0e6e 0xd2c0e283651cea))) (q (q (w 0x16ec01f8019003b 0xc92017c1c50242 0x72c24980f7093e 0x834017885f189a) (w 0x1b744c881c51a52 0x26bc4d3801b0006 0x24496800b0242 0xfa017c8a5000e)) (q (w 0x48469485bb003a 0x12c422c8579038a 0x39c2498020803b 0x217c62681cb07e6) (w 0xc22c8573003a 0x229425889af134e 0x24b4004802f12ee 0x86003800b0036)))) (q (q (q (w 0x844c8800717a9 0x70403b85428043 0x168c1a3402f800e 0x259c5ef8977076a) (w 0x2c090801b0042 0x26bc03e8009125a 0x7f44414009800e 0x26bc191837a8017)) (q (w 0xc8c24b80070012 0x15841ff40098012 0x592010cdc71cbe 0x12fc010803384be) (w 0x96c62e403783be 0x3d141b18039075a 0x10a405f81890736 0xde00283d1006e))) (q (q (w 0x12fc22682610041 0x8600380350112 0x21422481610051 0x82014c0350122) (w 0xa22010c20d006e 0x11c22784c30302 0xbd42258463017e 0x26bc34e8051092e)) (q (w 0x1c441800d130a 0xd645280091346 0x3a012c3e90049 0xa4c34786391ed2) (w 0xeb40c480b302ca 0xb3453a80bf064a 0x167410682090b26 0x244d1864d0d3a)))))) (q (q (q (q (q (w 0x1c4c284bb135e 0xcc0f14037914a 0x193463a8da10d1e 0x27cc15b81b88067) (w 0xa4c0d286390a06 0xeb41be80b3191e 0xb3453a8189064a 0xcc29f859d06ce)) (q (w 0x1b7401b8035029e 0x244d1869d0c9a 0x229400389af130a 0x220c00680288067) (w 0x1400489a3002e 0x4c4524017914a 0x220c006809d04de 0x1c4d780091346))) (q (q (w 0x73c67387e28027 0x1f3c468885f012e 0x259c29a8b191446 0x139c441800d1336) (w 0x5c07184b10b46 0x4c00280330012 0x268c01088a4801b 0x4e00389af0012)) (q (w 0xd241878573191d 0x3714518885f0d0e 0x8341d7833d009a 0x71409088a5068e) (w 0x24b400489a30c9a 0x14f457e8967135e 0x53c2d1803309ce 0x1c0028013001a)))) (q (q (q (w 0x1f6478787cc8027 0x217c1a4803e802f 0xf2400783f30632 0x11fc33786391b72) (w 0x269c1f180170b5e 0x168c0a785390d3a 0x2de4086810f114a 0x714258812109ce)) (q (w 0x26bc4d1864d01c6 0x109200bc007000a 0x7140828b190b6a 0xc941d680168043) (w 0x1a7432682cd14ea 0x259c2b988a5135e 0x34a422c85790042 0x38c2588121038a))) (q (q (w 0x24b4019800d0026 0x268c00189a71336 0x98c00380050012 0x8cc4d1400d800e) (w 0x1c004800d135e 0x21451e88a68013 0x125c1938af9017e 0x2214003800906ee)) (q (w 0x3600486db000e 0x244bc804512d1 0xbc3454013800e 0x4c30783b5129a) (w 0xddc5c589870242 0x2400089a50006 0xa3c006892f133a 0x1b6c002800712f2))))) (q (q (q (q (w 0x26c02440138012 0x261c00e88a710c2 0x4c264800304f2 0x2694006899d1356) (w 0x1449780090002 0x99c00f4017800e 0x17e42f985f507d6 0x108414b880b0c96)) (q (w 0x1ca43e787ed0d52 0x183c097823f0ee6 0x16ec00b888912d2 0x24bc4d589a5133a) (w 0xc00483770002 0x1c009800d038a 0x3600486db000a 0x1b6c009c0071601))) (q (q (w 0x2406b8009001a 0x3600389ae8013 0x25e400bc02b135d 0x25da00ec007110a) (w 0x944b3401f8db6 0x18c3784021930a 0x95412c8d9503e2 0x4443fa87410e06)) (q (w 0x1c04401864b0c16 0x1844093834b1cea 0x2416189a7043a 0x7dc30d4025800e) (w 0x92014c1170392 0x1fc42f4025838e 0x3c22d8029004a 0x282c4b386491516)))) (q (q (q (w 0x7c00d802110de 0x8f437683828037 0xf243478edb03c6 0x30fc0078d490c76) (w 0x1924545869d0c9a 0x6c50589671346 0x220c0048005003e 0x862a48a468037)) (q (w 0x264400e801b1149 0x7f400e86db125a 0x15c05e401b803a 0x6c44140258952) (w 0x221200dc01d0db6 0x6a00bc007002e 0x220a00dc0170dba 0x7c4bc401d8db6))) (q (q (w 0x6e003801b003f 0x192407a83e700ad 0xa61b185d50952 0xa402f8f9710c1) (w 0x3c1d78491082e 0x184410e8f1d038a 0x149c4d286491516 0x25a44ce89af0002)) (q (w 0x6c2568121051e 0xa600280070012 0xae00482c31dc1 0xa60038029114d) (w 0x26bc283869b1045 0x1c4b48029125e 0xa400989ae8053 0x142564013800e))))))) (q (q (q (q (q (q (w 0x17c05e40298012 0x484782815b10be 0xf4010402f8012 0x4840e28d29105e) (w 0x1cc43ec872f0ef2 0xbcc1938cc28043 0x30fc017802110be 0x1b6c0e289a7041a)) (q (w 0xc0a7826b114a 0x6c00980290db6 0x4c36d892d0012 0x2da014c013086a) (w 0xc942b08393093a 0xb745e984470d2a 0x18445a3402f86be 0x84c4d182530b76))) (q (q (w 0x36d401781f1004e 0x2cb46ec81171902 0x25444cd82dd1d96 0x2594012885f00ea) (w 0x9e00280090db6 0x9d40f7829d04a5 0x1d1c3bc8d6f02ca 0xb0c013872d0e5e)) (q (w 0x2594012885f00ea 0x12b40e282dd05ee 0x4c36d89a70036 0x229400280070012) (w 0x10d401480130db6 0x35b423d401b8026 0x9e0e582f3017a 0x4c00d86db12cd)))) (q (q (q (w 0x6c36e80128037 0x22009c007003e 0x44d7401b9e52 0xf8c00b84ad06e6) (w 0x24003892f1326 0x6bc4d74017800a 0x4c1478017000e 0x58c0c34017800e)) (q (w 0x2400280308053 0x4d2017c3e30ac2 0x3543dc818d0426 0x71c161848900f2) (w 0xbc2cf80090d3a 0x185407689a30c9a 0x26444cd892d0cbe 0x72436d8d5110be))) (q (q (w 0x74002800900fe 0xbe36d88a4803b 0xba011c59d0045 0xf1400b8013003a) (w 0xec0f1401d802e 0x167c079402f800a 0x192401782170206 0xbe004853d04d6)) (q (w 0x1f644c1801b148d 0xe8439787310ef2 0x3c7c4ef8ef51a52 0x714256807b0242) (w 0x2e9a018c0050012 0x32b459087ed1392 0x84408d811f0f2e 0xed42a182910146))))) (q (q (q (q (w 0x249449386150b76 0xbc00080311252 0xf8c25681c509ce 0x24001807b029e) (w 0x7421a8005000e 0x223a017c013002e 0x25ea001c0030062 0x4011898b1e3e)) (q (w 0xbc00189231322 0x7400b801307c6 0x84c00a40038012 0x1e5c6da8a711642) (w 0x45c08d811f195a 0xed42a180a30422 0x269c16e89a30b76 0x266c30a829112a2))) (q (q (w 0x14003800900f6 0xdf465f8456802b 0x85c2cf8b7301fe 0xbec326820d0892) (w 0x2294002835f05ba 0x53c1f1853d002a 0x2425684e701de 0xc21a86db000a)) (q (w 0xe00b8013003a 0xe0018007003d 0x1c00186df135d 0x3c12001c0030dba) (w 0x1400484ad0042 0x1425689908027 0x132400140158012 0x259c06688a4802f)))) (q (q (q (w 0x7600a89851106 0x291c3058c5b0fd9 0xc69480190c96 0x30a200cc0070012) (w 0x202c00c8e3f071e 0x71c00d875713ee 0x2f200cc0030012 0x377200fc0990952)) (q (w 0x27246ca89f112ea 0x1dc43b989d31446 0x16ec10e81250032 0x6600180090962) (w 0x866f0815f14fd 0x8e4fe84550e0d 0x724046802102d9 0x3fc06986048043))) (q (q (w 0x37e2017c69d0376 0x3b7c50987d91d9e 0xc00484b10b56 0x111c2d3800e8063) (w 0x1a741a48e7516fa 0x27c47338e3e8067 0x274c5118ae3040a 0x1dcc3ba87531c4e)) (q (w 0x6341b584870ee2 0xc42ba85790066 0x71c00c89a30c9a 0x269c00f885f0586) (w 0x2444189511336 0x259c45280050006 0x344968991003a 0xbc01486d88033)))))) (q (q (q (q (q (w 0x1b412940298d3a 0x38fc17e864503e2 0x15cc2d58a130fb2 0x8c74e80210052) (w 0x2df42238c3f001e 0x35bc00d834913ee 0x193434e8951134e 0x217c0e382c30392)) (q (w 0x244cd84b1003e 0xc0200dc0050006 0x389c7378e3f0066 0x17141c785750af2) (w 0x316c51382d50b56 0x1de44e98a2313ae 0x71c00d87710ee6 0x25444d3801f10be))) (q (q (w 0x266c30889a30c9a 0x229400280090006 0x744b388830032 0x66006892d1322) (w 0xb5469780570299 0x11fc3d787bb02f6 0x217c2d789e3005a 0x4c02185390ae6)) (q (w 0x53c0e288a508b2 0x7427384b10032 0x26444a889a712ce 0x24001800d125a) (w 0x1e46a94013802e 0x22c01340178012 0x71c00b401987e6 0xe1c104801910be)))) (q (q (q (w 0x34441899b0c2a 0x229400480050006 0x4c4c88015130a 0x39c0118422802f) (w 0x220a00cc1cf0032 0x217c45280190b9e 0x1ebc3d5878d1796 0xe1c30a801705aa)) (q (w 0x25444d3892d0026 0x2400689911336 0x2a009c0050006 0x2e0068013002a) (w 0x9d414e87eb052d 0x2403a82c31ade 0x4fc0f34015800e 0x72c008804102f6))) (q (q (w 0x241af86a1004a 0x333c0ee82588023 0x1dd45118ae313e2 0x1d416180150ee6) (w 0x269c4d1801110be 0x7f444182f712a2 0xc004899b01de 0x289c3164011800a)) (q (w 0x47c08787491642 0xac08082590236 0xb0c6b78275053a 0x1c004800300ea) (w 0x940e58022802b 0x16ac0868b40802f 0x289c4f88ccf1d96 0x1dd43bc8a230806))))) (q (q (q (q (w 0x217c00a80198ee6 0x111c007843b002e 0x269c008864d16fa 0x220c35082f712a2) (w 0xd7c4cd80ef03fa 0x4600280090006 0xa541928e0902c9 0xb7417b8d6f04ea)) (q (w 0x111c007801710be 0x18444d1864d16fa 0x164350835f0022 0x264400988a5134e) (w 0x344b3800b1336 0x6400280070012 0x111c5be800f0876 0x4430889a30c9a))) (q (q (w 0x7f444188a506be 0x3bc4a8899b134e 0x2c4b380130d42 0x24001800d1322) (w 0x424441400f800a 0x16ac2ba81fd084a 0x1e343e78e171ce2 0x1ebc3d58a230e62)) (q (w 0x269c00582d5020a 0xf8c00980ef12a2 0x3c4cd8615070e 0x24001800d1322) (w 0x2e00686dd000a 0x2f2c4308133114d 0x222407e823f0f12 0x102428f8bf512d2)))) (q (q (w 0x184427384ad110a 0x1c4ce8001134a 0x2c0400280030012 0x2a006c00b000e) (w 0x19a006c00d0db6 0x255402e88850812 0x267412589690c22 0x261c0058001134a)) (q (w 0xc0048007001a 0x2c4c98b77000a 0x600586db000e 0x86df0015) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h30 h32 h44 h46 h58 h59 h62 h64 h74 h79 h116 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,Z1848,Z2639⟩,⟨⟨Z173,Z3935,Z173,Z173⟩,(R u85 Z1066 85),Z2016,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z443 65),(R Z4036 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u28 28) u59 59),Z2217,Z3338⟩,⟨⟨Z650,Z4127,Z650,Z650⟩,Z1723,Z2399,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,Z953,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z190,(R Z3955 u14 14),Z190,Z190⟩,(R u21 Z1143 21),(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨⟨Z522,Z4055,Z522,Z522⟩,Z1393,Z2260,Z3427⟩,⟨⟨(R u79 Z754 79),Z4149,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1756,Z2429,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3898,(R u1 Z92 1),(R u1 Z92 1)⟩,Z985,(R u37 Z1909 37),Z2823⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3995,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1190 32),(R u121 Z2102 121),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4087,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1488 85),Z2276,Z3508⟩,⟨(R u32 Z794 32),Z1787,Z2537,Z3737⟩⟩,⟨⟨⟨Z146,Z3917,Z146,Z146⟩,Z1018,(R u37 Z1961 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,(R u121 Z1271 121),(R (R Z2167 u74 74) u122 122),(R u128 (R (R Z3313 u96 96) u126 126) 128)⟩,⟨⟨Z600,Z4107,Z600,Z600⟩,(R u79 Z1599 79),Z2362,Z3572⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R Z2592 u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1857,(R Z2644 u116 116)⟩,⟨⟨Z177,(R Z3942 u14 14),Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),Z2029,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z450 65),(R Z4040 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1369,Z2221,Z3359⟩,⟨⟨(R u79 Z657 79),Z4133,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1727,Z2409,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),Z3981,(R (R (R Z271 u5 5) u14 14) u22 22),(R (R (R Z271 u5 5) u14 14) u22 22)⟩,(R u85 Z1157 85),(R u120 Z2056 120),(R u128 Z3084 128)⟩,⟨⟨(R Z534 u15 15),Z4059,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1428,Z2264,Z3433⟩,⟨⟨(R u79 Z762 79),(R Z4157 u60 60),(R u79 Z762 79),(R u79 Z762 79)⟩,Z1761,(R (R Z2457 u44 44) u46 46),Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R u101 Z1933 101),(R Z2829 u56 56)⟩,⟨⟨(R u79 Z335 79),Z3999,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1215 120),Z2117,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4091,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1553,(R u101 Z2304 101),Z3514⟩,⟨(R u79 Z804 79),Z1797,Z2560,Z3756⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,(R Z1037 u116 116),(R u101 Z1985 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z395,Z4021,Z395,Z395⟩,Z1282,Z2188,Z3320⟩,⟨⟨Z611,Z4113,Z611,Z611⟩,(R u32 (R u30 Z1620 30) 32),Z2373,Z3578⟩,⟨(R u85 (R u65 Z868 65) 85),Z1824,Z2601,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z933,Z1866,Z2651⟩,⟨⟨Z181,(R Z3947 u14 14),Z181,Z181⟩,(R u85 Z1112 85),(R u120 Z2043 120),(R u121 Z2944 121)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4044 u26 26),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1377,Z2252,Z3395⟩,⟨⟨Z706,(R Z4138 u60 60),Z706,Z706⟩,Z1735,(R u79 Z2417 79),Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1895 101),(R u62 Z2770 62)⟩,⟨⟨Z288,Z3985,Z288,Z288⟩,(R u85 Z1167 85),(R u57 Z2067 57),Z3105⟩,⟨⟨Z542,Z4079,Z542,Z542⟩,Z1435,Z2268,Z3439⟩,⟨(R u79 Z769 79),Z1770,(R u128 Z2464 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1008,(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨(R u79 Z346 79),Z4003,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1224 120),(R (R Z2141 u44 44) u58 58),(R u128 Z3245 128)⟩,⟨⟨Z566,(R Z4097 u60 60),Z566,Z566⟩,Z1571,(R u101 Z2313 101),Z3521⟩,⟨(R u79 Z810 79),Z1801,(R Z2566 u58 58),Z3760⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,(R Z1041 u116 116),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4025,Z402,Z402⟩,(R (R Z1338 u74 74) u122 122),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨⟨(R Z615 u74 74),Z4117,(R Z615 u74 74),(R Z615 u74 74)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2381 u126 126),Z3614⟩,⟨Z899,Z1834,Z2613,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,(R Z1870 u116 116),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z185,(R Z3951 u14 14),Z185,Z185⟩,(R u21 Z1131 21),(R u120 Z2047 120),(R u121 Z3028 121)⟩,⟨⟨Z515,Z4051,Z515,Z515⟩,Z1389,Z2256,Z3417⟩,⟨⟨(R Z721 u94 94),Z4143,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1752,Z2425,Z3668⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3885,(R Z87 u74 74),(R Z87 u74 74)⟩,Z980,(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨⟨(R Z296 u69 69),Z3991,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨⟨Z546,Z4083,Z546,Z546⟩,(R Z1445 u96 96),Z2272,Z3491⟩,⟨(R u79 Z774 79),Z1775,Z2488,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1014 u28 28),Z1957,Z2850⟩,⟨⟨Z374,Z4008,Z374,Z374⟩,(R u57 Z1251 57),Z2148,Z3263⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4103,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u79 Z1595 79),(R u101 Z2322 101),Z3536⟩,⟨Z818,Z1811,Z2586,Z3764⟩⟩,⟨⟨⟨Z160,Z3931,Z160,Z160⟩,(R u85 Z1061 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1353,Z2204,Z3331⟩,⟨⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),Z4123,(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29)⟩,(R u101 (R u65 Z1698 65) 101),Z2387,Z3618⟩,⟨Z921,(R Z1843 u44 44),(R Z2619 u59 59),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,Z926,Z1849,(R Z2641 u116 116)⟩,⟨⟨Z174,(R Z3937 u60 60),Z174,Z174⟩,(R u85 Z1068 85),Z2020,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z446 65),(R Z4037 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1365 u28 28) u59 59),Z2218,Z3339⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,Z1724,(R Z2404 u15 15),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1880 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z191,(R Z3956 u14 14),Z191,Z191⟩,(R u21 Z1144 21),Z2052,(R u121 Z3039 121)⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,Z1422,Z2261,Z3428⟩,⟨⟨(R u79 Z755 79),(R Z4151 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1757,Z2435,Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3899,(R u1 Z99 1),(R u1 Z99 1)⟩,Z986,(R u37 Z1911 37),Z2824⟩,⟨⟨(R u79 Z331 79),Z3996,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1199 32),(R u121 Z2106 121),Z3211⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,(R u85 Z1490 85),(R u37 Z2287 37),Z3509⟩,⟨Z795,Z1788,Z2541,Z3739⟩⟩,⟨⟨⟨Z147,(R Z3918 u14 14),Z147,Z147⟩,Z1020,(R u37 Z1969 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z388,(R Z4017 u26 26),Z388,Z388⟩,(R u121 Z1274 121),(R (R Z2168 u74 74) u122 122),Z3317⟩,⟨⟨Z601,Z4108,Z601,Z601⟩,(R Z1601 u96 96),Z2366,Z3574⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,(R (R Z2593 u116 116) u122 122),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,Z1859,(R Z2645 u116 116)⟩,⟨⟨Z178,(R Z3943 u14 14),Z178,Z178⟩,(R u85 Z1103 85),(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨(R Z455 u74 74),(R Z4041 u26 26),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1372,Z2222,Z3378⟩,⟨⟨(R Z669 u69 69),Z4134,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1728,(R u79 Z2412 79),Z3654⟩⟩,⟨⟨⟨Z61,Z3878,Z61,Z61⟩,Z967,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z3982,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R u85 Z1158 85),(R u120 Z2057 120),(R u128 Z3085 128)⟩,⟨⟨(R Z538 u15 15),Z4060,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1429,Z2265,Z3434⟩,⟨⟨(R u79 Z764 79),Z4160,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1762,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3712⟩⟩,⟨⟨⟨Z113,Z3904,Z113,Z113⟩,Z992,(R u101 Z1934 101),(R Z2830 u56 56)⟩,⟨⟨Z336,Z4000,Z336,Z336⟩,(R u120 Z1218 120),Z2126,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,(R u32 Z1558 32),(R u101 Z2307 101),Z3515⟩,⟨(R u79 Z805 79),Z1798,(R Z2562 u58 58),Z3757⟩⟩,⟨⟨⟨Z152,(R Z3923 u26 26),Z152,Z152⟩,(R Z1038 u116 116),(R u101 Z1986 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z396,Z4022,Z396,Z396⟩,Z1316,(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨⟨(R Z612 u74 74),Z4114,(R Z612 u74 74),(R Z612 u74 74)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2376 u126 126),Z3579⟩,⟨(R u85 (R u65 Z873 65) 85),Z1825,Z2604,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R Z1867 u116 116),Z2657⟩,⟨⟨Z182,(R Z3948 u14 14),Z182,Z182⟩,(R Z1128 u94 94),Z2044,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4045 u26 26),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,Z1378,Z2253,Z3399⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4140,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z1749,Z2420,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u101 Z1896 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z290,Z3986,Z290,Z290⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u79 Z543 79),Z4080,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1436,Z2269,Z3441⟩,⟨(R u79 Z771 79),Z1771,(R u128 Z2473 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1010 u28 28),(R u101 Z1939 101),(R u120 Z2840 120)⟩,⟨⟨(R Z349 u69 69),Z4004,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨Z567,(R Z4098 u60 60),Z567,Z567⟩,(R (R Z1579 u15 15) u29 29),(R u101 Z2316 101),Z3522⟩,⟨(R u79 Z812 79),Z1808,(R Z2567 u58 58),Z3761⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,(R u21 Z1052 21),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨Z403,Z4026,Z403,Z403⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2196 u59 59),Z3326⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,(R u37 (R u1 Z1677 1) 37),Z2382,Z3615⟩,⟨(R (R Z904 u22 22) u26 26),(R Z1839 u44 44),(R Z2615 u59 59),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,(R u37 Z1873 37),(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z186,(R Z3952 u14 14),Z186,Z186⟩,(R u21 Z1133 21),Z2048,(R u121 Z3029 121)⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,Z1390,Z2257,Z3418⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4145 u60 60),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,Z1753,(R u79 Z2426 79),Z3670⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z982,Z1905,Z2798⟩,⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,(R Z1446 u96 96),Z2273,Z3495⟩,⟨(R u79 Z775 79),Z1782,(R u57 Z2490 57),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3912,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1015 u28 28),Z1958,Z2851⟩,⟨⟨Z377,(R Z4011 u60 60),Z377,Z377⟩,(R (R Z1256 u26 26) u29 29),Z2154,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4104,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u79 Z1596 79),Z2325,Z3545⟩,⟨(R Z829 u96 96),Z1812,(R (R Z2588 u116 116) u122 122),Z3769⟩⟩,⟨⟨⟨Z161,Z3932,Z161,Z161⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z411 1),(R Z4031 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1355,Z2205,Z3333⟩,⟨⟨(R u79 Z645 79),Z4124,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2388,Z3619⟩,⟨Z922,(R Z1844 u44 44),(R Z2620 u59 59),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,Z927,Z1853,(R Z2642 u116 116)⟩,⟨⟨Z175,Z3939,Z175,Z175⟩,(R u85 Z1069 85),Z2022,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z447 65),(R Z4038 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u28 28) u59 59),Z2219,Z3340⟩,⟨⟨Z654,(R Z4130 u60 60),Z654,Z654⟩,Z1725,(R Z2406 u15 15),Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z192,(R (R Z3958 u14 14) u60 60),Z192,Z192⟩,Z1154,(R u120 Z2053 120),(R u121 Z3040 121)⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1423,Z2262,Z3430⟩,⟨⟨(R u79 Z756 79),Z4153,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1758,Z2444,Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,(R u37 Z1912 37),Z2826⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,(R (R Z1205 u22 22) u56 56),(R u121 Z2109 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4089,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1493 85),(R u37 Z2290 37),Z3510⟩,⟨(R u32 Z796 32),Z1791,Z2553,Z3752⟩⟩,⟨⟨⟨Z149,Z3920,Z149,Z149⟩,Z1023,(R u37 Z1970 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z391,Z4018,Z391,Z391⟩,(R u121 Z1277 121),(R (R Z2169 u74 74) u122 122),Z3318⟩,⟨⟨Z608,Z4109,Z608,Z608⟩,(R u32 (R u30 Z1608 30) 32),Z2368,Z3575⟩,⟨(R u21 (R u1 Z849 1) 21),Z1819,Z2594,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,Z1862,Z2646⟩,⟨⟨Z179,(R (R Z3944 u14 14) u26 26),Z179,Z179⟩,(R u85 Z1108 85),(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z463,(R Z4042 u26 26),Z463,Z463⟩,Z1374,Z2250,Z3380⟩,⟨⟨Z699,Z4135,Z699,Z699⟩,Z1729,Z2413,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,(R Z3983 u26 26),Z284,Z284⟩,(R u85 Z1159 85),Z2059,(R u128 Z3097 128)⟩,⟨⟨(R u79 Z539 79),(R Z4062 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1430,Z2266,Z3436⟩,⟨⟨(R u79 Z765 79),Z4161,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1763,(R (R Z2460 u44 44) u64 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3905,(R u65 Z116 65),(R u65 Z116 65)⟩,Z996,(R u101 Z1936 101),(R u120 Z2837 120)⟩,⟨⟨(R u79 Z343 79),Z4001,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1220,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3240 128)⟩,⟨⟨Z562,Z4093,Z562,Z562⟩,(R u32 Z1560 32),(R u101 Z2310 101),Z3517⟩,⟨(R u79 Z807 79),Z1799,(R Z2563 u58 58),Z3758⟩⟩,⟨⟨⟨Z153,Z3924,Z153,Z153⟩,(R Z1039 u116 116),(R u101 Z1987 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z400,Z4023,Z400,Z400⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨⟨(R Z613 u74 74),Z4115,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1659,(R Z2378 u126 126),Z3610⟩,⟨(R u85 (R u65 Z875 65) 85),Z1830,Z2606,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R Z1868 u116 116),Z2663⟩,⟨⟨Z183,(R Z3949 u14 14),Z183,Z183⟩,Z1129,(R u120 Z2045 120),(R u121 Z3026 121)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4047 u26 26) u60 60),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1384,Z2254,Z3412⟩,⟨⟨(R Z719 u74 74),Z4141,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1750,(R u79 Z2421 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u101 Z1898 101),(R u120 Z2791 120)⟩,⟨⟨Z291,Z3989,Z291,Z291⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u79 Z544 79),Z4081,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1440,Z2270,Z3447⟩,⟨(R u79 Z772 79),Z1773,(R u128 Z2475 128),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1011 u28 28),(R u101 Z1940 101),(R u120 Z2841 120)⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,(R Z1229 u96 96),Z2144,Z3251⟩,⟨⟨Z576,Z4101,Z576,Z576⟩,(R u79 Z1591 79),(R u101 Z2317 101),Z3524⟩,⟨Z814,Z1809,Z2574,Z3762⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4027,Z404,Z404⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2198,Z3327⟩,⟨⟨(R Z617 u74 74),Z4119,(R Z617 u74 74),(R Z617 u74 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2383,Z3616⟩,⟨(R (R Z908 u22 22) u26 26),(R Z1840 u44 44),(R Z2616 u59 59),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,Z945,(R u37 Z1875 37),Z2700⟩,⟨⟨Z187,(R Z3953 u14 14),Z187,Z187⟩,(R u21 Z1140 21),(R u120 Z2049 120),(R u121 Z3036 121)⟩,⟨⟨Z520,Z4053,Z520,Z520⟩,Z1391,Z2258,Z3424⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4147,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,Z1754,(R u79 Z2427 79),Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z983,(R u37 Z1906 37),(R Z2804 u126 126)⟩,⟨⟨Z300,Z3993,Z300,Z300⟩,Z1182,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z548,Z4085,Z548,Z548⟩,(R u85 Z1484 85),Z2274,Z3496⟩,⟨(R u79 Z776 79),Z1784,Z2511,Z3733⟩⟩,⟨⟨⟨Z139,Z3913,Z139,Z139⟩,Z1016,(R u37 Z1959 37),Z2852⟩,⟨⟨Z378,(R Z4012 u60 60),Z378,Z378⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4105,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1597,Z2356,Z3557⟩,⟨Z830,Z1813,(R (R Z2589 u116 116) u122 122),Z3774⟩⟩,⟨⟨⟨Z164,Z3933,Z164,Z164⟩,(R u85 Z1064 85),Z2009,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z415 1),Z4033,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1358,Z2207,Z3334⟩,⟨⟨(R u79 Z647 79),Z4125,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2390,Z3620⟩,⟨Z923,Z1845,Z2632,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,Z1855,(R Z2643 u116 116)⟩,⟨⟨Z176,(R Z3941 u14 14),Z176,Z176⟩,(R u85 Z1073 85),Z2026,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z449 65),(R Z4039 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1367 u59 59),Z2220,Z3341⟩,⟨⟨(R u79 Z656 79),Z4132,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1726,(R Z2408 u15 15),Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z193,(R Z3960 u14 14),Z193,Z193⟩,(R u85 Z1156 85),(R u120 Z2054 120),(R u121 Z3041 121)⟩,⟨⟨(R Z533 u15 15),Z4058,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1424,Z2263,Z3432⟩,⟨⟨(R u79 Z761 79),(R Z4156 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1760,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3901 u26 26),(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u101 Z1932 101),(R Z2827 u56 56)⟩,⟨⟨(R u79 Z334 79),Z3998,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,Z2112,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4090,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1496 u94 94),(R Z2299 u46 46),Z3512⟩,⟨(R u32 Z797 32),Z1796,Z2554,Z3755⟩⟩,⟨⟨⟨Z150,Z3921,Z150,Z150⟩,Z1029,(R u37 Z1972 37),(R u120 Z2895 120)⟩,⟨⟨Z392,Z4020,Z392,Z392⟩,(R u121 Z1280 121),Z2170,Z3319⟩,⟨⟨Z610,(R Z4111 u60 60),Z610,Z610⟩,(R u32 (R u30 Z1609 30) 32),Z2370,Z3577⟩,⟨(R u85 (R u65 Z862 65) 85),Z1821,Z2600,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R Z1865 u116 116),Z2650⟩,⟨⟨Z180,(R Z3945 u14 14),Z180,Z180⟩,(R u85 Z1109 85),Z2042,(R u121 Z2943 121)⟩,⟨⟨Z474,(R Z4043 u26 26),Z474,Z474⟩,Z1375,Z2251,Z3388⟩,⟨⟨Z701,Z4136,Z701,Z701⟩,Z1732,(R u79 Z2415 79),Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1894 101),Z2753⟩,⟨⟨Z287,(R Z3984 u26 26),Z287,Z287⟩,(R u85 Z1166 85),Z2064,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,Z1434,Z2267,Z3437⟩,⟨⟨(R u79 Z767 79),(R Z4166 u60 60),(R u79 Z767 79),(R u79 Z767 79)⟩,Z1765,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,Z999,(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z344 79),Z4002,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3241 128)⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,(R u32 Z1562 32),(R u101 Z2311 101),Z3519⟩,⟨(R u79 Z808 79),Z1800,(R Z2565 u58 58),Z3759⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R Z1040 u116 116),(R u101 Z1988 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨⟨(R Z614 u74 74),Z4116,(R Z614 u74 74),(R Z614 u74 74)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2379 u126 126),Z3613⟩,⟨Z883,Z1831,Z2607,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,(R Z1869 u116 116),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z184,(R Z3950 u14 14),Z184,Z184⟩,(R u21 Z1130 21),Z2046,(R u121 Z3027 121)⟩,⟨⟨Z512,(R Z4049 u26 26),Z512,Z512⟩,Z1388,Z2255,Z3415⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4142,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,Z1751,(R u79 Z2424 79),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,(R u101 Z1901 101),(R u120 Z2792 120)⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z545 79),Z4082,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1441 u96 96),Z2271,Z3488⟩,⟨(R u79 Z773 79),Z1774,Z2483,Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1013 u28 28),(R u101 Z1941 101),Z2849⟩,⟨⟨Z372,Z4007,Z372,Z372⟩,Z1235,Z2145,Z3252⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4102,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1592,(R u101 Z2320 101),Z3525⟩,⟨Z816,Z1810,Z2577,Z3763⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,Z1341,Z2201,Z3328⟩,⟨⟨Z618,(R Z4121 u60 60),Z618,Z618⟩,(R u101 (R u65 Z1692 65) 101),Z2385,Z3617⟩,⟨Z920,(R Z1842 u44 44),(R Z2618 u59 59),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z188,(R Z3954 u14 14),Z188,Z188⟩,(R u21 Z1142 21),Z2050,(R u121 Z3037 121)⟩,⟨⟨Z521,Z4054,Z521,Z521⟩,Z1392,Z2259,Z3425⟩,⟨⟨(R u79 Z751 79),Z4148,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1755,(R u79 Z2428 79),Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3896 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,Z984,(R u37 Z1908 37),Z2806⟩,⟨⟨Z306,Z3994,Z306,Z306⟩,(R u32 Z1187 32),(R u121 Z2100 121),(R Z3155 u126 126)⟩,⟨⟨(R u79 Z550 79),Z4086,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u85 Z1487 85),Z2275,Z3505⟩,⟨Z777,Z1785,(R u121 Z2516 121),Z3735⟩⟩,⟨⟨⟨Z141,(R Z3915 u60 60),Z141,Z141⟩,Z1017,(R u37 Z1960 37),Z2858⟩,⟨⟨Z379,Z4015,Z379,Z379⟩,(R u121 Z1268 121),(R (R Z2166 u74 74) u122 122),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z599,Z4106,Z599,Z599⟩,(R u79 Z1598 79),Z2359,Z3560⟩,⟨(R u21 (R u1 Z836 1) 21),Z1814,(R (R Z2591 u116 116) u122 122),Z3775⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,(R u85 Z1065 85),Z2011,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z421 1),(R Z4034 u26 26),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1363 u28 28) u59 59),Z2214,Z3337⟩,⟨⟨(R u79 Z648 79),Z4126,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1712,Z2394,Z3632⟩,⟨Z924,Z1846,Z2636,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
