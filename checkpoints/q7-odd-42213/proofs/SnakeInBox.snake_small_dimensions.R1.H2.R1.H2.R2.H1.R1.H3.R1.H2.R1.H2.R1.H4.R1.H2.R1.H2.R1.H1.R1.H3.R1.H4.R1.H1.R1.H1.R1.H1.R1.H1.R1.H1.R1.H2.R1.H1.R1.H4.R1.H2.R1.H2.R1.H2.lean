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
private def s2752651 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772319828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 121510599237829) (lf 3309867)) (node (lf 110512261177481) (lf 9076653868811560468630) (lf 69825498701911) (lf 3424613)) (node (lf 14429659287) (lf 47834058006599) (lf 1621353597059530792) (lf 13087473688)) (node (lf 99517145063557) (lf 7315497029) (lf 16712130777) (lf 125355600674856))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 9076770979996205891734) (lf 3506497)) (node (lf 44533509398537) (lf 1126004372998078618) (lf 14967038159) (lf 3342703)) (node (lf 153933775577096) (lf 127007083520135) (lf 1067481769849749676) (lf 1278019)) (node (lf 56628540137479) (lf 14966989007) (lf 1720444884831944766) (lf 1925300))) (node (node (lf 11208351879) (lf 11879653521) (lf 136904298930377) (lf 3342667)) (node (lf 14161240211) (lf 401441) (lf 15504023779) (lf 3359103)) (node (lf 999903581619568790) (lf 12101424440460528091144) (lf 1958065) (lf 12214255651)) (node (lf 26940786663461) (lf 123709085573321) (lf 3350935) (lf 13423370312))) (node (node (lf 22541666230281) (lf 30239992635415) (lf 16846151899) (lf 3359067)) (node (lf 14295670917) (lf 55530236715013) (lf 61029808136231) (lf 116557896908816)) (node (lf 1008894837687255184) (lf 745549) (lf 2056419) (lf 15436374118)) (node (lf 101716168319113) (lf 5704933395) (lf 3490073) (lf 17046683715)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 52232641372183) (lf 3359031)) (node (lf 86321394720901) (lf 136901614297257) (lf 12913153249393756520526) (lf 3408231)) (node (lf 14429642899) (lf 56629748359175) (lf 876643) (lf 123155503644696)) (node (lf 125906229502117) (lf 15906480325) (lf 2056315) (lf 16644374568))) (node (node (node (lf 1351813) (lf 139653278580836) (lf 1351813) (lf 1351813)) (lf 16040452239) (lf 119311441764553) (lf 3227975)) (node (lf 6493974569610265067656) (lf 8523341871) (lf 1843297) (lf 3506547)) (node (lf 12550643867) (lf 127008023044231) (lf 13503516619794991923246) (lf 14362574934)) (node (lf 127005338443943) (lf 16040714439) (lf 9408965512754617893054) (lf 13087719478))) (node (node (lf 13356032135) (lf 1378131176212152338) (lf 9150593986187843240136) (lf 3375445)) (node (lf 12147990675) (lf 581699) (lf 59930162274341) (lf 3506559)) (node (lf 2214797329) (lf 114912455614661) (lf 130857723101360) (lf 1597603)) (node (lf 57727649128457) (lf 123709085556937) (lf 3482023) (lf 14362894422))) (node (node (lf 84122371432583) (lf 1396149973036613654) (lf 123709890977949) (lf 3318163)) (node (lf 30238247673875) (lf 125907840344261) (lf 13208364209916567142438) (lf 126453501706256)) (node (lf 417827) (lf 1679555) (lf 1728691) (lf 2031651)) (node (lf 828755251310133384) (lf 14698586323) (lf 3326245) (lf 123158724870216)))) (node (node (node (node (lf 1335443) (lf 16644751446) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 1540282755446259734) (lf 3506487)) (node (lf 1171471) (lf 136901614280857) (lf 123710025162959) (lf 3539303)) (node (lf 14429905047) (lf 98530627489893313900199942) (lf 1925347) (lf 15771828248)) (node (lf 8412490009117514285188) (lf 1695823) (lf 17114816731) (lf 1597620))) (node (node (node (lf 1543577607) (lf 139653412798566) (lf 1543577607) (lf 1543577607)) (lf 3288670225) (lf 136904298930391) (lf 3424585)) (node (lf 7674638256168252850312) (lf 140200551866551) (lf 193520556818464) (lf 3219847)) (node (lf 121506840682651) (lf 1646665) (lf 16040911023) (lf 1278059)) (node (lf 100617059360903) (lf 1712209) (lf 17047683296) (lf 123157516910646))) (node (node (lf 22541666164743) (lf 12550856883) (lf 9150593986187708924056) (lf 3490133)) (node (lf 12147990681) (lf 1630403) (lf 129757741859012) (lf 9663963152)) (node (lf 10805813401) (lf 119311039013061) (lf 811091) (lf 14228414548)) (node (lf 10920940892388331929608) (lf 14027432081) (lf 3522833) (lf 15302418532))) (node (node (lf 110511187370119) (lf 135802102669463) (lf 1008927827197329612) (lf 3440993)) (node (lf 47832447000599) (lf 125908377247941) (lf 1108016365720846502) (lf 139647641436176)) (node (lf 1466531) (lf 1794255) (lf 16712130775) (lf 12080971816)) (node (lf 163834346455074) (lf 14698569875) (lf 3424553) (lf 15772221512)))) (node (node (node (node (lf 2483101701) (lf 15033262176) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 122609976631495) (lf 3375425)) (node (lf 11745222791) (lf 12819325083) (lf 140202699612375) (lf 3309933)) (node (lf 1261025489527685128) (lf 127007486189767) (lf 1639370194860933196) (lf 1335452)) (node (lf 56628540153895) (lf 6375989319) (lf 25502367852) (lf 15033860192))) (node (node (node (lf 4765048839) (lf 17047576702) (lf 4765048839) (lf 4765048839)) (lf 11879702673) (lf 136904298930389) (lf 3162443)) (node (lf 1728659) (lf 17114325175) (lf 8302034753247350751392) (lf 3441021)) (node (lf 990879889489084556) (lf 57729796874309) (lf 131407143362735) (lf 11274616867)) (node (lf 8486322024707362447522) (lf 53331750395921) (lf 3252619) (lf 15772074038))) (node (node (lf 22541129293829) (lf 12416622757) (lf 12765696389844703002650) (lf 3424599)) (node (lf 14295670937) (lf 46734412161093) (lf 1892455) (lf 100065222246416)) (node (lf 15100813465) (lf 936859236700815496) (lf 2056439) (lf 15033720928)) (node (lf 92919941079177) (lf 8265082710607389065360) (lf 3375385) (lf 1597547))) (node (node (lf 110511187370117) (lf 9076653869361651925158) (lf 1826911) (lf 3539297)) (node (lf 10256777044238822162438) (lf 8412634141899923931268) (lf 57731273498697) (lf 92369177608216)) (node (lf 1315073083908046852) (lf 1679437) (lf 17114783927) (lf 109962437656616)) (node (lf 1532079) (lf 22817710162) (lf 3162411) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 16644735060) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 14564368581) (lf 3326251)) (node (lf 110512261243017) (lf 101717107974313) (lf 69825498701903) (lf 3457381)) (node (lf 100615582834823) (lf 56630151028807) (lf 1925227) (lf 109961363914776)) (node (lf 125906229469349) (lf 14027432133) (lf 16712130745) (lf 126455112319016))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 9076798002144061472918) (lf 3522881)) (node (lf 82209907429036952849072136) (lf 1564735) (lf 17114587351) (lf 3482023)) (node (lf 7969822190145161576584) (lf 127008023109831) (lf 1957999) (lf 1597596)) (node (lf 88858040197222780681601030) (lf 16040730831) (lf 1720444884026638398) (lf 2031796))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 123709622395033) (lf 3178833)) (node (lf 10537345171) (lf 175926021586976) (lf 8634112179769926238370) (lf 3383707)) (node (lf 999903581619536014) (lf 12101532526851584983048) (lf 1941713) (lf 12215148598)) (node (lf 22542605918217) (lf 14027448521) (lf 3416479) (lf 14227767363))) (node (node (lf 40133852274697) (lf 1396149973036711974) (lf 14698569883) (lf 3391835)) (node (lf 954848893111255172) (lf 55531042086981) (lf 13208364209916567371846) (lf 117657408552976)) (node (lf 1335331) (lf 745551) (lf 2056403) (lf 1925155)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 3522841) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 1062946280693858444) (lf 1540282755446358086) (lf 3408183)) (node (lf 95117487743109) (lf 136901614297241) (lf 12913288357382577635406) (lf 3424615)) (node (lf 118209782145171) (lf 56630687948871) (lf 1007723) (lf 125354526933016)) (node (lf 125906229436549) (lf 13758931085) (lf 1040507) (lf 139649252048936))) (node (node (node (lf 1613957) (lf 15435915366) (lf 1613957) (lf 1613957)) (lf 1450033) (lf 136903762043093) (lf 3342663)) (node (lf 7674566190327676371080) (lf 69823216672815) (lf 53332689952801) (lf 3252619)) (node (lf 14698127515) (lf 7896134315035445444742) (lf 13503584176538449985582) (lf 15033663584)) (node (lf 100616656707719) (lf 13893165199) (lf 2089209) (lf 109963377180726))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 8265118743802991411352) (lf 3391829)) (node (lf 14295474323) (lf 680003) (lf 13134568226422340206660) (lf 3539327)) (node (lf 53328528744465) (lf 110514274869385) (lf 1007715) (lf 13422362659)) (node (lf 10920688686960707141640) (lf 14027432137) (lf 3514795) (lf 15033172035))) (node (node (lf 92918464454791) (lf 101717107957927) (lf 121510733455517) (lf 3342687)) (node (lf 47830433718291) (lf 112713432342661) (lf 127008828350631) (lf 9664552976)) (node (lf 811043) (lf 1794253) (lf 1126035161941164210) (lf 2031779)) (node (lf 828759099802173576) (lf 14295916691) (lf 3309863) (lf 125357748158536)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 119311441748167) (lf 3522871)) (node (lf 9731956871) (lf 136901614182553) (lf 15101321431) (lf 3211625)) (node (lf 118209782145159) (lf 98531217785703672605851654) (lf 2056427) (lf 16644243480)) (node (lf 1368103) (lf 5436465223) (lf 17114816699) (lf 13423247432))) (node (node (node (lf 4764803079) (lf 2031723) (lf 4764803079) (lf 4764803079)) (lf 1369121227842846736) (lf 136903762043081) (lf 3457353)) (node (lf 7674638256168252833928) (lf 17114325179) (lf 1585320401457250336) (lf 3375485)) (node (lf 10537361549) (lf 44535120453701) (lf 17114718415) (lf 1925276)) (node (lf 127005875364007) (lf 53331750412361) (lf 3187075) (lf 125356540198966))) (node (node (lf 40133852209159) (lf 12282388627) (lf 1794139) (lf 3539285)) (node (lf 14295474329) (lf 1728707) (lf 129757741858980) (lf 10939924496)) (node (lf 10805813393) (lf 119310502109321) (lf 811059) (lf 14362001443)) (node (lf 10920940892388331913224) (lf 15101206729) (lf 3227927) (lf 15435874371))) (node (node (lf 110512261111943) (lf 105015642841255) (lf 1008927827197329564) (lf 3473761)) (node (lf 47832446984211) (lf 125907840311429) (lf 1071983720075411622) (lf 10470227992)) (node (lf 1859747) (lf 1794243) (lf 16712130743) (lf 100066832859176)) (node (lf 1433773) (lf 8043744303020015894674) (lf 3457321) (lf 16644636744)))) (node (node (node (node (lf 4630585349) (lf 15772418144) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 9076798002144061571270) (lf 3408193)) (node (lf 13892706439) (lf 16845889723) (lf 14967070935) (lf 3342701)) (node (lf 153933775577110) (lf 113812943986823) (lf 15906676941) (lf 11275567144)) (node (lf 56627600613383) (lf 7449731143) (lf 2089087) (lf 15302295652))) (node (node (node (lf 10134560903) (lf 17047683198) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 136903762026697) (lf 3195211)) (node (lf 10403111059) (lf 17114325167) (lf 1859683) (lf 3473789)) (node (lf 12819062927) (lf 44535120437257) (lf 9372022478413690945710) (lf 11275624488)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 3260675) (lf 16644489270))) (node (node (lf 22541666164741) (lf 101167217918116) (lf 14967087323) (lf 3473751)) (node (lf 12147990661) (lf 55530505183301) (lf 61029942616135) (lf 9664225296)) (node (lf 15100813457) (lf 972888033719779464) (lf 2023651) (lf 15301640227)) (node (lf 101716705222823) (lf 1728595) (lf 3408153) (lf 1925315))) (node (node (lf 110512261111941) (lf 9076653869361651925142) (lf 53332690034775) (lf 3342691)) (node (lf 10268893331) (lf 8412670170696942895236) (lf 57731273498665) (lf 12080840728)) (node (lf 1315106069256880132) (lf 5436448837) (lf 16577781975) (lf 116559507521576)) (node (lf 1925295) (lf 186922681647172) (lf 3195179) (lf 125358553464916))))) (node (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 990910679573217476) (lf 3178801)) (node (lf 6198790635083801870468) (lf 101717107974297) (lf 69825364451415) (lf 3506533)) (node (lf 118209782161559) (lf 56630687899719) (lf 893035) (lf 116558433779736)) (node (lf 125905424130181) (lf 14832771277) (lf 16711884985) (lf 11275165736))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 9076798001593970114710) (lf 3547567)) (node (lf 114908697059465) (lf 4228309039) (lf 17114587343) (lf 3359091)) (node (lf 18924920850) (lf 118211393151111) (lf 69826438291535) (lf 13423050824)) (node (lf 100617059377319) (lf 14027448463) (lf 17114816735) (lf 17047126142))) (node (node (lf 11208417415) (lf 1466419) (lf 136904298930329) (lf 3211601)) (node (lf 12147957907) (lf 1597507) (lf 1876069) (lf 3408255)) (node (lf 999903581216882830) (lf 12101532530700077023240) (lf 1941681) (lf 1597475)) (node (lf 57727649128487) (lf 114912858284177) (lf 3449251) (lf 14228676692))) (node (node (lf 40134926016521) (lf 1396149973036711958) (lf 16846119067) (lf 3211615)) (node (lf 954862087250788484) (lf 55531042021381) (lf 13208364209916567371814) (lf 123154966773776)) (node (lf 303139) (lf 12175328519692063703106) (lf 1859795) (lf 1335403)) (node (lf 828759099802173604) (lf 5839151123) (lf 3293467) (lf 116561655005256)))) (node (node (node (node (lf 1335431) (lf 14362173526) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1540282755446358038) (lf 3424567)) (node (lf 95118293082253) (lf 101716973658265) (lf 123710025195735) (lf 3457383)) (node (lf 12282159239) (lf 56630151012359) (lf 1941739) (lf 126454038577176)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 1007707) (lf 12215287862))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 3288719401) (lf 119311441764505) (lf 3375433)) (node (lf 7674638247921714299016) (lf 1432213954964668462) (lf 193520556818512) (lf 3449251)) (node (lf 981886983818403986) (lf 8486430125394151096454) (lf 17114718439) (lf 15302099044)) (node (lf 127005875314855) (lf 16040714383) (lf 2089185) (lf 116560447045686))) (node (node (lf 1122313) (lf 12550840499) (lf 9150593986187843240088) (lf 3424597)) (node (lf 14295670931) (lf 811075) (lf 13134568226422340206628) (lf 83572547584016)) (node (lf 6509830169) (lf 119311039013063) (lf 1007699) (lf 13423108168)) (node (lf 10920940892388331929636) (lf 114912724066449) (lf 3547567) (lf 15033983072))) (node (node (lf 110510650499207) (lf 135802505339063) (lf 123709890863261) (lf 3375457)) (node (lf 30238247673863) (lf 125908377215173) (lf 131407143297191) (lf 15771762704)) (node (lf 1351843) (lf 1925325) (lf 17114800375) (lf 17046683683)) (node (lf 828759099802157192) (lf 14698602707) (lf 3375401) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 125359358771296) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 122610110881991) (lf 3277119)) (node (lf 11745239183) (lf 833265998702641304) (lf 15101321423) (lf 3228009)) (node (lf 7896026202252887867526) (lf 98531217821735768159698950) (lf 1941613) (lf 139648178307096)) (node (lf 30239724216359) (lf 6376005711) (lf 16846119099) (lf 14228553812))) (node (node (node (lf 2617434119) (lf 2031851) (lf 2617434119) (lf 2617434119)) (lf 97318524493969) (lf 119311441666201) (lf 3490121)) (node (lf 5570224147) (lf 12819292335) (lf 193520556703776) (lf 3391869)) (node (lf 10805813389) (lf 57729796874311) (lf 17114718383) (lf 2031772)) (node (lf 127005875298439) (lf 53331750412305) (lf 3219847) (lf 126456051843126))) (node (node (lf 40134925950983) (lf 6863008549520194945170) (lf 6376087635) (lf 3359063)) (node (lf 12147957893) (lf 1859779) (lf 125909249589412) (lf 92368640737296)) (node (lf 15100813469) (lf 972891882211819716) (lf 679987) (lf 14362632278)) (node (lf 97318121824421) (lf 14027399313) (lf 3277079) (lf 15436636262))) (node (node (lf 92918464454789) (lf 105015642742935) (lf 1008927827197264028) (lf 3490145)) (node (lf 47832446984199) (lf 125908377182341) (lf 1108012517094375590) (lf 10200834072)) (node (lf 1351717) (lf 1925339) (lf 17114783975) (lf 11274838056)) (node (lf 1925293) (lf 1744981) (lf 3506473) (lf 139651399532616)))) (node (node (node (node (lf 9592613182895642705925) (lf 16644833376) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 12819243183) (lf 8191327264458147414166) (lf 3440961)) (node (lf 927837190414786694) (lf 12550824091) (lf 17114587355) (lf 3211631)) (node (lf 153933305790472) (lf 127008023060679) (lf 15906676909) (lf 1474716)) (node (lf 30239724199943) (lf 7449862223) (lf 1720444884832075870) (lf 15436513382))) (node (node (lf 11208302727) (lf 11879686313) (lf 119311307448473) (lf 3244363)) (node (lf 14161207443) (lf 1144019321196298414) (lf 6913040483) (lf 3506557)) (node (lf 855771900466610318) (lf 57729796874249) (lf 1958125) (lf 1474595)) (node (lf 8486322024707295297670) (lf 12396576851988690042896) (lf 3293443) (lf 139650191573046))) (node (node (lf 40133852209157) (lf 1499191) (lf 14832853203) (lf 3490135)) (node (lf 14295474309) (lf 55531042054213) (lf 61029942616103) (lf 13087408144)) (node (lf 88521223381137) (lf 972891882211819656) (lf 2023635) (lf 15302156388)) (node (lf 97318121824393) (lf 5839167571) (lf 3424537) (lf 2031683))) (node (node (lf 92919001391241) (lf 9076626847213796245654) (lf 69825498701915) (lf 3375461)) (node (lf 10268893319) (lf 8412670172895966150788) (lf 57731273269289) (lf 100065759117336)) (node (lf 99517413531813) (lf 7315529805) (lf 16577781943) (lf 117659019165736)) (node (lf 1532067) (lf 22817710148) (lf 3244331) (lf 126458065109076))))) (node (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 1761367) (lf 3227955)) (node (lf 7379454317793297612932) (lf 136901614297269) (lf 69825364418639) (lf 3359079)) (node (lf 12282159251) (lf 47833655336967) (lf 909419) (lf 117657945423896)) (node (lf 99517413499013) (lf 14832738501) (lf 136905708208312) (lf 15771959336))) (node (node (node (lf 13221601413) (lf 16644866148) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 123709622509781) (lf 3211591)) (node (lf 114909770817679) (lf 8523341879) (lf 9371954918371161194702) (lf 3391859)) (node (lf 10537361555) (lf 127007486173319) (lf 69826438291503) (lf 14228357204)) (node (lf 96218610196615) (lf 14966972615) (lf 17114718399) (lf 12214362166))) (node (node (lf 13355901063) (lf 3691405331) (lf 136903761928345) (lf 3342673)) (node (lf 14295441555) (lf 565315) (lf 59930430971973) (lf 3441023)) (node (lf 1318945) (lf 12101532530700077006856) (lf 1712305) (lf 1335363)) (node (lf 57727112241161) (lf 14027448465) (lf 3457285) (lf 14362001475))) (node (node (lf 40134926082057) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3293535)) (node (lf 1237015) (lf 117111747322053) (lf 13208337187768711561254) (lf 125353990062096)) (node (lf 319523) (lf 1695949) (lf 1859763) (lf 1925283)) (node (lf 792726454291169416) (lf 14430150867) (lf 3227941) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 1540278906820018198) (lf 3473719)) (node (lf 112710479126669) (lf 136901614280873) (lf 15101321435) (lf 3506535)) (node (lf 14429642887) (lf 56630687883271) (lf 1958123) (lf 10201423896)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 8523833435) (lf 1474627))) (node (node (node (lf 1105927) (lf 16644882534) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 123709622509769) (lf 3408201)) (node (lf 7674638256168252850316) (lf 12819325111) (lf 1585320401457250336) (lf 3187075)) (node (lf 10805813403) (lf 8486466157489704943750) (lf 16040911055) (lf 15436316774)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 2040033) (lf 117659958689846))) (node (node (lf 13745036271623) (lf 12148170899) (lf 9150562459341049888920) (lf 3473749)) (node (lf 10537345157) (lf 1614019) (lf 13134550210374361710628) (lf 10470162448)) (node (lf 6509830161) (lf 119310502125705) (lf 1007667) (lf 14227767331)) (node (lf 10920940888539839889416) (lf 123709085556881) (lf 3383707) (lf 15301640259))) (node (node (lf 92919001325703) (lf 101717107859607) (lf 121510330736797) (lf 3408225)) (node (lf 47830433718279) (lf 125907571875973) (lf 1108016365720846534) (lf 16644177936)) (node (lf 1368227) (lf 1695939) (lf 16712130791) (lf 17046986878)) (node (lf 876591) (lf 14430134419) (lf 3408169) (lf 13422649416)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 119311441649815) (lf 3350935)) (node (lf 13892722831) (lf 1116994424628641944) (lf 17114603743) (lf 3178861)) (node (lf 1253401) (lf 118211393167559) (lf 7315693645) (lf 1277987)) (node (lf 30239321546759) (lf 7449747535) (lf 1144052309766652090) (lf 14362771542))) (node (node (node (lf 4764917767) (lf 17046683755) (lf 4764917767) (lf 4764917767)) (lf 11879702697) (lf 136903762043033) (lf 3539273)) (node (lf 1237139) (lf 140200551833775) (lf 15101305041) (lf 3416479)) (node (lf 14832378013) (lf 44535120453641) (lf 140203773452495) (lf 17046929534)) (node (lf 6715398561535624495238) (lf 53331750395977) (lf 3227907) (lf 12214689846))) (node (node (lf 13745036271621) (lf 101716973740197) (lf 8255168603) (lf 3408215)) (node (lf 14295441541) (lf 1613893) (lf 129757741613220) (lf 12080775184)) (node (lf 10805780625) (lf 7969930299079227113608) (lf 1666398938913718322) (lf 15033172003)) (node (lf 101716168335525) (lf 15101206673) (lf 3326231) (lf 1925187))) (node (node (lf 110510650499205) (lf 7010591510958326464662) (lf 1008927826794610844) (lf 3514795)) (node (lf 10256777027746147745798) (lf 7822338331541218279556) (lf 1108016365720617126) (lf 10939990040)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 17114783959) (lf 13087604776)) (node (lf 1433763) (lf 186922681647172) (lf 3522857) (lf 117661971955796)))) (node (node (node (node (lf 1122437) (lf 139653010145376) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 9076798002144061571222) (lf 3473729)) (node (lf 1187857) (lf 16845856923) (lf 140202699579599) (lf 3285391)) (node (lf 1261025489527685128) (lf 118210990497927) (lf 15906480301) (lf 12215091254)) (node (lf 56628540203047) (lf 14027448519) (lf 1720444884832075838) (lf 1474667))) (node (node (lf 13355786375) (lf 11879686289) (lf 136903762026649) (lf 3293515)) (node (lf 12013756563) (lf 516145) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 999887088542466190) (lf 12101532530700077023300) (lf 1958097) (lf 1474723)) (node (lf 1384489) (lf 12396644407632502292496) (lf 3326211) (lf 13422362691))) (node (node (lf 40134925950981) (lf 34638307680279) (lf 14832853147) (lf 3539287)) (node (lf 14295670941) (lf 46734143692805) (lf 61029808365607) (lf 109960827043856)) (node (lf 123705863938193) (lf 972891882211803272) (lf 2023603) (lf 15435874339)) (node (lf 101716168335497) (lf 6107603027) (lf 3473689) (lf 2031811))) (node (node (lf 110511187435657) (lf 9076653869361651826838) (lf 53332690001999) (lf 3391845)) (node (lf 12282175639) (lf 1630279) (lf 57731139051561) (lf 10201096216)) (node (lf 125905692598437) (lf 5436448781) (lf 16577650871) (lf 123156577386536)) (node (lf 1925307) (lf 121510330785989) (lf 3260715) (lf 14227955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa41ec3050815 0x19c213bc2770abe 0x20fe2ee827f8d5a 0x1682420c24b04f5) (w 0xf7420648438b16 0x16642a683f6908b 0x21262a685a0908f 0x1042425c6b70cfd)) (q (w 0x47c2ec85cf0caa 0x15dc24f841a909b 0x213e3618654893f 0x1b0c30448518c5a) (w 0x1ad242ac5d910a7 0x166433788578d6e 0x216e28b88598962 0x13c2114c2290139))) (q (q (w 0x46a42ec55f0ace 0x213c2ec485f81e2 0x16842a7826490c3 0x172c363861110c7) (w 0x219632c865d0b8a 0x52433c5550819 0x21a6202802b0196 0x52435c3dd07f1)) (q (w 0xcb2436c0c501aa 0x21be20e841f0af6 0x1acc438c6c30d81 0x10742ae842290e7) (w 0x108e2488317083b 0x48a43ac28f0b0d 0x10ec3ca487782b2 0x1f9243cc7a30f26)))) (q (q (q (w 0x200a43dc43f088e 0x10f643d87f3087a 0x1c4c381843b0e09 0x1b0c324443d887a) (w 0x1ac431d487b8caa 0x21fe361866c90fb 0x220e25988818d82 0x1a962e786a50aad)) (q (w 0xa3614682910f11 0x221634686a30cb5 0x133a443c2b904ed 0xae413d48898aa2) (w 0x1adc325488b8af2 0x1952447c66f111b 0x19dc33a487f90fe 0x1082449c6211123))) (q (q (w 0x1ab43264895863a 0x22662a6859c912f 0xa343b882930f45 0x226e125888a851b) (w 0x5f40c188250401 0xc7c20e489d82da 0x228615385a0913f 0x1862451c1af0095)) (q (w 0x214c30c48a58d86 0x1c7406c8726914f 0x1e4c22387a281b3 0x22ae2b985869153) (w 0x18fa456c8a70585 0x7c41b286010cd2 0x22c60668014915f 0xff2459c31f0029))))) (q (q (q (q (w 0x180a45ac5c50c9a 0x161a301c1f10b82 0x15e413d48b78ae2 0x22ee424840a9173) (w 0x174a45ec66f0969 0x34c3ca45d38d56 0xdda06cc0d901a2 0xd7245fc46b08de)) (q (w 0x175a460c35b0706 0x80c10045d78b82 0x1dac3ef80149187 0x10d422388108fbf) (w 0x1fcc21b87e6886b 0x1a8c3274435886a 0x133c1fd88c58d06 0x232644784b4918f))) (q (q (w 0x13da465c31f0841 0x9da466c1ad0afa 0xac410048cf834a 0x229645286c08563) (w 0x23241fe48d18586 0x194633b86509193 0x1a1a459c2d11165 0x163c2d048d38d86)) (q (w 0x180630081f08b1f 0x9f246ac1af03d5 0x22fc43448d78afe 0x22fe35686b890d3) (w 0x204a458c0e11161 0x37400a48d98b56 0x5246dc86907d6 0x2362063c0d7018e)))) (q (q (q (w 0x14542a448d98b16 0x11842d2859691bb 0x20122d2c1fb03f2 0xa443ca48df8b56) (w 0x16ac38a48e18e0a 0x1bec14386fc91c7 0xa2c148878c91cb 0xa9c13148e591ca)) (q (w 0x17c4356861c91cf 0x23ae17684d491d3 0xd7a476c5950ad5 0x19b425848ef8796) (w 0x102c32a85cf11e3 0x1a7247ac48111e7 0x23de294836510fa 0x21a247cc1750399))) (q (q (w 0x5bc168832b07ce 0xa542c348698092 0x1b1c32e88ba91f7 0x183430885c50b96) (w 0x22ee153848104c6 0x1b1c47ec6ad0cb1 0x155445088ff8816 0x22ee24088bb0a9e)) (q (w 0x19c4480c6ad0c61 0x12cc482c3451207 0x1b1c356860c920f 0x242e2d082631213) (w 0x17c2486c6ab0b6d 0x243431e490f8d5a 0x165a486c3650002 0x94c2b5827b0536)))))) (q (q (q (q (q (w 0x244e240840a9223 0x245632586b70c5d 0xb0a48bc07503d9 0x54c0a14919854e) (w 0x247644085a09237 0x50c09f82990579 0x16fe2e085be923f 0x60c269854503d9)) (q (w 0x93412d45c1851e 0x7b411e82011243 0x166445a86b89247 0x170c32583fc916b) (w 0xd04493c62f124b 0xfdc2a884ca9253 0x170c325867f1257 0x24b606480148cff))) (q (q (w 0x1bec379892f81b6 0x1240b782d11263 0x1b1c294859e9267 0x98c241860d0b8a) (w 0x15541fc460d9216 0x16d434e860d126b 0x162c32581f10bf6 0x224425645b5854e)) (q (w 0x19bc25849378d92 0x24ee42786b29273 0x184449ec6770cb9 0x118e231856a927f) (w 0x242a4a0c2510401 0x15541fb4943854e 0x251e28d84d0928b 0x252610d81db036d)))) (q (q (q (w 0x99a2c9c5930401 0x19dc31a494b927e 0x178e2e685e28c6b 0x126c20f494d8242) (w 0x1ebc18e87aa929f 0xfe41fe83dd05ba 0x254e16e83f692a3 0x1ae24aac3b10969)) (q (w 0xb5c45a4957912e 0x22d626984d50a2a 0x24a8c9510f65 0x244a2dbc5b90b6e) (w 0x16e61ee83f910f6 0x5024acc4ff0685 0x18408f495b8252 0x19344a2826292bb))) (q (q (w 0x1ae42e785c50c12 0xe0c17b49458d66 0x134c2a4818b12bf 0x25144b0c5990a2a) (w 0x13524b1c3f505ae 0xa9c4b1896584b2 0xf6c43749638b16 0x12c41fb80e708f2)) (q (w 0x176c337864d023e 0x1ad435c85c30b8a 0x259416b896112cf 0x258c3b987ab00ce) (w 0xfd42c58193052a 0xb44af4961829a 0x23b24afc4d30a92 0x8041bb896387da))))) (q (q (q (q (w 0x2596286851d0a36 0x25944b4c95f09a1 0x5bc4b081b304d6 0xb40c6426b87ea) (w 0x134c26882870406 0x9ac10d8545036e 0x9ae2c2816f0ade 0x1e6c4acc06712b1)) (q (w 0x170c31787710f26 0x1e6a4b0c3f70c96 0x12c24b5c79305ba 0x21bc2e284790ce2) (w 0x25841a183db0c62 0x25ac137806709fe 0xa543b887930f36 0x53402482ff05a2))) (q (q (w 0x1524338895490df 0x166431885150b8a 0x19c27f89670686 0x1a824aac2ff05a2) (w 0xa9c30689678c06 0x162c39c87850ee6 0x23761d888dc8c1b 0x1ae44b6c4b50b32)) (q (w 0x19342e185c50cde 0x39c08d464d8c96 0x11e42e7841f0bb2 0xa9c131890b0c12) (w 0x25461ed855512a2 0x25b633686b312d9 0x25be3d982dd0f55 0x86c326895107f1)))) (q (q (q (w 0x9ac4378287036e 0x64c0b7856f05a2 0x162c27584ed0092 0x24cc0a68323063a) (w 0x13544b5426b8b0a 0x98c2aa83f705ae 0x25b415385cf0c12 0x75c0ed878d0c9a)) (q (w 0x64c13581ad051e 0xc742c584eb09da 0x16620ebc933029a 0x19341fc426b8702) (w 0x15540a6858b10df 0x192c1fc495184c6 0xb0c30d89718b86 0x98c2aa89510456))) (q (q (w 0xb0a4a8c14d0326 0x18644b689738456 0x7340d6877892eb 0xb7426484c712de) (w 0x16cc34b8519098a 0x11f424183650c72 0x166425885050702 0x172c35a85f10cea)) (q (w 0x187431085c30b8a 0x162c0c982c30c36 0x19c39245b3858e 0x48400a80c90e36) (w 0x25de125825b0052 0x25e64b5896f035a 0x19c42e285dd09a2 0x5bc2a483b1096a))))))) (q (q (q (q (q (q (w 0x5bc4bc497b85ae 0x54064871e92f3 0x25de0c1818b12ee 0xce419d81cf0ee1) (w 0x25dc3c68793035a 0x12d44bc84d502ea 0x170c2ed85ef0cde 0x25ec28a85990d6a)) (q (w 0x18244a885b30456 0x64c0b789750b9e 0x16ce2c582d7029a 0x5bc0d9894104f5) (w 0xcec0e7877292a3 0x1e343d581830672 0x17bc33784b512a2 0x5d42cc86b50b86))) (q (q (w 0x13542868515082e 0x15bc268851d0b0e 0xb5c18e84eb0326 0x210420b85868677) (w 0xa9c19d896b12de 0x15bc16885b30546 0x162c27584ed0092 0x259219dc14d063a)) (q (w 0x5bc0d9895104e6 0x1e32139c50d0a3a 0x14744b28201049a 0x7544af45b38f72) (w 0x6a42d984d109a6 0x16ce1fa816f0ade 0xd041dd891b0db1 0x166435a85c30c5e)))) (q (q (q (w 0x19c38f89690a2a 0x1dcc110821f0436 0xb443d585b3036e 0x13b4024816f05fe) (w 0xc8c18e858b09d6 0x7540db45b387ea 0x145426989690436 0x16cc15389450b32)) (q (w 0x1240c9816f05a2 0xc742c584eb09da 0xdb448845b387ea 0xb400a82f706d6) (w 0x9cc488c4d109a6 0x105420b84130b66 0x5bc2b782d10b0e 0xc8c18e84eb0092))) (q (q (w 0x9ce19d859b07ea 0x2104289829b0401 0x63e0c7824b0ad6 0x63a2d9c64d07f9) (w 0x92c12d418f8406 0x12d413f85f09237 0x13fc03383bb03a2 0x1e4c3cd87710dae)) (q (w 0x8ac0a6823f1236 0x94414d856a84ff 0x6cc0b7820112a2 0x251612587a08be3) (w 0x9fc2f885130ad6 0x105c20985b3031e 0x13b40c9816f0ade 0x6b40a6831d09d6))))) (q (q (q (q (w 0x17342fb418f8366 0x8ac31b81d104ff 0x13fc03389550686 0xbfc3c9879b0ee2) (w 0x173430945f1829a 0xa9c31b82630b9b 0x19c27f878d0686 0x17c43b88555031e)) (q (w 0x1240c982ff12c2 0x1e4c19d832309da 0x162c139879b063a 0x8ac30d82c28be3) (w 0xfdc325864d0b86 0x173c30482630aaa 0x6b43c682a712ea 0x53427681930be2))) (q (q (w 0x248a2f8c58b0676 0x16cc0b781d503ba 0x75432641dd8f72 0x9142aa825b07ee) (w 0x25d42e7860904c6 0x64c0d481dd054e 0xd020eec14d0b16 0x18c447387ab00ce)) (q (w 0x12d430686710b8a 0x173c1d885550c12 0x19344b6854907ee 0x7740db820d0436) (w 0xbfc2f88587031e 0x64c0b7856f09b2 0xc742c584ed0092 0x63e139833b029a)))) (q (q (q (w 0xcec0c785450b65 0x24cc276814d03ae 0x104c488418f8b16 0x75e1688587082e) (w 0x1faa0eec1290401 0x1662139c2e505be 0x62448d433b8a2a 0x8c1c482f68827)) (q (w 0x60c2e084d309aa 0x6dc14381d68b67 0xdac2b5859703f2 0x5417b83ef049e) (w 0xb4426884d3005a 0x12d20ebc04902de 0x16ac0eb45f19206 0xb40c182f706da))) (q (q (w 0x75e16884d109a6 0x19c2fbc14d0241 0x176c2d587f50f16 0x16242cc86b50b86) (w 0x541f7824f0ad6 0x1240b782d10316 0xac17b460d8a2a 0x16cc30684d50712)) (q (w 0x1e920ebc2d103ae 0x63c0eb85b38b56 0xfd449984eb0ade 0x17f40f841d7863a) (w 0x18362a982628bfb 0x184e2cc895707f1 0x1acc1fc854d0b31 0x155430946318c92)))))) (q (q (q (q (q (w 0x152c26549118a9e 0x152432685151247 0x19c19e878b0482 0x1bc42ed86830242) (w 0xec41dd85c30b92 0xff4464864b0c9e 0x16ac3fa882905ba 0x172618e84ed029a)) (q (w 0x482326c0670685 0x18f41b24951828e 0x24cc0c785c88c7b 0x16ac41c418f83ae) (w 0x17262d5873683af 0x255625a8903067d 0x12744afc12b08cd 0x212c31749618b22))) (q (q (w 0x25a642585ee92cb 0x239a4b6c021010d 0x18ca456c2a7115a 0x25de2ef86338d46) (w 0x82a05fc0bf04a9 0x24541fd4255811a 0x239c2a788a092f3 0x18262e786090d82)) (q (w 0x1b060a684b30cda 0xb0a4bdc2871235 0x18c36a497d8c3a 0x20fc25a497f80ce) (w 0x21024c1c1211303 0x153c2d04985850e 0x215408f498791ce 0x262e44685da9313)))) (q (q (q (w 0xf54058498d87f6 0x25ec014892c931f 0x17ce35185f2925b 0x103a4c8c861081d) (w 0x39c208494b9296 0x265645d85b29327 0xa942cc8505115d 0x11ec1bd81690a9e)) (q (w 0x99c13482c708fe 0x18441fb84b1096a 0x172c324866d0d66 0x103c32a865d0b9e) (w 0x172e0a683dd01e2 0x1cda2c9c5130b25 0x16ac3d287bd125a 0x5bc17f82d10b96))) (q (q (w 0x46a2e5c0490326 0x172a2e7c3f91316 0x16a22e5c2ff0b72 0x25d22c8c591093a) (w 0x204c15388e710a6 0x246232ac14d0b56 0x170c11588130c36 0x145432585490b56)) (q (w 0x19542aa891107f2 0x112c1a6814d11b2 0x12a42b7828f0b0e 0x1e5c1fa84ed0326) (w 0xd36499818f0b96 0x5342a7855510dd 0x170c23c89388cbb 0xfe4409864b0b52))))) (q (q (q (q (w 0x19542a685890b16 0x87c10d814d0cba 0x15bc3d7834d036e 0x13b4024819302de) (w 0xd36499818f0b96 0xb441a6892d0e51 0x172c3cb804902de 0x47a0c7c933031e)) (q (w 0x1ab42ee434d81da 0x17760b789488b97 0x864325c9670a51 0x161a32ac59d0b42) (w 0x1b1c450465d8876 0x12042e2c6590b8a 0x104232cc9130b16 0x17162c584810b8a))) (q (q (w 0x103a437c2f509a9 0x19c08f48d98aaa 0x22c616888b0925b 0x24ba49cc04902de) (w 0xb44024872702de 0x1662497c939031e 0x23722e1c5c30d6a 0x63c3ca46b58456)) (q (w 0x10ec46d418f925e 0x1240b782d10656 0xc74215886891b7 0x16ac3de486991b6) (w 0x104443f84b291b7 0x24e64bb811e91bb 0x50a4a4c23f015d 0x1e2a098c1450262)))) (q (q (q (w 0x19524b3c77d0902 0x12c433a86770d92 0x16ac3d284810b16 0x5343cb873d0f3e) (w 0xe44497893309b2 0x253433c43918646 0x21a438e49338962 0x63c1c8892f0f42)) (q (w 0xb0c44984b4831f 0x21a621b85868723 0x161a449c43f0b0d 0x1b0c2f6492f888e) (w 0x4b4060856a92eb 0x119423140c18b2e 0x224a060c1510182 0xf9c20f412d8526))) (q (q (w 0x31e16880c688c7 0xa7614f829d0ad5 0x12d214fc293125d 0x119633b83bb0cea) (w 0x2fc20c85a50ad5 0x7e4080813d0286 0xd9443e8664817f 0x27220cc48b027b)) (q (w 0x24fc207409d8442 0x19d614885868b4b 0x11e40a280c1017d 0x9a42d0824501ce) (w 0x1adc30586c511ce 0x834110821f0b6a 0xa4c15381b703f2 0x5bc0c9828b11ca)))))))) (q (q (q (q (q (q (q (w 0x1cf43d081170092 0x161c3d2858b0f3e 0x2fe2d584370cea 0x19d405f80c70f29) (w 0x15bc26c816f086e 0x2fe0c784eb0092 0x239414889950f2d 0x63c08b82ff0326)) (q (w 0x16e42d940c1817e 0x224c063c79505fe 0x1e5c2b7818f0182 0x2f41f940bf817e) (w 0x5bc43680be817b 0x2fe0c7804905a2 0x30616188a704d1 0x134a0c7c4930971))) (q (q (w 0x207a0fcc4d50712 0x16d605f84eb8b5e 0x16d2436c02106bd 0x10ac2c345b58b56) (w 0xc8c18c844a90fb 0x265603381d0927f 0x15aa4cbc41b0f2d 0xdd428887db017a)) (q (w 0x25405840bd8a26 0x266e35686c69333 0x26762b784c109e9 0x1a0248ac915068d) (w 0xa44bd48bf917e 0xfb4246841a933f 0x211443d83f89343 0x19c03086de9347)))) (q (q (q (w 0x11c024827c934b 0x149429388ae934f 0x26ae2a884e69353 0x13924d6c4c109e1) (w 0x21ec20749af8326 0x26c61ee830510d6 0x132a340c6ad0d01 0x266c34548c5918a)) (q (w 0x1a36351868c9337 0x210a343c9750d0d 0x1a8c34149758546 0x26ce2b785868d07) (w 0x118a4dac1290541 0x1140db4427884e 0x230a231c21f04ea 0xfc27a48c3843a))) (q (q (w 0xfdc4ab8598936f 0x26ee2b3825a9373 0x13c22dfc5bf0001 0x15ec27a49bd8aea) (w 0x1941a349bf8982 0x27060da827c80cb 0x2c24e1c0950285 0xadc15849c58126)) (q (w 0x210410f827c8563 0x12f427242b78496 0x27262be8840938f 0x188a4e5c5ad1075) (w 0xac442046238c4a 0x273e1eb80b2939b 0x274618284bd09cd 0xeba4e6c5791399))))) (q (q (q (q (w 0x10405449d3812e 0x2e42b549d5807a 0x2c00180e293af 0x276e022827893b3) (w 0x1342345c6ad0d15 0x13ba356c51b05d2 0xf744d149dd8982 0x277e2c5859e9347)) (q (w 0x278612580ff1115 0x9601282050321 0x272102c3ad0451 0x5bc231409d8082) (w 0x960b680248453 0x165a0dcc16f0371 0x143c29d44638a26 0xcbe168832e8a77))) (q (q (w 0x130a196c2d10659 0xb4419544c385aa 0xfce16983f28657 0xbda17ec2cf05f9) (w 0xb3c17c42f7859e 0xbee16782fa85f3 0x6da211c42f0845 0x5bc0de41b782de)) (q (w 0x6ee0b781ba837b 0x642290c50d0a41 0x5b40c6419182da 0x165e2b98984831b) (w 0x278243ec57110f9 0x5b44614985850a 0x146628285189187 0x9220d1c1670345)))) (q (q (q (w 0xb24188424982d2 0xc5616483148623 0x5e2189c2c90625 0x141c295417982ca) (w 0x14a628385288a57 0x5ea25fc509097d 0x1cc46a417b82ca 0x274627c89d093c3)) (q (w 0x22da455c2891155 0x141c4d449e38866 0x24c638089309353 0x22dec5bd0001) (w 0x171c00e40018b76 0x16ee2fc81f0803b 0x7c22e3c5fb03e1 0x181c12441f18bfe))) (q (q (w 0x17e631c83648493 0xd922fdc63b06c9 0x19041b245ff8c7e 0x181e330845886cb) (w 0x12fa22cc66308b1 0x1a9c2ab44bf8cf6 0x155e35485568c73 0x1162303c6c30c0d)) (q (w 0x1adc31c44598d6e 0x76351801c8c73 0x17422f0c6770bc1 0x1abc2dd45d18c4a) (w 0x17e635785f88b77 0x17ea2e3c6b10b8d 0x1aac2f345fb8d62 0x189635586288bcf)))))) (q (q (q (q (q (w 0x922314c6ab0d29 0x1a7c00042498d56 0x7c634f81f08003 0x199a2f2c6690bc9) (w 0x19a42de463b8cd2 0x17fe33485fe8b7b 0x522f4c6170bd1 0xdbc00a46178fb6)) (q (w 0xb4e169801486df 0x52167c2cf0029 0x1f6400a463f8e8a 0xb1616280148c83) (w 0x52168c2d10029 0xda400a42d585aa 0xdce1b9801486d3 0x52330c7770029))) (q (q (w 0x1f0400a46638fa2 0x19a63e280148ccf 0x5233bc7e30029 0x1ea400a467b8f92) (w 0x1a7e3ea80148d2b 0x52351c7010029 0x1e4400a46a78f9a 0x1aae36e80148d53)) (q (w 0xdda00ac7230029 0x1d241bb40138026 0x2600483768d5f 0x1aba007c00f06ed) (w 0x1d9c30b43778ece 0x130e0b984c28c2f 0x190231fc1630c7d 0x1d1c16246418eca)))) (q (q (q (w 0xb560b982d4858b 0x198225fc16b097d 0x1d7433146618e76 0x199e3a686668cc7) (w 0x19da334c7510cd1 0x1d5433d46778ede 0x1a563a186948cf7 0x1a8a34fc7610d3d)) (q (w 0x1d6435346a38dee 0x1aa639f86a88d4f 0x52355c6d30d55 0x1bdc49840158e32) (w 0x3c00987de8d5f 0xd7a358c8350012 0x13d235bc3d305de 0x1b4e0d686c38afa))) (q (q (w 0x1b7636585cd04c9 0x22ba158c2b11171 0x133426785050702 0x1e4c182879c899b) (w 0xf9418385b68e03 0x1fd238cc40d0822 0x2112391c82905ba 0x275413e474590ca)) (q (w 0x96a3a3c57f0226 0xf7c48647498052 0x262c1fe476587c2 0xd1a3c8c1210eef) (w 0x85445745f18be2 0xfe40e882c307be 0x172c44685f30c3a 0x1ea609085db0bbe))))) (q (q (q (q (w 0x10923e0c175099d 0x44442047c588f2 0x1f3607485b68f93 0x19a22c7c47d0b1d) (w 0x6644e347d18192 0x1f6612689b48fab 0x607c80010ba9 0x16fa07cc0e90235)) (q (w 0x4842eac05b00a2 0x220425847db81f2 0x22e623e858f0fc7 0x24360e881950c05) (w 0x24c6074824704c9 0x175649885d51219 0xfe2486c47d0961 0x19b444688711092))) (q (q (w 0x9924f2c4b10cde 0x3243ef49e78aaa 0x27ae2e5812093d3 0x139a101c2030321) (w 0xc5c24f49ed8332 0x128424d86b0893f 0x27c604480b293df 0xd1a4f9c54f04c5)) (q (w 0x19da4fac06705ba 0x27de41c8009001e 0x27e604480770165 0x2a24e2c06d1389) (w 0x1f32054c093011a 0xc7439747cd81da 0x43c44f49fb8e4a 0x27f643885d8913f)))) (q (q (q (w 0x82a431c87110c5 0x142c2cc4187830e 0x232e08788ca93ff 0x1f7a500c5770b51) (w 0x1f7a4e2c9f9138a 0x167a501c109021e 0xfda502c2110426 0x2812503c2cb058e)) (q (w 0x2826108820f13e6 0xef42fcc5f90c85 0x15ec18e841a8c87 0xf9c214841e9417) (w 0x92612485fc941b 0x846108820f04d1 0x18e24ffc50513fd 0xb8c33f4a0f897a))) (q (q (w 0x984352467f8a2e 0xdec491859884c3 0xdc27349238a2e 0x84c10789c69423) (w 0x284e02d8120841f 0xfe41fe82e30ec9 0xe742714a15940e 0xd450843998732)) (q (w 0x285e25e84ca9423 0xd8e1b183610779 0x28662bf81110501 0x286e28585070b39) (w 0xd1250ec4bd1421 0xe5c2ce4a1f80ce 0xb3a510c4830966 0x19c0904a23805a))))))) (q (q (q (q (q (q (w 0x289e1dd8346944b 0xfe21a6c0510699 0x14642cc40b5816a 0x5dc02d81d29453) (w 0x177c2f981d09457 0x15dc29684f6945b 0x288e0b68a22945f 0x1662518c0511429)) (q (w 0x18f41fb84570992 0x2d401a85b70eca 0x28c408f81d303a2 0xe545038a1313fe) (w 0x28c624185a0816b 0x132a519c4831429 0xbf251ac5050a12 0xf1c0574a3793f2))) (q (q (w 0xc8c1d74a39812e 0x128404b83c70a5e 0x28f600982d09477 0x28fe1bd837d108d) (w 0x29062ff86990a31 0x198a294c6a10a51 0xdf44574a438012 0x162c5108599096a)) (q (w 0x20fc08f4a45921a 0x11e407384b1148f 0x1802524c41b0842 0xaa44574a4b845a) (w 0x6cc2784a4d8586 0x240c1a34a4f8a62 0x54c4e249038966 0x8ac1ea80c914a3)))) (q (q (q (w 0x1fca529c2310dde 0x295e5298a55944a 0x1cd425a86790bc6 0x2cc4ea896c94b3) (w 0x147c1054025804a 0x9410086b1011a 0x50c0948095012e 0xae40a981410502)) (q (w 0xedc20c84530222 0x6fc08b8a530fe6 0x1f7441a88330ed6 0x20ec12588110afe) (w 0x8c4377822b08f2 0x296439a83950762 0x8e40ee40258f76 0x54c4e28141047e))) (q (q (w 0x44403086ef07aa 0x20d43b5894d0192 0x1cd416182a31022 0x11e4105c6790c46) (w 0x12d433c85e314aa 0xef42e3864492db 0x185415643bd80c2 0x187c0f882c3055b)) (q (w 0x18561de81d10be6 0x27140a0823f03b9 0x77641a876b02a6 0x14b4212856509dd) (w 0x1843d4461f863a 0x1da40ee86ef0c8b 0x204408887dd1066 0x83430a49c58f76))))) (q (q (q (q (w 0xae41408193138a 0x20cc3b480c90222 0xec423c824b0afe 0x200c3dd896d072a) (w 0x20443f9883b01be 0x77410685c68c2b 0x122c06481110cca 0x11e440888330ed2)) (q (w 0xb0c15183950762 0xee433f86ef0c36 0x37c401861506c2 0x1cd43f987bb12da) (w 0x147c11f818683bb 0x1f7c35882010112 0x24c04a80970252 0x54c22981430282))) (q (q (w 0x106406481110572 0x1f7441a88330ed6 0xe5423c883b1022 0x1bbc39a87bb12da) (w 0x25b40ee83b70776 0x963dd8827004a 0x19e42f18a570e69 0x82a0c3c0250962)) (q (w 0x77625888110946 0x7743f980671299 0x942588679030e 0x22ba012c7bb1076) (w 0x24aa0c3c66f0cfe 0x166435c88970d02 0x12d4321851706f6 0x1fcc5068803030e)))) (q (q (q (w 0x162c3ee88330ed2 0x17c416d88ae830f 0x19c1db847d0906 0x8c41168187115e) (w 0x11e43ee88330ed2 0x7420eec47d0906 0x190a28fc2c311d2 0xaa40c346158c8a)) (q (w 0xee433f861b0586 0x283425a88030c2a 0x20cc3b487f30416 0x11f424184790fba) (w 0x1eec2bf811103ba 0x19c4c141879022 0x19164f5861c8c2b 0x19c30a83b7149a))) (q (q (w 0x11f408881dd030e 0x1f7441987690906 0x61e3dd88110afe 0x1f7a0eec2bf1085) (w 0x2ac049866581b6 0xf540a989ef011e 0x1843f986ef0416 0x2534064804d00ce)) (q (w 0x19b4438873503ba 0x940c384b10cf2 0x9641388110f76 0x61e3f98a530e69) (w 0x200c0eec2dd0f21 0x61c033873501be 0x3e42de4187904e 0xd3451582a50c02)))))) (q (q (q (q (q (w 0x188c2f1827f0586 0x1f7441987690cf2 0x1f6c335848a8417 0xe5420c867f0bb6) (w 0xef43d4427f896a 0x172c48780b4877b 0x186c30e888d10ae 0xd841de82a50586)) (q (w 0x1cd406f880304fe 0x1da410584b5072a 0x147a05ac7dd1066 0x200a13fc195054a) (w 0xedc39a80df0f52 0x2d40338615072a 0x1f744198769030e 0x16da05ac025104e))) (q (q (w 0x19c08f80e91426 0x17f439a8a530fe6 0x1f744198769045a 0x12c433c85e3069a) (w 0x209c05a84b10416 0x16c00e40b5804a 0x16dc1bd837f02ee 0x2244498834d096a)) (q (w 0x1aec35e85cd0bc6 0x22bc28b85990d7e 0xd9200ec22d0bfa 0x243c2cc85d50a2e) (w 0x186c30e885310ae 0x11f400e82c30c32 0x76153858b0906 0x740c3c7e31141)))) (q (q (q (w 0x9405a820b8b16 0x209c3ee88330ed2 0x2d62b085a8804b 0x28bc30f84ef0452) (w 0x128c18e857b0a5a 0x16c2114c1bf1076 0x12a4114837f8b36 0x13fc3f984fb105e)) (q (w 0x964088025104e 0x1ac41e582e706ad 0x106c21084990076 0xc7c1f38577093e) (w 0xd5e48284b48453 0xfda0cdc19b09cd 0xabc10043bd87be 0x16c643885a28917))) (q (q (w 0xfe408d83e10001 0x19bc44686790bc6 0x178c50945d58962 0x187e2de8a4a8c2b) (w 0x742335c85310c5 0xb841a146818d0e 0x133c4b481ce8d0f 0x73a35dc4bd0332)) (q (w 0x262413447a98332 0x166445f84ca90c7 0x139a45fc51706f6 0x12f427d87d50736) (w 0xf9c50548e98332 0x18ac18849058852 0x234c3ed88e909ce 0x12f433c866d0bc6))))) (q (q (q (q (w 0x178c1a648e98332 0x23a6258867911d2 0x1ac2495c31d06b9 0x924b4c3c30796) (w 0x11cc1c74025829a 0x2404585150a7e 0x184c27780db0056 0x15941f783ed05a6)) (q (w 0x6d4100842507b6 0xadc13e82af017e 0x162c0888a3b0b2e 0x21f42d587e50fea) (w 0x1d344d285710952 0xa1c12580670fe2 0x42c4cf82d08117 0x10ac20f841b0226))) (q (q (w 0x1d1a1c7c57107ce 0x8fc0718153011a 0x6ec100800b0006 0x165c15b827d055e) (w 0x45c045838f0222 0x1d344d28571037e 0xa1c12580670fe2 0x1fd415189e48117)) (q (w 0x1f94088888b0b2e 0xa1c045847910fa 0x199a045c0670496 0x106c02380cd01c2) (w 0x15c41f3842b083e 0x1d1e28b8598871f 0x215c1fb84c70b31 0x22b430d8555111a)))) (q (q (q (w 0xa9c0e481c70586 0x1f8c42141c78b16 0xa9c0e3801d12db 0x26262d587f4838f) (w 0x1efc3f7874b038e 0x215449849a580ce 0xd942db87db10ab 0x26943f247db8c7a)) (q (w 0x1eac3f58025071e 0x24c430f438f80ce 0x1b2c31185cd0586 0x1fd430fc2a71086) (w 0x1eac1c784790946 0x14402d80250116 0x19c3df87ef0e96 0xe3e143887c8117))) (q (q (w 0x6d439280c90ccd 0x5d40e784fb0fda 0x177c2f9891b133e 0x44413e81930242) (w 0x1eac143824b0ae2 0x191416149a58fd6 0x73c0ba897a938b 0x13fc09085df0be6)) (q (w 0xa1c13e81930ff6 0xe3c0ee89eb8496 0x1092505c5710222 0x6d405f866307de) (w 0x5d40e784fd1042 0x177c2f9891b133e 0x9f40c98a0b0242 0x15c412582870222))))))))) (q (q (q (q (q (q (q (q (w 0x43c07082d09417 0x10ac066841f0836 0x1e42506c57107ce 0x2834517c7ad12de) (w 0x22c4d28a0b0e86 0x4444f54a0b804a 0x22ba4f5c38f0ae2 0x24341cb822d076e)) (q (w 0x19c42d182c30966 0x17642e588710c3a 0x1d6c3e788290242 0x165c15181dd1046) (w 0x16ac4f584790222 0x37c38f49a5934a 0x282c4d28a2f13d7 0x28324d2c08b004a))) (q (q (w 0xb1c2664a0b8ede 0x7140e08a21099e 0x5a42a78553032a 0x994134858f0586) (w 0x176c4258a0b054e 0x18742ec887110a6 0x39c08f85cb0ce2 0xf9c2b8842b083e)) (q (w 0x7043ae8a0c8383 0x173434841c18b56 0x17fa3aec263099b 0x72505c48308fa) (w 0x1f8c2d04a0d89fe 0x1ffc3a78a0d145f 0x28362c582a70f86 0x18f213fc22d04fd)))) (q (q (q (w 0x47a51dc48308fa 0x21563e685b710aa 0x1fec2d58a0d1009 0x22c01281c10fca) (w 0x21542fe41c1934a 0x283643180ed05ca 0x294e17282e30fb5 0x22e443180ed0f22)) (q (w 0x29661bc87da94af 0x1efc3f7874b14ad 0x178c509861e94b7 0x1b041cb85a30d96) (w 0x218c0768a5b0906 0xa9c3df87ef0e96 0x279230fc5ab0fea 0x291200ec2a7003a))) (q (q (w 0x188443888571122 0x71416186190c36 0x187c0ca801d14b7 0x1efc2d587f5054e) (w 0x17fa00ec74b0fde 0x16ac41b461f877a 0x297e2d587e094bb 0x298641c801313ed)) (q (w 0x20a200ec1dd0039 0x17f2531c2a70b56 0x1f3c3ad88230f9a 0x299416f879094cb) (w 0x9fe13f8a6310c6 0xb6436084830fb5 0xce6153833904e6 0x1b06412800f1485))))) (q (q (q (q (w 0x218c07683390f21 0x16ac41482a71172 0x1f3c3ad882304fe 0x16c4336427f8fd6) (w 0xecc48384b30736 0xb6442a87db1476 0x208c3c888b904e6 0xa9c3f587cf0eb6)) (q (w 0x16ac41482a714b6 0x1f3c13f8195032e 0x9400e88230eb6 0x764d2808b0382) (w 0x261a0e0c4791265 0x9ce478885310e2 0x70213fc8711085 0x9ca00ec01d0116))) (q (q (w 0xa9c4f2408b854e 0x66434084e68383 0x222a139c4fb097a 0xee425a43398222) (w 0x5c40b6825a8fb7 0x4de09b80e290ab 0x261e212856509e9 0x269606f80e10029)) (q (w 0x28f200ec14d0039 0xd7a51ec317063e 0x16342cc4a4385d6 0x298e2d5802494b7) (w 0x299618b84a10835 0xd72533c0db0d29 0x29ae18f8a6980da 0xd6a533c3d514ce)))) (q (q (q (w 0x299a536c8c105fa 0x10cc36c871f0192 0x299e0128287003a 0x232c4d2c0cd1349) (w 0x29be2b8843307ce 0x13ec0b784f50ec1 0xf541aa820b059e 0xb5431f82c50c82)) (q (w 0x29c633186770d56 0x23041ea86ed0011 0xa9c3354a7386ba 0x47c37885d90cd7) (w 0x39c539804d00ee 0x106c21084790936 0x1dc1ae4a7394ca 0x88c0db4a7587aa))) (q (q (w 0x1ba2111c4f509de 0x88c374c20b09f6 0x1b9c37886db0dd6 0x29cc2b28a750da2) (w 0x82a538c1bf14e2 0x190434f8a7389f6 0x198c33b863f058a 0x25f62e5897c94eb)) (q (w 0x1dc53bc02b06bd 0x1bac3744a7987aa 0x1b4437386f10db6 0x29c418e8a7514f2) (w 0x1cdc53989fa8dcf 0x1cb439887210e2e 0xfbc08480c90842 0x10cc2b883310dce)))))) (q (q (q (q (q (w 0x1b446046e7850e 0x2c37889f70dd3 0x1b84374800e8dd7 0xf541ae46e99002) (w 0x1ba24fdc06d13ef 0x11e425086eb0382 0x43c465841d07da 0x1b9c2198571063e)) (q (w 0x745318a6714de 0x144426146e7804a 0x2160428a6c8987 0x1ba61ae802306a9) (w 0x2912375c2fd06a9 0x1afc36582c30552 0x1e9c4a686450cf2 0x16ac3de87410f6e))) (q (q (w 0x1b9c1188061004a 0xb0a533c025050e 0x29c6153866b0c32 0xa9c0cc84fb0a3d) (w 0x20b253ac8050ffa 0x140c3b187d714e6 0x88c53086c10012 0x6fc524856507da)) (q (w 0xf0c1e5800500c2 0x6fc08b80850dd2 0x29d43fd4005813e 0x20c427d88e8810b) (w 0x186204fc7e10eda 0xa9c13fc2c304fe 0x140c04f88288a07 0x11e427a809f8462)))) (q (q (q (w 0x29b420e8565007a 0x14001810f1196 0x9cc41840058662 0x294c1fb45039052) (w 0x9cc3e9882b0ebe 0x1f3c52c86c084e7 0xfb413988230eb6 0x39c20f83db07de)) (q (w 0x172c08f834d1426 0xb0c30d861d111a 0x140c153848308fa 0x8c404f808508f2) (w 0xbfc18e831700c2 0xcc42b885ab000a 0x1b9c5378a670866 0x16012801d050e))) (q (q (w 0x12c4042c88f07f1 0x9ce438859e813f 0x10cc2b880050b0d 0x1072002c025003a) (w 0xb4a00ec31f0226 0x22042ce450387de 0x162c2ce46c18962 0xce612583388dcf)) (q (w 0x2ba002c14d0009 0x7723adc239012a 0x1fda474c067029a 0x1f9c39488e901be) (w 0x190a474c0051012 0x19bc35c84b51246 0x193c44688970d06 0x1754241847d142a))))) (q (q (q (q (w 0x1f1c3a9865d0fee 0x15cc198814d101a 0x1ebc2d58813050e 0x16c012880911d2) (w 0x248e002806100a2 0x188c35c87471499 0x11f450a8653112e 0x19743fb85d50906)) (q (w 0x16c02889230392 0x53440687c70ea6 0x204c2c582870ae6 0x202447487af0b56) (w 0x28ca0e4c005004a 0x176c01785d5111a 0x1e44090867b05ca 0x1f1c3a980db0192))) (q (q (w 0x1fda2eac14d101a 0x72439485d50cba 0x23a440485ab1026 0x143d782870ae6) (w 0x37c3944025804a 0x28343c841c9800a 0xa9c0a6822d038a 0x29140ca8a56838b)) (q (w 0x21c442b88911462 0xb0c30c861b0c42 0x5340e3820b038a 0x1fda0e2c2a70b16) (w 0x298c40981c50392 0x9440687c70ea6 0x289a012c0051012 0xcdc08f41c580c6)))) (q (q (q (w 0x72610782c2838f 0x82e16d85170995 0xd02107c315067d 0xe64259434185fe) (w 0xe601c83108733 0x223428b82e3108d 0x15c090431190ae 0x1f340d0826680af)) (q (w 0x175630085fd0b7a 0xe641cb839309c5 0x211e34e852a8733 0x139a474c5171371) (w 0x106a186c30d0342 0xb941fe49238932 0x16d62da84f09373 0x28362b6859b09de))) (q (q (w 0x11ce23b836b08e5 0x11de0a583bb0965 0x2702513c3a7065d 0xf44db49c18afa) (w 0x28ce28d84d6936f 0x1032522c305120d 0x21fc2064a498a9a 0x2fc13e4a4d8962)) (q (w 0x1c603882d294a7 0x108420f83a70659 0x48a1d3c57107de 0x1a6034815701fa) (w 0x2ca0abc479113d 0x26ac41e4a57811a 0x14740c484d29357 0x13bc05f84f094b3))))))) (q (q (q (q (q (q (w 0x20f443d895294c7 0x29be26084d294cf 0x1342539c3050b71 0xf9c2104a758982) (w 0x29ee064866094f3 0x198253ec4330ef1 0x2a060708a7f819a 0x92c2b989db0b2d)) (q (w 0x15bc2608a6293b7 0x2a1644284e69507 0x231a543c4330b0d 0x266c2cf4a8985ba) (w 0x2a360898a789517 0x29ea547c2dd07f9 0xf8c5264a7b81b6 0x11541fc4a9188f6))) (q (q (w 0x59c0b482629527 0x2a5e078840e952b 0x46a54cc4c10ad5 0x22341fb4a9b8eee) (w 0x2a7e080841e953b 0x1f2a550c14d0235 0xa9c4324aa38b5e 0x148c5414aa58902)) (q (w 0x2aa618c84ee954f 0x1082555c5750a6e 0x81c0c64aad8af6 0x22562bd8894840f) (w 0x2abe16682c913d9 0x1baa558c31d06b5 0x9040f546eb8dd2 0x2abe27e8aae9567)))) (q (q (q (w 0xb0a55ac0db0e41 0xc744604ab78462 0x23be17588ee9573 0x1f7255dc58b1141) (w 0x18d44ac4abd8b5e 0x11c20f4abf8d1e 0xc9420e4ac18836 0x10ac5604ac3821e)) (q (w 0x22a562c57107ce 0x9040f3408b829a 0xe841f6800e958f 0xd744608421083a) (w 0xf402285710866 0x2b2e17b84d49593 0x2832566c0450841 0x1b2455d4a0d8a5a))) (q (q (w 0xb2432c4acf927a 0x1f1c32cca5f0596 0x2b46031811e94bf 0x2aea569c1991175) (w 0xf0c1af4ad58902 0x124c44f4ad785fa 0xf261e484b895b3 0x12e256dc4c109a9)) (q (w 0x99256ec46d02aa 0xfb45604adf854e 0x267456482229583 0xa3c3ba80050982) (w 0x15c455e87cb0fae 0x13d2002c7c7063a 0xc742b882231592 0x2b8644185a29593))))) (q (q (q (q (w 0xb12571c4c11591 0x227c39080c9156a 0x1f4c0cc808b08f2 0xa3c00287e10eea) (w 0x19d42c385ab0dfe 0x101c55e87cb0f4e 0x163c784330ae2 0x1f1c55e86590f95)) (q (w 0x20f2002c7a7000a 0x19d43c74ab58902 0x1f2c3d38a5f0ae2 0x10dc52f4ae5957a) (w 0x2af43e587a715ca 0xf4404780b294bf 0x1f2c32c87a695cb 0x2a9c3e94659957a))) (q (q (w 0x1a443658aaf0b3e 0x162c15380050f7e 0x1e3c01285ab0fc2 0x1bfc32c8abd0f96) (w 0x5344a687a714be 0x1efc0338abd0f96 0x1e9e52f86ff000a 0x1f1c43e828f0f1d)) (q (w 0x19663d387750cb2 0x281c32985e30bed 0x297c37f86590f86 0x133a4a6cabd0f96) (w 0x5343e784b5067a 0xa3c0f681750306 0x193c34182cd058e 0x134503888d0cde)))) (q (q (q (w 0x1e3c03186db0482 0x1dd432c87c3129a 0x1efc52f86ff0f4e 0x1f7455e87cb000a) (w 0x1966196841a800b 0x161a36dc3ed129d 0xfb420f47a78516 0x135410384d08f7f)) (q (w 0xa2c3ee42078aca 0x135a4a6c0050f9f 0x15fc140494f8a3a 0x297e29e84d0940f) (w 0x1f0c2d585b90fc1 0x142b982c91126 0x1f3e00287cf0fba 0x10dc002857f0b0d))) (q (q (w 0x1f3c3e3894d0fba 0x9f23e7c7dd1546 0xa2c449494d835a 0x10dc3d34aa38ae6) (w 0x2a9e29e84d28f4f 0x134a557c0830245 0xae41404abd8a3a 0x100c26a4ae78af2)) (q (w 0x2bae433826695d3 0x1f662c982b30fb1 0x2bb611f82390402 0x107420f83290a05) (w 0x24c45145038af6 0x15fc3d348a38652 0x24860c189208f4f 0x24ba577c57d04f1)))))) (q (q (q (q (q (w 0x70c1a1492f8ade 0x22ba0e1c9d1060a 0x162c42c4af18556 0x636016818c90b3) (w 0x138c27382170345 0x2bce2c586c08347 0x2400780130d45 0x219c1324af58e22)) (q (w 0x2bde427885301e2 0x78e014801f03c5 0x248e2bb83ed1245 0x12042ab893d1089) (w 0x155e0b5816907ba 0x104257cc5af0ead 0x221618289d1110a 0x1c5a2abc58b0aad))) (q (q (w 0x155e2ab874f01be 0x39c2cb82a312d9 0x940a684810aae 0x275e14d89d68aaf) (w 0x6b4100863f0986 0x1d8c0b1817d0356 0x18fa57dc5730496 0x2dc38b810d01b6)) (q (w 0x2bee0c18afa95fb 0x271603082311389 0x4d605881350159 0x1d8c0b181890915) (w 0x15cc15b824b04b6 0x58e57e8597050e 0x16ac3ab85570ed9 0x2bec39c81630b5e)))) (q (q (q (w 0x92c4cf825b04fa 0x165c1438573056e 0x261437a416395fa 0x1924435448b82c6) (w 0x1d3c3a983dd0d4a 0x5a42c38893086e 0x1bd4143857302d6 0x122c3b6858b02c6)) (q (w 0x7c0f441638ed2 0xad413b448b8302 0x6cc4d64557834a 0x1d8e44c840c8e9f) (w 0x228a44cc0610241 0x229c54a48a380d6 0x27dc3a548a78586 0x139c026806705fe))) (q (q (w 0x17cc34686d1039e 0x239c456860f0462 0x5a40b385ab0eda 0x1d5c0a6816b02ca) (w 0x1ce414886f50b5e 0x16140b18741051e 0x3244fc863e82cb 0x1c5c44f815307aa)) (q (w 0x8ac11884790da2 0x162c15388ad1216 0x1d2c21985ab0eda 0x5a40b3816509fa) (w 0xa3c39c81630e82 0x1bd42d78757029a 0x24242cf41658522 0x59c2c588e7054e))))) (q (q (q (q (w 0x5ae0b1874102d2 0x148c0b5852d0ed9 0x940b2875f1506 0x1ce437a85af0eae) (w 0x596203828f0522 0x10920e7c38905ed 0x22da2d4c5a90ac6 0x1ad42cc416582ca)) (q (w 0x1bd40a688a7096a 0xa9c2c58165086e 0x182c42b816b0a46 0x1db447386111122) (w 0x5a40b187410b56 0x1f120b2caf902ce 0x12042ce416b85fe 0x12044a1463f8b16))) (q (q (w 0x59c2d5876d0b16 0x1d4c0b1874102d2 0x58e2d7875702ca 0x10920b2c3bb0969) (w 0x58c3b4416781ce 0x5a61d4832a82c7 0x58c39e46b589e2 0x1b462b7889282c7)) (q (w 0x244a37ac14d0961 0x1c5e51083930a9a 0xbda39cc57d0e9d 0x1f3c37f473d805a) (w 0xb3616684be8dff 0x2b6225fc28713b5 0x15bc5314741885e 0x1d3e2b78a868e97)))) (q (q (q (w 0x2a623a9c4331571 0x15fc54647578ade 0x1da608788a28ebf 0x27d21d3c00b074d) (w 0x10a4114476d89fe 0x10a60a489c48453 0x13da35dc4fb0d75 0x1f52279c4f30ab6)) (q (w 0xac53644f789f6 0x20437747c586b6 0x1cc3ef47cf8f12 0xe2c09c47d58f12) (w 0x2c09b4893870e 0xb3435241378006 0xc14079825f0b7e 0x102c2068843060e))) (q (q (w 0x974002884f10e2 0x19241fc425f82c6 0xf7416e82df04be 0xc14155864a84bf) (w 0x210c2ce8a1b0602 0x192442788710816 0x58c1ee825f07ee 0xb3648a83f684bf)) (q (w 0x133a183c3dd05ba 0x234c31986830386 0xf744a986490c9e 0x213c57541c3897a) (w 0x218454b464b90a6 0xf94075840e8d4b 0x3c44d84861860a 0x183630684e49147)))))))) (q (q (q (q (q (q (q (w 0x12f4453c30509c5 0x250e078811c922b 0x103a4d6c0eb0819 0x9ac1fb49c5860a) (w 0x2212135c857111a 0x21fc422488581ce 0xd407b487f895a 0x10724edc26504c6)) (q (w 0x26824fac03b007e 0xc4a4d0c57b063a 0x121c45749f78c56 0x19524fcc163090a) (w 0x58c4d4465582c6 0x1d960b187649353 0x16da2dfc1630b7d 0x58c2de45b782c6))) (q (q (w 0x18060b186008b7b 0x17f2301c1630c05 0x58c2dd45fd82c6 0x171e0b185c68b77) (w 0x1c620f8c16303e1 0x58c50a471982c6 0x60b18000942b 0x922457c163115d)) (q (w 0x58c525424982c6 0x1f360b187cc9497 0x2bc22eac1630ba9 0x10b4408416382c6) (w 0x10fc383442d8e26 0x1ed2216c42d0856 0x298e45585870ade 0x10b43fb84370e09)))) (q (q (q (w 0x2a3604181ec885b 0x48a29dc53b0a91 0x1c4c377815d00fa 0x12044f24a958e6a) (w 0x2a2625e8a889533 0x2ae62b6856f1061 0x4c004800f0d4d 0x25c43624ad99036)) (q (w 0x2bae2df836492e3 0xfbc2bf810b083d 0x7c60f882ac95e3 0x2502156c2831235) (w 0x9dc13d891b834a 0xac24a0c2890ae6 0x2baa158c2771236 0x15f44a6491b85b2))) (q (q (w 0x134439e84d2929b 0xdb6288850d06da 0x13ba39ec03f0655 0x185a575c4f10092) (w 0x144c3a4856b0172 0x34438846178a22 0x18f4312831295f3 0x162c240825e95f7)) (q (w 0x2bf605b812284bf 0x47257fc9a90b3d 0x21f41b64b018bc6 0x2b141f386589607) (w 0x3c420846598ae2 0x27de2df89f6960b 0x264a294c6030a51 0xbda4c9c28105fe))))) (q (q (q (q (w 0x1d2c56c4b078056 0x134c0c684d09613 0x636288850d03ea 0x1d2c585c5af1035) (w 0x247a586c5110a1e 0x29c2587c0470086 0x29c6240814d01e2 0x30e06780c305a1)) (q (w 0x1bb2586cb0d1069 0x227426946ed8482 0x14340ff81fb104a 0x2be439941ff8a22) (w 0x2be62d78834913b 0x9f2588c5ab1069 0x2f62b9824b017a 0xb74376c1c50dd9))) (q (q (w 0x10cc48087f109f2 0x29c4161880f0c3a 0x2c34416822b029a 0x29cc3f84b13854e) (w 0x10dc2238b15901e 0x2c5e40d8b0d105a 0x203c412843306d9 0x2c5c3888a711626)) (q (w 0x2c4e400881b0456 0x13e430e89010dd9 0x9da376cb0d105a 0x1bb416182a30222) (w 0x112c581882505ba 0xa24400822b0fe2 0x2c4441c8b130f72 0x206c0a68117106a)))) (q (q (q (w 0x2f43d046ed95f2 0xa243768433017b 0x20e457c8b130f72 0x1c42376c8351622) (w 0x20d440086ed162e 0x1bb657c8b111072 0x20f24a2c94504f1 0x186442788711092)) (q (w 0x15cc4a282a30586 0x53453887b90512 0x203c38887f10902 0x1bb4215843f0876) (w 0x20b41158af91036 0x2c4441c8835161a 0x203c5388b0a8ddb 0x2c4e11585870ae2))) (q (q (w 0x1ee4589828f0f41 0x2c4441c86ed1156 0x34439946ed906a 0x1bb637687110f42) (w 0x16bc40d8a710049 0x9741158711052a 0x1fc1ae47338f0e 0xbfc18287110fe2)) (q (w 0x206c40788bb14e2 0x161c2d785470ae2 0x22ee586882d0456 0x1e8445d82910e65) (w 0x6640fd81f50486 0x1cce3c38b0d105a 0xb4c1b6831f13f5 0x29c440783ef07ce)))))) (q (q (q (q (q (w 0x160c2b585af1036 0xb412b82910e22 0x1344269818d1176 0x1d9c28981990e66) (w 0x20b411585110a1a 0x7d41218787161a 0xa1c3d0402d83f6 0x161c01687b9031b)) (q (w 0x1bb401687b90ae6 0x7d62db8a3a805b 0x10dc2238b151001 0x90e586882d087e) (w 0x1e82399c4811489 0x1d9e4078b03004a 0x1ee44a282a304fd 0x16043b38a710902))) (q (q (w 0x5343c385850456 0x1bb401682430e22 0x29c405e87b884ff 0x9fc21d8433101e) (w 0x161411582430e22 0x18aa016cb0b005a 0xb441a40bd8b7e 0x90e18289aa805b)) (q (w 0xb60168b111071 0x96a13fc14d0585 0x12456645818abe 0x213c46982428c57) (w 0x1bb6024832c8487 0x2c340fd897b0379 0x22ee016883503aa 0x22b244ec14d1139)))) (q (q (q (w 0x6ac3dc81930456 0x96c122889d1176 0x76c0ea8af91036 0x1e8441a81d7005a) (w 0x70e27e81c283ab 0x206c21b87670e21 0x101c2d7858713c6 0xa1c125856b07e6)) (q (w 0xdd428983f50f42 0x6ec00587870a22 0x7ec0ea81b90ae6 0x2e41a8b0d005a) (w 0x12040e882430bd9 0x1fc43b384fd00ce 0x15cc0c9822b0cba 0x16ac41c85af1036))) (q (q (w 0x20045518711105a 0xb40fd81b90016 0x7543c38835161a 0x7540dc8835031a) (w 0x2e586802d03f6 0xb6288850d09a5 0x21a20c6c5730f71 0x1b742d141b98ae2)) (q (w 0x3c41538aa510ce 0x24dc55d41d58902 0x15241d88aa30f72 0x1204286850f0016) (w 0x16ac41c81b9101e 0x161c55d818c83af 0x1fc4336844710e2 0x20042dc8305095a))))) (q (q (q (q (w 0x14443a5882d03ae 0x143c00585490762 0x6e440784810a1a 0x1e820c6c5ab1072) (w 0x636585818d0522 0x6e60d185bd0bd5 0x19c46980f101d6 0x19b446e805300ba)) (q (w 0x12f418284f90e66 0x120441683b10966 0x1fc43a5814d0a92 0x21f432e881b101e) (w 0x1444286850f0872 0x634388800b0fae 0x22e457f41d79072 0x92c25f861683b7))) (q (q (w 0x76c15182a70f72 0x19bc336831110e2 0x20b42a483b1096a 0x1434287874b029a) (w 0x1c4400587d70a22 0x200441c858b031a 0x2c2c2d5858703ae 0xec427e890283af)) (q (w 0x15242408067105a 0x203c3f8874b029a 0x10e443e865d1036 0x2c288850d0a1e) (w 0x76e41c818d0e22 0x76c1b683510a91 0x7fc268878705ae 0x143428781d7104a)))) (q (q (q (w 0x161c2d5800b0a22 0x1384485400b8f42 0x120455285c510ce 0x75607882a703aa) (w 0x20b43dc880f1616 0x2c2b785730ae2 0x1c442d588390b16 0x754012400b831a)) (q (w 0xa1c14787b90f0e 0x162c005818d0e22 0x1444287874b105a 0x13143d085ab1072) (w 0x288c0ab808a83af 0x203c1f383ef06da 0x1e1c2b581d50332 0xa1c14782570f72))) (q (q (w 0x160c0c687110a26 0x20b42c5800b0b0a 0x16ac41c850f0e96 0xb4286851109a2) (w 0x2c2c3d081d7104a 0x20f42a888a68017 0x18fc36388fd0d16 0x1204256402d8902)) (q (w 0x55e1ee83f68117 0x6362658965067d 0x75e20280d308e9 0x2aec43288670db9) (w 0x7ee15381db81e2 0x7fe2cc895712a5 0x2c12121c0430659 0x5e426743518902))))))) (q (q (q (q (q (q (w 0x120c292859c82f3 0xdd616e83bc86db 0xc141f184850815 0x14362dd86968997) (w 0xefa287c5bd1495 0x144e1c985118bf2 0x63a2c1c3b70969 0x19c1a3418f885e)) (q (w 0x17f40cb85b68bf3 0x1b761f285b68c2f 0x1c4607580ef0b7d 0x1802399c2831081) (w 0x2740a147678552 0x1e1e1ee826a813b 0x16da3d0c54b09c9 0x86427240f581ea))) (q (q (w 0x8c17b47b9842a 0x1fc616e88888faf 0x263a400c14f156d 0x2c41a480f8126) (w 0x144077811c8017 0x36c06486629037 0x10411081ba904b 0x55457382b90286)) (q (w 0x20d617183f6905b 0x20e638f8ae70e6d 0x1b9a416c4971059 0x2196243840b0736) (w 0x2c41d58093065d 0xf4c226486786b2 0x167a434c35b06b2 0xf4c1aa4889854e)))) (q (q (q (w 0x22b60da84f4913b 0x6ea45dc5790501 0x5bc13c49038082 0xe0428c494582e2) (w 0x80600582008703 0x2732461c00b1185 0x2c00449578016 0x3e005800e8013)) (q (w 0x28f2009c00b0025 0x2c56449658016 0x26ae0058ae2931f 0x25024e6c00b15d9) (w 0x2c15849418016 0xac600486a88017 0x180251ec10d04ed 0x4c34a4a45854a))) (q (q (w 0x3c34f4a4b8012 0x2bba538c0090026 0x148c4d74ab78572 0x21ec4e249af83ca) (w 0x4c00782b090f7 0x2b260bf8abc8563 0x2a4a7c17f129d 0x4c330400b8572)) (q (w 0xaec1004acd8012 0x2b8e0a486ce8577 0x47a576c18315b5 0x8f4100404f809e) (w 0x60c1564af9846e 0xad4157820095ff 0xab60be82ac856b 0x24009800f0029))))) (q (q (q (q (w 0x32406d86a29607 0x163422c4b058de6 0x110e221887688b3 0x2b3243bc2e50b6d) (w 0x3c5254acd801e 0x25342b386d29497 0x2c36125894c9617 0x28f2577c1ad15dd)) (q (w 0x2be40f54b118356 0x246e16f891a9627 0x2c56083810d0d4d 0x2c4a221c0830885) (w 0x2c2c4a6834f04a2 0x256c1004b0b835a 0x25343b0495b856a 0x41c3ef476182e2))) (q (q (w 0x16bc3d14b13821a 0x1ad635a84f4962f 0x1e8a58cc4410b0d 0x112c2c34b1b8b66) (w 0xab615682b4963b 0x1f7c0d58b1304ee 0x2c7e3b580c901b6 0x1cd2590caf903c5)) (q (w 0x53454c4b1f963e 0x2c8e2d786a69533 0x2c541d8848110fd 0x2a243338b1906b2) (w 0x9e40d681d90d3e 0xad451182d10cc6 0x39c2b983dd021a 0x21540be824b02ea)))) (q (q (q (w 0x32406d897b15fe 0x5bc15641d9963e 0x92c0ec859704fa 0x164a0eccb1f0ae6) (w 0xb4c13c856b034a 0x43415a867705aa 0xab62a084f2834b 0x92c4bd817d0349)) (q (w 0x69606d80c90ae6 0x6943b782b91289 0x5f44ab41a58ae6 0x5bc0d5867712f6) (w 0x32406d81a504fa 0x2c7c2b9824b03b2 0x40c06a8014834b 0x267c07141d9816e))) (q (q (w 0x2c7c1fa80b703b2 0x31400a40e3834a 0x16bc39541d981aa 0x6ac0ec86f31532) (w 0x38c2cb827d0546 0x69458f85730496 0xb54169856a834b 0x8044eb867683b3)) (q (w 0x2bfc0be84c30016 0x5bc0d5899f12f6 0x2c342cb82b704fa 0x2c7c2b981a501c6) (w 0x12044d1400b8496 0x2c58b879901c7 0x2c3d185b301ce 0x164e2d78798834b)))))) (q (q (q (q (w 0x21fe3d187010b72 0x7aa4a2c5af0895 0x80411e8b0b0e7a 0x1b4c2c382270752) (w 0x9442b3827710ba 0x1e6239ec57304fa 0x1bc2dc8123088a 0xa7c0a886a90e02)) (q (w 0x1cfc590406f819e 0x255c03780e492af 0x1cfc20383f50e7a 0x15cc13e825104a6) (w 0x1be0d2800b0f46 0x2c03788870f49 0x111c557406f834a 0x2c0d6887e81cb))) (q (q (w 0x534240809e834b 0xa7c58c86fb0f32 0x1e8c2b983dd034a 0x1e8c2d9806f0016) (w 0x2e005871d0016 0x1be14482830f45 0x3f4332400b8016 0x2a7430540fb81f6)) (q (w 0x1f540f541a587ba 0x4a405d866595f2 0x211205dc76b037e 0x231a43fc481159e) (w 0x9142a9825b02ea 0xb740d2c1a504ca 0xa9c07383dd0fe6 0x255e44982fc848b)))) (q (q (q (w 0x4543ea804706b2 0xf4c06d80bb016e 0xfd40688155037e 0x45205dc4c5080e) (w 0x34405d8045016e 0x1cd43dd8407048a 0x1eec073887f103a 0x14c427840bb8016)) (q (w 0x268e23486b0848b 0x34438980f10349 0xa9c1ee87f305ba 0x4a40938664834b) (w 0x1f52332c76b037e 0x36c0df81e90192 0x2c3c4ab886893af 0x89406487d50fbe))) (q (q (w 0x6fc332813f0282 0xfd406d80d102aa 0x11e42cd84c5080e 0x1eec068871303f6) (w 0x91c43b83fa844b 0xf7425e830f0c72 0x6bc4f44639911a 0x18f42078639105e)) (q (w 0x182c308867f127a 0x36c112819304d2 0x3c40fd8485090e 0xf740d280d10e26) (w 0x1eec153858b000a 0x3c40688712834b 0x1eec0d2881d10fe 0x2ee39a80bb0016)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340335139282386731012),(2,1491011),(4,119860593524869),(5,824251647521382485),(7,119860593524871),(9,119860593524883),(10,85771705958532),(14,8191327264457543311495),(18,8412530502476195242009),(22,38387453524891685003911241),(28,12027664488512367419431),(39,10330320810210796642311),(43,1261025489527644165),(50,99135754491495030840434705),(52,972878684850626695),(55,12416639145),(56,63778253305456582278062212),(66,23690125394),(69,1585336894333050960),(78,67102983902946036691419280),(79,436900846606368800),(84,53199119357155448965890183),(90,9408947493957323702462),(93,41209800280884839990512836223152349269),(94,1472713363241877508),(95,1121523314164293729),(96,2287643989510319243286),(97,896305396825923718),(99,9187433421241846603863),(108,1253460),(113,572010484829167638),(114,75263048690883548272599190),(122,119989097627488584571437060),(124,1261038134381191187),(125,1116992223927541911),(150,1121531561441042585),(152,8191349768708831756430),(154,7674638254518985408648),(155,995412076687196295),(158,12950091770787864870978),(171,186922815889476),(177,314468809833471633322033012791),(178,1585320400047570961),(179,9076798001593970114583),(180,1076477972109123718),(181,9076766473643772076103),(188,881501563393400308432514646020),(189,160535408844804),(195,4686022487209387941920),(198,267426484283635819374929559620),(199,8302025743298780012704),(200,1026915284316102788),(205,108202698242201285109817351),(209,7261830578286269596025549368918022),(219,819750800968704134),(220,487301631484059930168359232224634370834436),(221,1035923583082487942),(222,1035927981531652230),(224,4685909895568832258080),(225,31133566489239492303028265),(226,99135754568056224505602065),(227,84627796074365790785314838),(228,886461786031288140784453672992),(231,1067469673342738564),(234,38387896242242555199545369),(235,554663032026972182470398083225),(236,75566940325728392431321220),(237,4685896380920115945497),(238,3726625148991978020872),(241,828759099802173573),(248,567511831393255470),(250,2576128492272046993798198600974340),(252,125909249663140),(253,572008835561480217),(255,4501491998275928735817),(256,102266259734690),(257,1026918033095172228),(258,131401304367238),(259,8449559153044570308740),(261,13134550210374361784393),(263,54504960150234700186573878032471719942),(264,1396146124343336982),(273,74357461319984127709347974),(276,9408956488511255027847),(289,1035941177416278159),(290,1108012517094187174),(292,477411250738151442),(298,8707655931444088512657),(303,4685909891720541708343),(304,124826092322162294569361431),(309,1878068120527716429),(313,1860056473280561214),(315,855785096552431766),(319,1441205211233648665),(326,12416393256),(334,1108009767241474203),(335,1121531560635736217),(342,127006882013350),(344,119860593524916),(346,105015642783906),(347,9076626847213997645974),(349,1148522920823586978),(354,80273342496835),(358,31435207625812043975131144),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(379,954875284611965060),(380,1026932878649892996),(381,1026937276696404100),(382,1026937276964839556),(387,31435797944143150066507784),(390,108202698242201285713911815),(392,229254953082957),(393,12027736546106405347334),(394,12027736550504854511622),(405,963883583378350214),(406,1035941177416278150),(407,1035945575865442438),(412,1148536114828992693),(413,25503309946),(416,12101960372664677203976),(422,10330424401798990340103),(424,103367843486942513972305945),(427,31435650338658765257310216),(433,1513259508011958288),(434,15053020595190753755202),(436,923326993851793540),(438,14093884496543895789647),(439,932334193106534532),(441,986377388634980484),(442,1531279404750774345),(443,119860593524899),(447,16644833407),(448,200118431940677),(455,1121514519010926773),(456,436893148481191968),(460,886471457437845056170932953120),(467,75264118746180302954217619),(478,186923084324932),(484,68010268698602297154412704),(505,981902380739747986),(521,1031425482020004013),(524,311992929939422362203222278210),(526,999917878962077846),(529,1013428127551529110),(531,9076811516241478590614),(532,34087612129297),(534,1121515609998917656),(538,119307279974472),(542,119302649348120),(545,8301940157860812103830),(556,1878052727767580698),(561,139654822838458),(562,1932097571355099153),(569,123160135106716),(571,12986944728737324933137),(581,828761848581243013),(591,9408812373322977894601),(607,1121500773102297223),(609,15436906723),(613,12618144960200965808201),(614,2941239),(629,139654687866976),(633,130857387475110),(635,13208364209366676987945),(641,69823657410009289765077124),(646,24495603758),(647,32038969410704325728059396),(648,262472305868950137102397882384),(649,262472305868950136002550710288),(652,200118431940684),(655,31434358922440823179313160),(656,130307430383788),(660,499957839600140334),(661,1648386740299874350),(669,76775497444674020832575662),(683,828762948495548566),(704,135802035544228),(705,1585320400316342304),(711,1720444883154198590),(712,1148553160883396798),(713,16711581792),(715,1121500773102297238),(722,1400667318371532822),(724,631423777755100336306609701014),(728,1860056472475123774),(729,16711581822),(730,75264709141078651300274302),(731,1787965337157812228),(732,572010484829167686),(733,26106216494),(734,1823994134176776196),(735,1842008532686258180),(736,9187509997278986576008),(737,27985395820),(738,4685909891719534927894),(739,26374651950),(740,16711385214),(741,3449113),(742,3547447),(743,382851050450919446),(744,3547409),(745,3252503),(746,51509735027119074550266493384966422532),(747,3350807),(750,833265998501306502),(752,3514649),(753,3547417),(754,3318043),(755,3252517),(756,3350821),(760,31435650338658765123092488),(761,3481897),(763,153938137653256),(764,99135754491495030840434713),(765,14499618272979467206722),(766,26575978542),(767,14942340130748496445506),(768,27112849454),(769,27448393774),(771,15237560095721782919194),(772,1860056471401062438),(774,886458763938104537795170590758),(777,67077457748050),(778,1950081180787482629),(779,262463237633873295893512470532),(783,1002834194426917858628946395202),(785,3547457),(786,3252551),(788,3252585),(789,9076770979996205637767),(792,27649736789),(793,3481929),(794,3514697),(797,3318111),(798,14610298737421724516418),(799,1720444884026662999),(800,80273342496875),(801,262470492148165809933201719312),(802,176473763946504),(805,15237433991081509568534),(806,99135754459968184181399577),(808,3514709),(810,115457101795689243911897166),(812,616563660990074482535658275016),(814,1121531561441304760),(816,756685010740740136),(817,1026900988382969956),(819,900800198816596040),(820,954843394345042004),(821,1860056471401062422),(826,1121531561642467481),(827,1143994578694602878),(829,963850593599782998),(831,1878058225996832845),(832,13245230645675735433224),(833,3481957),(835,99135754586070623149162501),(837,3449191),(838,3481959),(842,819735405523927094),(847,1035908187637710950),(849,684627416702812184),(850,10367462027677024051225),(851,1008886589873487968),(852,98965845491844),(853,657604719426961424),(854,125909249663177),(855,10201645080),(856,136354073264332),(858,74357461319992925010313350),(859,8449622214435878797445),(861,31133566403654604560826376),(864,4686022494356415168544),(865,1040455772025577638),(872,1121523315103957145),(873,1040455772025577641),(877,1108005919353659542),(878,14647106653327127003140),(883,210015244632158),(884,972891882211819653),(885,68916741666351189388239046),(886,1035941177416278183),(890,193520556818457),(895,548888),(896,1035937877538299975),(904,15089828501747556081668),(907,7748752081750438496603893685411872),(908,983027757818548728225922727940),(913,9371972920119111884869),(921,9076653868811761819798),(924,1071983720276615343),(926,5050891984291736356703306610131094),(928,123709488177287),(930,38386863152510234679238678),(931,208915397386317),(932,101167217918085),(933,1121527164602957921),(935,1121523315238314168),(937,9187518998432538239112),(939,9224493560170953719986),(941,936844940499099788),(942,1616826354777866278),(943,7969961830873688367239),(944,6789226070776596316262),(945,115465033918161135642271766),(946,262468981064678267941168398340),(947,222109872504895),(948,1040449722765156487),(950,99135643833552435346219033),(955,18858287172),(963,1878068120661958733),(968,382843353869525000),(976,13208422760010325221414),(979,136903627563161),(980,89464348038150891455676424),(988,13208337187768711503919),(991,9076798003793396162710),(992,13134824931601100324932),(994,8412688191692790612104),(996,9076766462650938220725),(998,14647012062339038109700),(999,1117003217700716560),(1000,7822234725106060394580),(1002,9150490364358582894632),(1003,954875284611965065),(1004,77075920897963378869551261),(1005,1585320400316006417),(1007,136349240836228),(1009,210562987048992),(1016,107598235323379625314820132),(1024,1441205211233591313),(1031,7416383839136319078535),(1037,1261055727171215367),(1042,1026920231379976292),(1046,631418941572030871145016434838),(1050,1531279404348096589),(1052,6567788573550718206006),(1054,12618036868861838114889),(1055,2892057),(1056,9076653869361651949718),(1057,210015244501054),(1058,1540282755446382614),(1059,1765480330611507246),(1060,1720444882952806462),(1061,3416421),(1062,28412966809682178847457288),(1063,3383639),(1064,2810185),(1065,3383607),(1066,12349513891),(1067,3416445),(1068,572016532814282784),(1069,4501460470880117825568),(1070,130857387319462),(1071,1261055728110796825),(1072,12618036865012607426579),(1073,18740379517029239962648584),(1074,14094852773211485651023),(1075,4665484110048257434146167671890056),(1076,614082944839222818653569482888),(1077,22817726549),(1078,7969930299079092641925),(1079,1031448573777313925),(1080,3383679),(1081,3137917),(1082,1121531561642467497),(1084,119309091897416),(1085,12581143376865792696342),(1086,136903627808952),(1087,4685909891720541560854),(1088,3137889),(1089,1724931989905735712),(1090,45640750174646680762785830),(1091,1148519072331514006),(1092,1720444884832075831),(1093,1148519072331612310),(1094,3416405),(1095,2892117),(1096,3514721),(1097,923346236244992154),(1098,8523368657784919367830),(1099,3449173),(1100,1261030437799796753),(1101,1148519072331636886),(1102,1013428676904665284),(1103,999917878962102407),(1104,1720444884831944759),(1105,3800421139085892444185),(1106,3137857),(1107,108202919607636519910301769),(1108,119309092462664),(1109,136903694672041),(1110,9076838540037124972679),(1111,3911115110478942584878),(1112,959376134184910982),(1113,7933005284632488460420),(1114,1031448570488635477),(1115,136903694934200),(1116,572010485097414688),(1117,9408695262138332397718),(1118,228704928792608),(1119,4501473983878291660877),(1120,972890232944377992),(1121,105015844151461),(1122,12581165904211053658180),(1123,31435797993682746101760036),(1124,436895898468384800),(1125,9076770979996205916295),(1126,1071983718196240553),(1127,7010591510958125162646),(1128,210560637861920),(1129,3383655),(1130,8523224521153614774407),(1131,7932928714643804045462),(1132,1540278906014556182),(1133,136901412503606),(1134,29319919505397767626555414),(1135,136903425769556),(1136,1121512867863625752),(1137,136899399237656),(1138,136901613240344),(1139,1396185707164614694),(1140,4501460464282242752580),(1141,1031448573777617060),(1142,9076816018191502762162),(1143,972890232943870085),(1144,226505905651744),(1145,3579091736498885148704),(1146,4685909891720340357152),(1147,274854729019115366590001463342),(1148,10921215642752396894246),(1149,75264709041972518375981208),(1150,3449175),(1151,1724930340168548422),(1152,3449161),(1153,1035923583082487951),(1154,1040453574143418569),(1155,257520848090832965900962103304),(1156,3137847),(1157,38387896201690914952200230),(1158,1585336894333083680),(1159,3449129),(1160,7248453683),(1161,12618144956902162448454),(1162,108202919607636520111628361),(1163,6789194545579271790725),(1164,1441221703438303264),(1165,2150158272886700121074969509773318),(1166,1589840495638200382),(1167,76774980719648480066453646),(1168,1031427131354554537),(1169,1148538315999994054),(1170,27985092676),(1171,22079512644),(1172,3136306820637686005768),(1173,8523368657784785150088),(1174,10330505466592283009046),(1175,1121523314298650777),(1176,1396149973036507155),(1177,436900843049132040),(1178,22817710131),(1179,210562987049040),(1180,1481701871268839432),(1181,3121495),(1183,69823731201487537983512728),(1184,75262642858011976906588310),(1185,1261055728110739464),(1186,9187455947488468992152),(1187,125909249663172),(1188,7674624745369370738828),(1189,26297162157928486757777430),(1190,8523224525002509721750),(1191,125907236135081),(1192,153942432620552),(1193,1531279404348096585),(1194,31435650338658765257605152),(1196,99135643779503741924089881),(1197,549700692219197857197966205078),(1198,10330361346455935041553),(1199,9224371956933029675165),(1200,1148538865957093533),(1201,9076816018191838306482),(1202,65894390187793823386845316),(1203,9371909852130196578344),(1204,136354073288905),(1205,1026930678283542597),(1206,572010485298741280),(1207,8412616117598292582454),(1208,25703391314),(1209,175933739221024),(1210,210019539738718),(1211,2695449),(1212,180875367694404),(1213,136901480063140),(1214,154485544845344),(1215,756683907134595081),(1216,154487893917728),(1217,436893146467737608),(1218,140200014946457),(1219,74357461301979076122427542),(1220,136902620463176),(1221,2793753),(1222,154487088627780),(1223,75264155684704446714396840),(1224,1265559329550417942),(1225,6937193211099269804917620864696407),(1226,89464347903039054343880729),(1227,74357129233561402807320662),(1228,7674638264415596716168),(1229,3137895),(1230,1121523316177813670),(1231,136901480063109),(1232,8523409192380991725769),(1233,9150598491985956929693),(1234,14295670918),(1235,9076694401758298259591),(1236,4685972950911753486402),(1237,75264155698215245596508328),(1238,12617996332616565071891),(1239,7261694429063158140929909499682914),(1240,463918596079820822),(1241,136904701575352),(1242,1126004372998078621),(1243,1108012517093875847),(1244,186923755413509),(1245,124806919266468),(1246,1148548762367180966),(1247,1040457422433992870),(1248,8523224525002509566087),(1249,8191210148874247389329),(1250,12618036865013211799574),(1251,13208364209916567396390),(1252,8523251547150365401238),(1253,16644841598),(1254,9408654726442077364369),(1255,8301827554674377588872),(1256,13208332683068834390054),(1257,8781650092566125265041),(1258,6494006103054195196039),(1259,614079014797201315043537617053),(1260,116558702772359),(1261,767606847874518221259964350482),(1262,1108016365720871110),(1263,210015244632126),(1264,8523301086745796616327),(1265,136903627710648),(1266,4685909895568832315424),(1267,1396161518378606614),(1268,1116992223927386244),(1269,117110203654198),(1270,108202698242201285109932073),(1271,136354408882380),(1272,62870636594536924620849285),(1273,1396183508611162150),(1274,999917878961578119),(1275,252563344724350999821138575364),(1276,38387305910397901178683438),(1277,972888033719361671),(1278,3137817),(1279,3113067),(1280,9408965508355497582782),(1281,136353871487108),(1282,1720444884831576111),(1283,7932955736241568268438),(1284,14094708658021262041135),(1285,122408425186410819356295234),(1286,140204444541154),(1287,15385134053259932745778),(1288,13208337187768711176199),(1289,1261030437799796741),(1290,102762605831897403118108676),(1291,13134568226422474448964),(1292,968378385771675814),(1293,210015244607582),(1294,13208337187768912502791),(1295,99135754491495030974652441),(1296,115465402853049207104331808),(1297,108312969494662),(1298,1261048030589878297),(1299,1035950524204638342),(1300,1711567977705144396),(1301,89464348029139843910148101),(1302,10367538570177045381128),(1303,4686022487209387999264),(1304,14093884496543492988990),(1305,125907840303268),(1306,1603340298196131908),(1307,37887298265750795507885342006801834129),(1308,932341890627543180),(1309,119688342092277903713206338),(1310,855785096552431751),(1311,1711554781082427469),(1312,32947139744651717431099458),(1313,7969930301278451204229),(1314,222108462866487),(1315,1589788262325731336),(1316,1540298698834763798),(1317,981897982156128310),(1318,3579091736498884837398),(1319,1108012517094252719),(1320,74961075566961964667256977),(1321,5050929127631403058307235876880481),(1322,10331293683938851291161),(1323,62870636653085369849487496),(1324,125909249466541),(1325,25502253147),(1326,16711139435),(1327,131407009300676),(1328,1144034165945630846),(1329,9187451427393280720950),(1330,9076770979996205965513),(1331,31133566520765790011670601),(1332,7969930299079226695815),(1333,7969961828125110313095),(1334,68916741666347340694356100),(1335,129757876101284),(1336,1035947774888738918),(1337,4685936918815998386249),(1338,129757876101316),(1339,972891882211311749),(1340,9076770979996407218326),(1341,815243902067982376),(1342,9187455948035270967336),(1343,7859128219300793450536),(1344,959366237707616296),(1345,1121527164602982497),(1346,12654934865557425012774),(1347,1121531561575522488),(1349,1616862093402554430),(1350,7416419876731041906841),(1351,186923755413577),(1352,436899197472735254),(1353,186923352809557),(1354,74961370638302101593325584),(1355,12617964804669589348377),(1357,382843353869525014),(1358,229253879316548),(1359,9076798002144061571225),(1360,153938137653270),(1361,136903493345433),(1362,12655038445049581330454),(1363,131407009300644),(1364,9076870067985174880457),(1365,1148544913740783817),(1366,8523368657784919343254),(1368,8523368657784315347080),(1369,828755251309977736),(1370,103367843513969610435739721),(1371,9408879910273146044582),(1372,136905774579814),(1373,210015244501047),(1374,125909249400996),(1375,108504818881517118028062745),(1376,9076798003793396162695),(1377,999917878962151559),(1378,1121518367436087431),(1379,761199607497760904),(1380,125909249401001),(1381,69219342056134121580953732),(1382,981897982156013608),(1384,10330505461644010897425),(1385,38387195238940657773371433),(1386,1720444883154165815),(1387,564565947730744439868826386564),(1388,1008926177124515936),(1389,127008962543780),(1390,8302034751047790600349),(1391,1396185707164614678),(1392,38387453493361538668937248),(1393,85771570913305),(1394,7563957791726800871560),(1395,1148518522240155798),(1396,1031448574046150820),(1397,1108016365720846471),(1398,1040457421158785193),(1399,8523251547150365376681),(1400,999917878961954963),(1401,572017632325910560),(1402,981897982155882520),(1403,15237433991081979469849),(1404,102266461036706),(1405,2150187984958800258232302042628102),(1406,7969822190145161552008),(1407,125906363785385),(1408,238045945315336),(1409,119860593524892),(1410,99516003958808),(1411,116561924391109),(1412,616566079173800146065191190732),(1416,855785096552456327),(1417,136351724003460),(1418,1008906931979452512),(1419,1843380),(1421,1474686),(1422,616568496767130908497800528024),(1425,1121476580557750368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752651,get4 s2752651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272a0d2c7d90401 0x262c42f42258176 0x21a2308c3dd07f6 0x18443ea804905ae) (w 0xfd44eb80c9037a 0x1c4c3dd81bf080e 0x71c25a461181b6 0x3ec389814d038f)) (q (w 0x39c20780e70fe6 0x19bc32b85db07ba 0x3ee3f982dd124a 0x3c40a681c7152d) (w 0x5960a78164838f 0x19bc07d81c7152a 0xb7449285db0cae 0xf741fa87f30892))) (q (q (w 0x3ee40e84070f76 0x27a20e3ca85152d 0x5f411e861113c2 0x103e06d876b034a) (w 0x103c11b81a703d5 0x36c06487df0faa 0x6fc0688713029a 0x2c11280fb103a)) (q (w 0x2ee39a80bb1076 0x1ac207dc4950d61 0x21ec4a94225893a 0xf43ef440f87ba) (w 0x2be406481ed03ca 0x60c3b5892101b6 0x1256446886a8893 0x112439a46118c16)))) (q (q (q (w 0x2a205dc0bb104e 0x8740a140a980d6 0x11262d780ba843b 0x18e600580d10e3d) (w 0x1caa332c5ab103d 0x2ea3ecc72504be 0x112406887d90b92 0x73c26945c98c72)) (q (w 0x1f661b38ad68c73 0x86c3e280490379 0x111c0418a8d03d2 0x2ae23e2c29f0ade) (w 0x231c25e881711ea 0x5642a3835f05ae 0x51c2b7844707ba 0x11c0f581230e5a))) (q (q (w 0xbfc3ec832f0092 0x1f140ba818114da 0x156c2b785c101a2 0x172414f8083088e) (w 0x2ec005840707ea 0x1f1644789528b93 0x21fa3ecc5af0fd1 0x21de3f4886981e2)) (q (w 0x101c1fa84491639 0x2a5a43dc5c90176 0x228c410488f860a 0x231e3f587b30e16) (w 0x1ef43d88ab514c5 0x1c2444788169243 0x2ae44518714911f 0x2484447856d04be))))) (q (q (q (q (w 0xb741fd8649109e 0xfee2b7856d07ba 0x1eac38188770fe9 0x231c224844b07f6) (w 0xfd443d856d0ade 0x172405d800b080e 0x21de580865e87f7 0x1354269802b039d)) (q (w 0x161a43dc55b039f 0xfec0c1887b128a 0x172405d840707ea 0x12044b88aba87f7) (w 0x2c37e887b87ba 0x238c22485c90e12 0x210a2e4c5c90176 0x53404f488f8552))) (q (q (w 0x231e24088a387ba 0xc8415649218f62 0x203a156c1af13c2 0x51c0a486e50482) (w 0x32435380730b9e 0x21fc1ee872b01b6 0xfec005892101e2 0x2a21fdc5c90892)) (q (w 0xfec46d40a98476 0x2372407c00b0176 0x5342e749218616 0x19944abc3dd127b) (w 0x3c405d844907f6 0x238a05dc5c9101e 0x231c46d43fb90f6 0x17262c987a28893)))) (q (q (q (w 0x1e8c2e4825f0b65 0x2ec3c9800b0f1a 0x275e05d8b16901f 0x27862c3856d0f49) (w 0x1aa4067c0cf0e39 0x5642218afd01fa 0x54438e40fd8106 0x110e43f80e70246)) (q (w 0x1e8a462c8c507ed 0x3f43cc844313c2 0x2c3c688a90106 0x20e40783310176) (w 0x3c43d1887f0b65 0x1e64005878d01fb 0x2ec04186fb13ae 0x85c28b89f88107))) (q (q (w 0x1af4134859f0b32 0x192432885cd10e2 0xfe42c582a70ca6 0xa9c3a2800507ba) (w 0x1c4c00587bb01e2 0x20c14781bf051a 0x2ee041828f104e 0x20ec221c5ad1039)) (q (w 0x20c05d828f0ca3 0x3c41ee85ce8177 0x1c4c0a687bb0d7b 0x20c14781bf051a) (w 0x2b1a05dc0bb0016 0x1d160df86ef0f9e 0x64c3a281490235 0x1d162f185cd04d2)))))) (q (q (q (q (q (w 0x22d44d884c1105d 0x3c42d6883b0b16 0x47a407c7130306 0x203c40e487f92fa) (w 0x203e14787bb051e 0xf741fc87450ca5 0xa3c389818301e2 0x1d1415386508e8b)) (q (w 0xa3c3dd880f0fe6 0x1c4c07883dd127a 0x2c05d828f0f76 0x2ee0df8083051a) (w 0x13443145c98b92 0xa3407e86fa8e8b 0x2ec3c681bf0106 0x268a005c5c90016))) (q (q (w 0xba426b408388da 0x129411240bb8a36 0x89616e88c481fb 0x1cf2146c52309e5) (w 0x49c3ef45c9835a 0x22a60d686b4901f 0x2502462c5db0239 0x156c26a4941856a)) (q (w 0x268e54589c692fb 0x139a4d8c3dd14cd 0x2a7436244098812 0x143428c49c785ae) (w 0x4342b988a88a1b 0x5b40b781e49153 0x1b4c1a781ea93af 0xbfc146434f835a)))) (q (q (q (w 0x278600c8342851b 0x12b22e4c2890b91 0xeec03247c58f8a 0x5a60b4822280cb) (w 0x26724aec14b12b9 0x246a4f4c2ff0326 0x148c3a5491b858e 0x299e29784f294c7)) (q (w 0x1352536c0990401 0x13d2542c2ef0316 0xc645334045808a 0x2a2629186c094cf) (w 0x2986296852f14c1 0x2aa2546c2391331 0x64c1464a958a5e 0xace15982ba851b))) (q (q (w 0x80215dc30515a5 0x3fc0914a99949e 0x14408f4a9d8516 0x268621789a080a3) (w 0x293a072c29301c9 0xb2c3b24a4f8afa 0x196621586588ecb 0x27da4c3c57b130d)) (q (w 0xb2457d49f78592 0x195650d86549553 0x2a248ac4f91229 0xb740e140a982a6) (w 0x250e03389428387 0x22aa557c5af0f61 0x18c0904ab58896 0x123c07d4ac78292))))) (q (q (q (q (w 0xad44e1895a81f7 0x133626684e692b7 0x1bca4e1c3dd013d 0x154c4a54acf829a) (w 0x21fa0e3c0f1038e 0x9a243fc0610292 0x87448f4ad39212 0xd241c182f6843b)) (q (w 0x156c2b3827a8693 0xa0415185a295af 0x13d427985670a46 0x244c20682ff01ce) (w 0x12042be884f10e2 0x2bee086867695f3 0x5cc3b7852d1379 0x13fc3cd49bd82de))) (q (q (w 0x20fc08d4afd8ee2 0x5c40b7827c907f 0x2c2e1cd89f69603 0x1cf2586c4c111d5) (w 0x6b426c82890ec2 0x21c429187628e7b 0xbfc33684f3109e 0x1d8624088dd0966)) (q (w 0x148c279885d1325 0x1534424859d0546 0x213c2be848115f2 0xb44369484990e2) (w 0x8bc13f485d85aa 0x2be60d688489327 0xd44325828d0ec5 0x192e06586a886a3)))) (q (q (q (w 0x3c4427887106a1 0x4c16743518902 0xbd41788377001e 0xb24165840a85e3) (w 0x146077805085eb 0x244a478c48111e1 0x2b42164c2c90596 0x24c05542cb8292)) (q (w 0xe0c1d1800e95a3 0x2c3e14989b28747 0x257258bc3e90809 0x18c3f9495d8bc6) (w 0x64c44240638dde 0x1b62442c27904f6 0x24e41a24b198776 0x99c2a884cc9273))) (q (q (w 0x71e0e385551296 0x71a133c3c306b9 0x71e0cc830501e2 0x71a266c37705a5) (w 0x8b416141c789fa 0x252a58ec2a51297 0xa8c48e494b8552 0x8e4100491d8962)) (q (w 0x2c7e42a873e8473 0x1660bb80590d75 0x21c442787170965 0x103401b8aa88d77) (w 0x3cc07a40378816 0x141c48a882a81e7 0x17ec10b884681eb 0x102e07a891513a2))))))) (q (q (q (q (q (q (w 0x2bea206c0cd0ced 0x5cc4754717820e 0xc14326482b82da 0x211e1f489608c9b) (w 0x23ae1af803f06a9 0x224b0c10d0501 0x1a1a57dc3c30796 0xf944d6468780ba)) (q (w 0xc1443081b8935b 0x229e4cd88a68373 0x6e24b0c1b512c1 0x18124cdc84f11a6) (w 0x23ca119c2330b76 0x3c42e2460587c6 0x7545528a488b8b 0x1b3a524c48101e2))) (q (q (w 0xa9c3b946cf829e 0xc7427a4aa58f16 0x297652e88329643 0x277251ac2dd1469) (w 0x4442134b258a5e 0xa8c088827a884f 0x15fc283850b0b3e 0x1ffc4388630964f)) (q (w 0x1414143838f164e 0xe3e40688330496 0x1e7a000c3e10001 0xe3e3db8a5d071e) (w 0x185a318c2910e39 0x269c1954617832a 0x13d413e852f082e 0x67c4d14a5d89e2)))) (q (q (q (w 0x1240db42ab8556 0x26d24d1c4f109de 0xaf22afc5590abe 0x5cc2b542bd844e) (w 0x124140417182e2 0x10bc18b841a964f 0x1ba41694b298922 0xc5c594801d15e2)) (q (w 0x12442bf842f0782 0xb3c4b2889c8783 0x10bc00780130012 0x2ca62b2841a8923) (w 0xff2523c067148d 0x19e42f181210036 0x211a595c66f111a 0x42c167484788d6))) (q (q (w 0x2842594b2d8226 0x2bdc2ec866d023e 0x20fc3ed40a181e2 0x28423f836515ef) (w 0x2a44161822f0c06 0x172c08d40a181e2 0x3c4050861d165f 0xf5411f80b28143)) (q (w 0x4840188a149663 0x277250ac9b90236 0x1fc3c949dd8ade 0x6c3b24b338dae) (w 0x4841fe83f90062 0x8bc321401b8236 0xb44169841a8c87 0x298e53186e6966b))))) (q (q (q (q (w 0x82c4e284550815 0xe54425884f11a6 0x47c49c85db0bb2 0x13e425e84d9109a) (w 0xa1c2c34455860a 0x112c2b98795109b 0x36420383310952 0x2cde2d787f89273)) (q (w 0x8f415a49399272 0xe0c29d4b3983c6 0x943be438386ce 0x1dc457e85f88a77) (w 0x17e63ca896b0f26 0x2cee0b7817309e9 0x13c242ac29110a9 0x21543544b3d8a7a))) (q (q (w 0x44003800d0ed6 0x3435a46f78dee 0x122235ac17302de 0x21561ba813d827a) (w 0x2cfe0b9816d09a5 0x16a21e4c46d0791 0x50c2bb83ab075a 0x68418484e8875b)) (q (w 0x16a61f083f889d3 0xcb25a0c5ab0ced 0x118432c4b43873e 0x7e2230c46306e2) (w 0x138a0b9c17302da 0x2b9a01cc4e50072 0x52444c41f98222 0x22662bd8b2089cb)))) (q (q (q (w 0x256a4afc55912bd 0x15bc1114b218222 0x250c4c58952968b 0x10fc0eb4b4787ba) (w 0x15342a5822483af 0x2d262b2874a844b 0x19ea112c2250b31 0x7225a5c0c501aa)) (q (w 0x1baa0e4c4bd0f72 0x1fc41fb47b98632 0x6e23f8c88d1096 0x234c31a8a970d0e) (w 0x12f433e8685109e 0x37c39b41b9860a 0x174029899a8c6b 0x235603588d49337))) (q (q (w 0x1e9431ac6351009 0x2d3e2b7865c969b 0x2c925a8c71704f9 0x71c3fa4b538646) (w 0x11fc1d988dc96ab 0x1ea603387a896af 0x1c52022c0450445 0x12343df4b598202)) (q (w 0x2d6e21b8674891b 0x277244ec31d1139 0x16d62608ab90b6a 0x180255cc22d04fd) (w 0x2d7e4a58b5d9416 0x2d861b3837108e9 0x53c0a68b330df5 0x259418b80089667)))))) (q (q (q (q (q (w 0xe841c282b092cb 0x291c25943a188b6 0x291e54584f68967 0x291a342c8910d09) (w 0x1a442e6819913e6 0x2604563469189ee 0x10dc58749818776 0x43c0848b3493e7)) (q (w 0x1a2c3064a478a06 0x44414a460d8b9a 0x2afc2734a8b8202 0x109a273c4bd09fa) (w 0x9cc32444278afe 0x1d7e194875e84e7 0xc743c9896b12b1 0x1b1a55fc79b05fe))) (q (q (w 0x18362cf86cb0c1a 0x265e23c8481132d 0x21aa0edc48103b5 0x2d4a59ac9431316) (w 0x146c53a4b538af6 0x12d25b2c2f116c7 0x257c212483f907e 0x248c560832c92bf)) (q (w 0x2b0608486a8865b 0x2d9e088857f0849 0x2da602e80530b6d 0xf7424080850959) (w 0x2dae08087be810b 0x2d0c0238093027d 0x12de25b87989687 0x1c72050c14d0141)))) (q (q (q (w 0x21143ca8b6d88d6 0x10dc5b54b6f8902 0x15c45b54b718ae2 0x10ac1f3841a96d7) (w 0x2b543c64b738ae2 0x2dd62b685730f4a 0x178c512ca250ee1 0x1e4c0a684b50cf2)) (q (w 0x1a641c0859896ef 0x266c2de854b097a 0xd5c19f805300ba 0x19c4480866f10ae) (w 0x12d4336884f10c2 0x61416a454b829a 0x134426b8b11020e 0x253c2a182b51282))) (q (q (w 0x1c042a584f90f36 0x1e3439f878f0f3a 0x10045bb81bf0f26 0x12a408b84070896) (w 0xec43d184b70b0a 0x100457c85b28803 0x12d4336878d16ee 0x1e8c25b814d0762)) (q (w 0xcc443588788803 0x12d4337888d0802 0x100625b814d0762 0xa8c05180910289) (w 0x8c4030845f01ce 0x1b5c1588b6f1002 0x16ac1ea83c30f4a 0x19e42e886230742))))) (q (q (q (q (w 0x22ac3b8866d109e 0x12d41c2878d0802 0x1e8c25b814d0762 0xe940988b608123) (w 0x51405381408147 0x28c15883d908be 0x1e9424088430546 0xe8449680e70b56)) (q (w 0x19e42f184a9070a 0xec425a866d10e2 0x1e4c3d184b7029a 0x1dc445587a28147) (w 0x1e3420080910146 0x2a8c04287948123 0x24437d85ab0f4a 0x1e8c25b83b10f1a))) (q (q (w 0x120449b8ad4810b 0x28e1ee89708123 0x12dc1d880910b65 0x11c2042c0850f46) (w 0xe141b8839f16e6 0x39c08d86fa8123 0x15c42c287bf16d6 0x29e25a86790bc6)) (q (w 0x39c5b88b2f0df5 0x17e2098c4b50ce2 0x29454180bf03d6 0x151c0a9813f1686) (w 0x29c33889010a7e 0x109422f83d908e6 0x4c420f84370df6 0x11741d88b6d096a)))) (q (q (q (w 0x12dc25480910562 0x1e8c2b883850742 0x1bea052c0850f2e 0x9aa053c14d16e2) (w 0x222413289a90aaa 0x20fa1d2c58b054e 0x2dc437d80e70762 0x29c05284330f7e)) (q (w 0x1e5c04882b10ae2 0x1e8c25b84a9010a 0xac2042c3850742 0xac2048c49b0942) (w 0x29639f896504ce 0x1efa038c07900e1 0x227c56040798222 0x2c82133c479083a))) (q (q (w 0xecc25643a182a6 0x1d44f843d98906 0x117e48d83f68803 0x9f2238c3291559) (w 0x42e2bf82530216 0x149441e86dd0c79 0xfd406c44738902 0x1e6423c86f4895b)) (q (w 0x289225bc4ad0df6 0x21c455d878d1156 0x12dc33c866d0bc6 0x16bc3cc814d0f26) (w 0x12de23c84ad0df6 0xb9c202846f0e39 0x192a25bc4b707ce 0x12dc048454781ba)))))))) (q (q (q (q (q (q (q (w 0x151e2a3871c896f 0x11c61f3810f08e1 0x12de25b8ac50a8d 0x1c722a3c10f1581) (w 0x56c25c454b82a6 0x1b9c10c88ae82b7 0x1e8a10cc58b0b42 0x28ec25844b7896e)) (q (w 0x12dc21587a28ba3 0x2be04980ae896f 0x10022fcc15f0971 0x16ca200c24102a6) (w 0xbda325c7a3096e 0x1c0a013c0270716 0x1b763c9872501a2 0x78427a834b15b5))) (q (q (w 0x7862b784c103be 0x122a35dc4810d75 0x102a141c1ad0506 0x2874239440b89b2) (w 0x20f420882e107c6 0x23f4345820b099e 0x120436286c71096 0x13e40168305097a)) (q (w 0x11cc17089e08917 0x1044105803507c6 0x13e44e8883d122a 0x212c24083050916) (w 0x1a2c48088fd0d8a 0x10f201ac4bd0d8e 0x10f6362888d10d6 0x136421e80f50069)))) (q (q (q (w 0x3d6363868b0dfe 0x10f603e82931565 0x22b2239c1111299 0x23b2245c57d0642) (w 0x89c14043f187e2 0x89e2be81b30e72 0x134c1c48a950025 0x272412c81cf09aa)) (q (w 0x165414d80cd016e 0x13042be80b90ad6 0x296410040b98496 0x2e400884c10366) (w 0x80412c8abc8dcf 0x92c05b822704fa 0x130437380b90022 0x2a140e740b98afa))) (q (q (w 0x5bc0da82d10316 0x13042be84f109de 0x122c16746e78172 0x62426a802b039e) (w 0x297a015c0b90982 0x15ac1f9836b05ee 0x1b0c02382810536 0x13042be848b036a)) (q (w 0xfce37380b90496 0x13041f982cf14bd 0xac10086e70172 0xfcc0c58aa687e7) (w 0xcaa1f9c6e70982 0x1b0c02382d1150a 0xfcc0d98539044e 0x1b9c05c824b0982))))) (q (q (q (q (w 0x89c0b68aa6844f 0x1ad2113c4c10dce 0x251c00743f39056 0xa6c2b583e905e2) (w 0x13b419580470502 0x293c52c82010496 0x15f411383f30982 0x21bc167432b8a5e)) (q (w 0x288c52f448b89aa 0xcac27a81b50916 0x89c1f980b90982 0x62c245432b8afa) (w 0x13c427781b505a2 0x89c1f980b90982 0xbb452f41b58afa 0x130411381b50656))) (q (q (w 0x134429e84ee836b 0x122c0c58a2305a2 0x89e2be84c10172 0x89c0b78b3d167d) (w 0x22b2113c57d0982 0x22195c57d0652 0x297c16782f30a5e 0x6cc015820112c6)) (q (w 0x15f427a84ef1676 0xcac11380b90496 0x2a620d9c4c1036a 0x1354179800912c6) (w 0x15f401582d10316 0xcac11380b90496 0x6d40d983230982 0x5b40b98aca8057)))) (q (q (q (w 0x6cc18e802b000e 0x13040da832b044e 0x2e62be89608057 0x2702081c1031381) (w 0xbc426841b38226 0xe341c58a74836b 0xfce1ef8458844f 0x129a22cc2511185)) (q (w 0x73a245c36706d6 0x1032276c4c10306 0x103640287a501c2 0x14e63e6820d0bf9) (w 0x5660ac84451539 0xf7407885a504d1 0x1b0e11081b68b4b 0x16d2373c57116b5))) (q (q (w 0x124c21345b589b2 0x1ce6217889c884f 0x291a1d6c4a50759 0x13f4326483d8af6) (w 0x14a628385288c9b 0x1242425c15312b5 0xe241c1437786ee 0xe261b387b88707)) (q (w 0x1ea2248c30116ad 0xb743f847a989fa 0xbd617a87188f73 0x190a38cc23110fd) (w 0x52c4c041ef83de 0x15f62be8a5c8c87 0x22ba3f8c0671335 0x286c10c41ef83de)))))) (q (q (q (q (q (w 0x21be1748b628433 0x1524278821b1345 0x2bb40c1863890ff 0xba41bb46398982) (w 0xdde39c8b531342 0x1ce62b8828f150d 0x1b1442b858b1451 0x28ec5b48120913b)) (q (w 0x14c07c85be915b 0x293207cc12100ba 0x1352476c14d01e2 0xc9c592491585de) (w 0x15bc2608947001e 0x60c1a4887e926f 0x13042bd84ef0316 0x26ca1a4ca7514de))) (q (q (w 0x16c462487f851e 0x231655489f70f0e 0x2a5c32b8787115d 0x6540cc8197118a) (w 0x7ec1348487090a 0x65e07883dd054e 0x472462c5e310bd 0x91c30b405b80b6)) (q (w 0x25361328269023b 0x256e12e8005054e 0x2b5c4678ac90401 0x254a467c27b04a2) (w 0x25e4326496187ba 0x11a4233497187ba 0xd3c2be44678256 0x19e435d434f835a)))) (q (q (q (w 0x2cc22bec5d90bc6 0x185432946bb811a 0x8c428f46158e22 0x10945b380448a3f) (w 0x25e61f6857b0936 0xfe41ef83e11235 0x92c46b498187fa 0x266e19b88c891af)) (q (w 0x9440385af1021 0x276a4d0c4c50f2e 0xf841b281630bae 0x173a0b1c55507be) (w 0x5341b283f90c2a 0x175e23d847f07ba 0x19bc25884811635 0x2c6a30ac14d111a))) (q (q (w 0x12d433787870b16 0x53430a83f706f6 0x18563ca879707ba 0x1e524e4c94b1635) (w 0x12c24edc79710d6 0x276c446866f0bae 0x1e3c3cf87950c2a 0x27222ebc797029a)) (q (w 0xe5450a4615829a 0x272644884b1096a 0x1874310888d0b96 0x180c30a89db8c36) (w 0xd8a30ac14d0f3e 0x131c1ba81d300c2 0x296c1de83810992 0x12d41ca8a3f06ca))))) (q (q (q (q (w 0x223434d86470962 0x1874487861b10ae 0x1e520e9c6211122 0xe3429043638c96) (w 0x120444742098412 0xe361908a688703 0x12d2264c3f50bad 0x145c0ff45d7829a)) (q (w 0x148c2c5888883ff 0x12042c949e18f4a 0x1e342d587a503f6 0x27c624081fa8b27) (w 0x214c42788d904c9 0x8e611f823884cb 0x290a46cca8b083d 0x54407249f780f6))) (q (q (w 0x1bd637a86fa81cb 0x1c74364889101ca 0x151c20f84790b42 0x1e643d2858b054e) (w 0x1aa41f785710b5e 0x151c20f40e5863e 0x1aa41f780e50946 0x1bd2072c571063e)) (q (w 0x22843648891053e 0x16ac3d2858b04ce 0x15c42d7879901ca 0xfb4048841a81cb) (w 0x15c437488c115f6 0xa7e23c8a2e84cf 0x16bc3cc82a70b16 0x1bd62b88a9f0b43)))) (q (q (q (w 0x19b42e688710749 0x29da1d2c6790cde 0x22e41d285d70762 0x107c07386f50df6) (w 0x1e5415385710f1e 0x1e742d78799096e 0x1ec13385a1063a 0x2bec4fb45a181ca)) (q (w 0x126c05346f58012 0x1bd41f685a1014f 0x16bc3cc8267062e 0x3962d980e500f6) (w 0xec41dd84010dad 0x11e420f871d0262 0x1e942c582a7145e 0x3943c985710b56))) (q (q (w 0x16bc3cc80a707da 0x151c14f87be8263 0x29c2b8858b054e 0x4c42d985af0f32) (w 0x1b5c2328620814f 0x53411582410586 0x16bc3cc82930df6 0x61400f81e68263)) (q (w 0x173429c826884cf 0x99c35f8193037a 0xc12e85150b32 0x2c1c26b41bd802e) (w 0x6143c7879f037a 0x4c42c582930df6 0xa9c25b85710b0e 0x135a098c0e50f26))))))) (q (q (q (q (q (q (w 0x614098851b05e6 0x22bc4d482aa8263 0x22e45178483037b 0x1e7c14986fb029a) (w 0x1e64153858b0f1e 0x3943c984f90b5e 0x10060a688bc84cf 0x99c37d83b70622)) (q (w 0x4c43cd85870526 0x1e542b887930f3a 0x16bc3cc80e5096e 0x14bc5a489968263) (w 0x15c42d787990646 0x194c2f180f88647 0xf6c4f989530df6 0x119607287930f1e))) (q (q (w 0x39c0808a9b0df5 0x1e6c4b58465083e 0x1e7c1b280e50ae2 0xbcc53a44658f1e) (w 0x241bc84650a36 0x28bc23c84830646 0x12dc3ca80a71172 0x16bc3cc858b054e)) (q (w 0x33c37d41318262 0x16bc3cc8131029a 0xa2445b40cf8b66 0x1e32067c0cf0f1a) (w 0x184a072c0e51156 0x3c1bc82671482 0x1e741ed82d3064a 0x107c1d3841d0906)))) (q (q (q (w 0x151c51788b90a06 0x16ac3d2858b054e 0x1e7c39f864b0f2a 0x39406785710f1e) (w 0x534455878d014e 0x1e6445b82930df6 0x2aec2d940a78b5e 0x11e4258866d10e2)) (q (w 0xa4c37d814d014e 0x1e342d78799116e 0xf6c1fc40a79156 0x53437d81010842) (w 0x1b2444688910962 0x12dc55d87950d8a 0x16bc3cc84a30f4a 0x27a067c4790ae2))) (q (q (w 0x534088842107b6 0x16bc3cc87a70df6 0x33c3c684790ae2 0x128c3d284b70f2a) (w 0x1e741b68a14819f 0xde428c84c5157e 0x252c2dd86970122 0x178c44688711202)) (q (w 0x19bc33686710c46 0x53425888590cf2 0x16bc3cc879f0df6 0x33c23c80a70ee2) (w 0x1e9425b87950b16 0xf7c04f40e58946 0x2a3a098caf31352 0xc8e3378267911a))))) (q (q (q (q (w 0xfe21d3c31f0185 0x2441ec837902c6 0x1b242e6888d1122 0x1e3455d86cb0d8a) (w 0x1e3c3cf87930f4e 0x11e420385af0f32 0x128c3d284b70f2a 0x18c2048c0e5022e)) (q (w 0x39404889e3074e 0x1aa2048c73f019e 0x1c418f896511de 0x107c20e87bf07de) (w 0x2442b881010e7e 0x15c412e88fa80e3 0x292067c071014e 0x2bc435482eb00f2))) (q (q (w 0x2442b880cf0f1a 0x29203cc34b063e 0xa54596802305d6 0x106c20e858707da) (w 0x29c2b8873f00f2 0x2ea03cc0710122 0x2362067c3cb10da 0x29c2b884d50aca)) (q (w 0x2a2c3df40e58122 0x33c0728021014a 0xa54578801d0d52 0x1e4048857113c6) (w 0x257200ec071014e 0x1b5c3df867901ce 0xf2c1ea89650bae 0x1cfc1af835b0762)))) (q (q (q (w 0x1e404887710ae2 0x1bec2d78799014e 0x2d7c2d9407980e2 0x188433c84b1014b) (w 0x176c2f085e30622 0x5343c7879f023e 0x33e2d7879906c6 0x8c40e98b5f0261)) (q (w 0x1e741bc87a50dae 0xc744b285ab00ee 0x10743df83ef05a6 0x27d406780e7083e) (w 0x1e6c30a8079009a 0x1e7c39f8363003a 0x2443b885710f1e 0x1c437d814d014e))) (q (q (w 0x2d7a00ec5af0f32 0xcfc55d83b70956 0x188c43886330f4a 0x194c324864f0b56) (w 0x1e6c57e896b12a6 0x29c3b8878f0f3e 0x16bc3cc801d0f26 0x81c1c580aa80e3)) (q (w 0xc1928043001e 0xec436b80c302ba 0xd0c19f8065009a 0x10e17f87710e7e) (w 0x1e742d589e11505 0x21c4319804309fa 0x1dc41fb86490c9e 0x1e6400e8793014e)))))) (q (q (q (q (q (w 0x161c31887bf0b5e 0xf6c20e82ff00e2 0x1e540488571083e 0xa41034043895a) (w 0x1c402182d709aa 0x159417f858711ca 0x15c420f841d07b6 0x12b43ca8091014e)) (q (w 0xa637d81010df6 0x19bc25885830149 0x534329888d0c46 0x16bc3cc878f0f3e) (w 0x1dc400e87930052 0x107c1ed83f9014e 0x192c3ca85871516 0x762b880a70122))) (q (q (w 0x1e62014c8f50b65 0x10e03385af0bee 0xe7c1e68b170561 0xd7c1ad86d7010a) (w 0x13243ca804d00c2 0x1c62d78799003a 0x1e63c689f10b65 0x22ac00e85930f2d)) (q (w 0x14a41248a0e810b 0xaa4075866f0736 0x28bc52684b111e6 0x12042c5814d0d82) (w 0x296452894a8123 0x164c12e879f0121 0xe02053c5af0f32 0x16da055c94b114a)))) (q (q (q (w 0x144061c5fd1426 0xf9405588af0afa 0x120442d80a707c6 0x5343c7879f0b16) (w 0x7404287710f2e 0x33e2d985af0f32 0x13f448383b7115d 0x244c1f18481029a)) (q (w 0x12040a6893281cb 0x742d587a50f2e 0x1c20aec5af0f32 0x574033879305da) (w 0x13243ca80cf0f36 0x16bc3cc80850ee2 0x36437d4071803a 0x16ca042c3f500e2))) (q (q (w 0xfdc324887115aa 0x214063835a819f 0x743cb85af0f32 0x162c2408186818f) (w 0x31c59985ab0f4a 0x1e5c47285af0f32 0x31e0388793003a 0x2143ca83dd019d)) (q (w 0x16bc3cc80c705ae 0x1c4472801d0f2e 0x1e9412f80d8810b 0x1e5c2d787990b56) (w 0x1c447286fb003a 0x28c06c4085810a 0x16bc3cc858716ea 0x1e5c04280710df6))))) (q (q (q (q (w 0x28c32a401d803a 0x12042dc8301060a 0x16bc3cc87930b16 0x10dc3cb843f0f2a) (w 0x2162d98071803a 0x162c2408a890e95 0x5343cb8a0d0f4a 0x28e2d787990df6)) (q (w 0x12c4336887114c5 0x31e2d78799029a 0x9ac067c66f0b05 0x8f40f186a882bb) (w 0xa240d689410216 0xd920b1c73f0222 0x178c188818781f2 0x1e3444486cb0d8a))) (q (q (w 0x1e640a6878f0f3e 0x2d7a0e9c58b0b5e 0x1d9c2cf86cb0c46 0x19c2f883b71416) (w 0xcac0b1877115fa 0xb743a5852303a6 0x5343c7879f098a 0x11f4241858b0f2a)) (q (w 0x1bec00e842b018e 0x2272103c5af0f32 0x1d9c2cf42498d32 0x1e3c3cf8a0b0492) (w 0xbae2d787990b16 0x19c44bc89010681 0xedc16c85830562 0x1e542d7879906f2)))) (q (q (q (w 0x19c175801d0856 0x1bec063814d0ee2 0x16bc3cc8a830a46 0xac6103879b16a6) (w 0x224449885831159 0x1b2c36485cd0bc6 0x1e7c3c682a71112 0x1e642c5814d0f1e)) (q (w 0x58c158431f8b5e 0x2a0c291831f0656 0x1bec06385af0f32 0x1e4c3d282070f36) (w 0x1f02051ca0d0146 0x104417081e5066a 0x1b5c47e82f50482 0x19f41dd86c70c7a))) (q (q (w 0x1d844218a9110b6 0x12442c5848115f2 0x2bbc07387a50546 0xa240d685c90b56) (w 0x1e643c7879f0e7e 0x241a063c7970b5e 0x58e45783b30602 0x29c055885b07c6)) (q (w 0x1e3c3cf858b0902 0x19c2d78799029a 0x31c3b88afd0b66 0x16bc3cc86fb029a) (w 0x1e5c03c87970f36 0x29e2d787990df6 0x16bc3cc814d145d 0x281416140c78b16))))))))) (q (q (q (q (q (q (q (q (w 0x188c18888af10e2 0x1e7c33c866f0cda 0x7421587950f1e 0x44456b42078b16) (w 0x1e42158c2a70f1a 0x23405982f5809a 0x8342a582390402 0xec41dd88af0dae)) (q (w 0x81c4da85d70b06 0x31c38e848308fa 0x1e3c3cf873f0562 0x159c2d78799029a) (w 0x1e9400e842b0f2a 0x1584260879b0b56 0x178431089188563 0x1e340e980f90426))) (q (q (w 0x16bc3cc814d0f1e 0x4445298b6683a7 0x160c1b288af03a6 0x11e4241847d040e) (w 0x161415882a3018e 0x1e640a6878f0f3e 0x1e542b285670b5e 0x16ac3d2801d0856)) (q (w 0x1e544b584c10f36 0x12ec26080a70856 0x1e4c00e80a30ace 0x1bb2051c0850df6) (w 0x158c2318b6706e2 0x254c4d48272814f 0x15aa063c58b02ba 0xabc05380c707b6)))) (q (q (q (w 0x44413d827d0546 0xc4406740a78b36 0x29c0e988ae818f 0x11e4241847d06ca) (w 0xfd422580c70262 0x1e4c00e878f0f3e 0x1e6404286fb029a 0x1e74261879b0b5e)) (q (w 0xa8c44240a78146 0x120401a878d1086 0x1e5425b879713e2 0x1e643c7879f014e) (w 0x21437d87930b5e 0x16143cd80a30f3a 0xc0c4aa40a7803a 0x266c3c840cf8766))) (q (q (w 0x18b4469840a82bb 0x5e41f281b883a7 0xd0c343805316d2 0x1e7c31e81d30c9a) (w 0x13e406784bd0f1e 0x14e2d78799029a 0x5e61db85170319 0x14a0c6c47b0c09)) (q (w 0x33c0bc83650bd2 0x13e425e878f0f3e 0x16bc3cc814d031a 0xd5c3f8866c80a7) (w 0x12441d984b101e2 0x6e627c84bd08fe 0x74e32d868d0815 0x74c4308b6908a9))))) (q (q (q (q (w 0x6e41b2863d0e22 0x63402982db05c2 0x1e640a6878f0f3e 0x249433741d38b5e) (w 0x16ca139c5d7040f 0x5ac25840a7814e 0x2234319866f12b2 0x2a6c07383fd0c9e)) (q (w 0x16144d7416b829a 0x133c28a81750a92 0x193c4698683142e 0x1dc412083fd0c92) (w 0xec41dd86d702d6 0x10ac3ca896b04e6 0x1e6404286fb003a 0x1e6c27c84bd0b5e))) (q (q (w 0x15a4051879d0f26 0xd410c40a7814e 0x63402980358902 0x5343c7879f0372) (w 0x1e6425e84f902f2 0x1e6c04286fb0b5e 0x29c3cb87010f26 0x74a029c0a30f3a)) (q (w 0x1e7c0dc818d006a 0x21437d814d0f1e 0x1e5c38085af0f32 0xb6c051879d014e) (w 0xd63c9879b00a6 0x392021c5d90085 0x241c1d98043109e 0x1dc403384fd0156)))) (q (q (q (w 0x1bec0a6878f0f3e 0x10e2d787990902 0x1e6439f891d119d 0x14e144858b0b5e) (w 0x61436b8241122d 0x41c46e86a90776 0x120402980e7021a 0x10c14485af0f32)) (q (w 0x1e942c581d50f1a 0x5343c987010b56 0x16bc3cc80850df6 0x10e01a80a30f3a) (w 0x8f41c187d703d9 0x155c4a0817f129e 0x26a2029c2890222 0xa9c45c83a50b06))) (q (q (w 0xedc16c8928814f 0x3a44d485fd16d2 0x28bc18f8527014e 0x14c3c682a71172) (w 0x1e7c39f87a50b16 0x1bec0a687930f1e 0x1e742d78799010a 0x10ac3ca80350146)) (q (w 0x16ac00e80430f2e 0x11f44d482ea80a7 0xedc2d587a50262 0x1dc403384fd06ae) (w 0x5343c9878f00a6 0x16bc3cc80850df6 0xd426280a30f3a 0x10c3cb842b0f2a)))))) (q (q (q (q (q (w 0x22344c04035803a 0x29e2eb866f00a7 0x29c0a6833302b9 0x10ac3ca83030612) (w 0x1e7c2d78799003a 0x1e740218797006a 0x1e4c04286fb0146 0x1c40ea86fa806b)) (q (w 0x1e943ce87970b16 0x15b42b785710f1a 0x16bc3cc80350ae6 0x1e3443487a4806b) (w 0x16bc3cc85730ada 0x10cc3cb833110f2 0x7401a84470df6 0x16e426d8af28087))) (q (q (w 0x2c0a685b30902 0x111c37d84c90ee2 0xcc443c85af0f32 0x7401a84330f2e) (w 0xf7401440718f3e 0x10cc3cb833110f2 0xd422386fb029a 0xa62d78799003a)) (q (w 0x1e6422380790df5 0xd421987970b5e 0x12045794079803a 0x148c13c85a70f4a) (w 0x6b436988cd0ace 0xa417f80790512 0x1dc402180710f3a 0x1e5c37d84c9029a)))) (q (q (q (w 0xcc4219844710f2 0x16bc3cc801d006a 0xa60468948803b 0xd1a00ec01d0f45) (w 0xeac121403580ba 0x1762ca82a08087 0x2ba2038c4c114b1 0x37c00e40799376)) (q (w 0x28e2d78826810b 0xda053c9cd0439 0x14b42da403790ca 0x5764d4852881cb) (w 0x119a0b5c4811385 0x17344f34179891e 0x6e618d835482ff 0x9da0e9c31d0dd1))) (q (q (w 0x14820eac03d0076 0xa3c00e421983e6 0x1ec2121c9b3043b 0x13042d7853d0e96) (w 0x13043a58aae84e7 0x45c12c82948543 0xa8429e84d311ca 0xa8612189b30982)) (q (w 0x134c158c1830039 0x1304557874b0a7a 0xb8607287bc85b7 0x292c5b182d70f21) (w 0x2964100824d12c6 0x19c0a6852f0a62 0x10ac37e87ab0f5a 0x1d0c2b784370866))))) (q (q (q (q (w 0x1304557874b0542 0xb6e00e82db0ee6 0x9cc31f89c709a1 0x2abc3a5852311b6) (w 0x1ebc3d683dd0982 0x1204360427385b6 0x1bf40a68a0d0f7a 0x148c1508273087e)) (q (w 0x1ebc2608aaf0e96 0x162c170427385b6 0xfc4009427384e6 0xb6e06c87048543) (w 0x1cf2015c02b0039 0x10cc55842e19152 0x9ce015827285d7 0x1d5a179c2f30011))) (q (q (w 0xb82180c59508ba 0x9dc2b386d3082e 0x6b4144856f04f2 0x24e43f242799156) (w 0x1eb400587ae85c3 0xc0e3db812d086e 0x92c143810d1381 0xd06012801c863f)) (q (w 0xd3a1a5c5651129 0xd3e0d684f10a82 0x744cf8b150f61 0x32439543638f62) (w 0x27044cf838b8d4e 0x741b1824b050e 0xb843fb43638f62 0x11b4234800885c3)))) (q (q (q (w 0xe960848694873f 0x1f121b1c5af06c5 0x83a1d3c3dd0902 0x28ec02a86330c4a) (w 0x1f14166864f0906 0xb7427f81ff07ee 0x1bf2107c3a70b16 0xb363d786e7004a)) (q (w 0xf961ee83ab803a 0x7416684810ca9 0x83c32483b310e2 0x13642c583e507ee) (w 0xb741b187b7000a 0x236c13987b30f5a 0x2463db8090859b 0xf9637e88e50da1))) (q (q (w 0xeac2d587bd0122 0xb3413987b306c6 0x2ac42d81628123 0x53446d84ff0902) (w 0xeac1f183e500ce 0x1ecc3db800506c6 0x2442a682cd04e6 0xe9c19a85b88123)) (q (w 0x1b9c33a87af0606 0x236c09687ad003a 0x1ecc1b1856f0dfa 0x2ae048877304e6) (w 0x150446a8b191191 0x1a540d7832909e6 0xb7438f80db0192 0x740a6887d0f5a))))))) (q (q (q (q (q (q (w 0x1ecc04887730156 0x112a0b1c36304e6 0x744d9816313d6 0x2ac08b83310952) (w 0x32c38f40ab86c6 0x1dcc10e80aa82c7 0xf2c52540918122 0xec1d240ab8786)) (q (w 0xfbc4db8694859b 0x74c16684210aca 0x15bc24d80ab1256 0x1eac3d78433063a) (w 0x77c49542cd8122 0xfb402288990156 0x107420d85870aca 0x1ebc219831d059a))) (q (q (w 0xb3604887ab0ade 0x16e452582e70f59 0xd7c1ae82ff0632 0x21c443286548607) (w 0xf741fb8649109e 0x1b0a19ac4810b16 0x299c1d781df007a 0x19741738a4b0a5e)) (q (w 0xd5416b83350f5a 0x2ac181856f09b2 0x1eac16685ab0f7a 0xb421d2c3630122) (w 0x16e43d6801f02c6 0xc0c1d282ff007e 0xb342d587bd0e86 0x2443d580ab06c6)))) (q (q (q (w 0x3ac0778b0a807f 0x53452682e515e6 0x1bf41ee85b9066a 0x1eac21d84470f5a) (w 0x21c401b41638902 0xec4045866d109e 0xcd417f82e30dd6 0x1edc3d683dd0b72)) (q (w 0xde24087ab0f66 0x6bc1ae853f09e5 0x34c190829500e6 0x374065837301be) (w 0x1eac2b7865d0e86 0xdac01b808b8e3e 0x1ef40b1803f08a6 0x9cc3d984d90b56))) (q (q (w 0xfe16683630122 0x2443d5843b0115 0x6dc10c85488117 0xc0c01e81df0bba) (w 0x129c055852f14ce 0x16ac3de848b0116 0x9cc2b7865d0876 0x2443d583630952)) (q (w 0x22e01f82cd080e 0x9cc2d58389094d 0x236a069c3630952 0x136405580d302c6) (w 0x2443d582730f66 0xfc166840706c6 0x12743de40ab8116 0x9cc3d984d902c6))))) (q (q (q (q (w 0xfc16683630122 0xdc3de403f8156 0x114c1b5803f0b56 0x244166808b0156) (w 0xde1b1827309b2 0xdc1b184a91569 0x15040f182d0807f 0xd8c3a586d30656)) (q (w 0x22e01b82890216 0x21c431f888f0a51 0xf741d989530c92 0xda048c481074e) (w 0x92c00e40ab8f4e 0x720b1c03701a7 0xdc14581031696 0x1df2055c1630156))) (q (q (w 0x2024383803f1342 0x1aba01fc3f504e6 0x74143824b0366 0xd8c01b82730682) (w 0x78e53d871a82c7 0x1dc4143824b0366 0xd3a0b1c03702c6 0xa0c45581b305aa)) (q (w 0x6b4085856f0496 0x22a085c0370512 0x72045c4730ace 0x2ac01f81630216) (w 0x2ae143801c807f 0x42e1b182730681 0x1c6c06580dd05a1 0xf9c3af81110842)))) (q (q (q (w 0x42c39d877b0856 0x37601f80370ade 0x10b416d875f0d5d 0x37601f803701ba) (w 0x37438383410ef9 0x217206ec36304e6 0x41c08682791672 0x6b414487550b92)) (q (w 0x1d44045410b806e 0xa240d6810b10fa 0x372045c03f006e 0xfe01f808b01b2) (w 0xd8c25480df0895 0x15bc01b82870b0e 0x101c39280d10117 0x1cb206ec01d007e))) (q (q (w 0x40c16d8091104a 0x9cc26c81170da2 0xa1c1258363007e 0x24606e801d006e) (w 0x42e12589c11349 0x23f44d68b690231 0x195436586c70bc6 0x39c2488a910c7a)) (q (w 0x1cb4398885b0216 0x120426c86f30e42 0x112c0458acf0b16 0xa1c2c380dd0122) (w 0x15bc01f8407003a 0xdc1b184a904e6 0x22e1a08706807f 0x1f42048c48112ce)))))) (q (q (q (q (q (w 0x279406ec72701b6 0x2441518b05029a 0x2c042e488411382 0x15bc12585ab06c6) (w 0xa1c5a7874f125e 0x246139803f006e 0x38c33d80db0e51 0x2de08680e7016e)) (q (w 0x462071c4bf01b9 0x10441c98aa90066 0x1d8436385d911fa 0xa8c13a88431092) (w 0x53442d8a9101c6 0xb6c3ff87fb0902 0x24407380b70fee 0xa1c3a78b4f0b16))) (q (q (w 0xdc1b1827309b2 0xce00e803f0662 0xdc01fc84d0039 0x31433b40918ade) (w 0x92c06a8103016f 0x16ac0198037003a 0x143a071c0910b0a 0x188c2f1827f1426)) (q (w 0x173c32980eb01de 0x53442082a310d6 0x173a081c01d07ba 0xd041ee810301ce) (w 0x20dc3f080370ade 0x534048858504e6 0xcc071871506c6 0xc7c20640e38b56)))) (q (q (q (w 0x16ac01980e3006e 0xa0c5a840e3803a 0x1e2c0d6801d0496 0xcc048858501c6) (w 0xce2b780370b56 0x3c42208957103d 0xcc2238715006f 0x7b40c080b68123)) (q (w 0x1bc4120807d11aa 0x254c446866f02ca 0x12a422584ed1052 0x2443fa83dd07ea) (w 0x74275828f1026 0x24443a801c8123 0x2cd43fa40918ade 0xcc40980910f16))) (q (q (w 0x2de29f835c8123 0x9744ce8b45007a 0x2312071c4c10066 0x24f440f4103829a) (w 0x204c07883dd0b5e 0x26cc14887150066 0x2d8c53085b48217 0x204a08cc2d70e46)) (q (w 0x42c0488033006e 0x1c540688736806f 0x1b9c01bc01d006e 0x4643c84091803a) (w 0x14c4100824d12c6 0x1dbc2b7814d14b2 0x16d426087f500ce 0x101c0488715004a))))) (q (q (q (q (w 0x16bc40f801d006e 0x150417a81ea8217 0x19dc0d7832909e6 0x53401b80db0192) (w 0x7414780910e2a 0x16bc40f810b0f16 0xb5c57687228123 0x74085878b0122)) (q (w 0x2bb401185c08123 0x1cda011c4c10c72 0x10cc12140918122 0x1e2a085c0370122) (w 0x16bc40f8b590682 0x42c4c78565112a 0x10cc203803304ba 0x2da085c0370122))) (q (q (w 0x16d42c389ab03c2 0x244219831d0216 0xcc12e856f006e 0x246066801c806f) (w 0x2de03b806d0ced 0x35e06b80e10529 0xde00e80370c69 0x72085c3790bfd)) (q (w 0xa4400e411981c2 0x6ce2d5803682c7 0x2a9a0f0c3a306b9 0x60e2608a830306) (w 0x1bca10cc4a31079 0xb6c096824381be 0x1caa096c56f003a 0x1c24139c01d01a2)))) (q (q (q (w 0x201a13cc5af04eb 0x97c0d942838b5e 0x111c36e812d0066 0x2d2a12fc279161e) (w 0x2322145c43d035e 0xa2c371814f0776 0x74276880905ba 0x4b41fa825f086a)) (q (w 0x97e587844704f2 0x1c1c019887b0365 0x4b613c812d04be 0xca408781af130d) (w 0x261c0a7829e84bf 0x1da408781af0d9a 0x32406d86a30652 0x6cc2c582a70de6))) (q (q (w 0x21fc21887090066 0x2222096c12d0dce 0x4b400e428b90e2 0x974002894c825b) (w 0xcc15380368523 0x12044b642958b56 0xb36121801c853f 0xb3417ac87b0e09)) (q (w 0x1c1c0d9803304f2 0xc7e2a080b28607 0x72195c6750039 0x34439441898312) (w 0xd3e1818335803a 0x16ac01b887b01b1 0x9e41a783030066 0x10cc1a5898e8607)))))))) (q (q (q (q (q (q (w 0x14a21a5c03304ba 0xf8405e434f9296 0x83c02a805f062a 0xd3c2558347067e) (w 0x162c421859f1462 0xb7427f825d000a 0x13640d986c50c5e 0x1be438782950066)) (q (w 0xc0c20386e7025a 0x1a8a02ac26704f2 0xd2c1c686e90212 0x1c0c1ea8433063a) (w 0x9e440086cd00aa 0xc0c37386f9052a 0x13fc0e84055825a 0x3dc1a580310e06))) (q (q (w 0x9a42e9824701ce 0x8b40ca8a3b04c6 0x28c42cc85290a2e 0x13642c588430b3e) (w 0xa54019825d000a 0x214c09686f90e1e 0x1874487861910e2 0x101c373861b10ae)) (q (w 0x1540d982790606 0xc412187048063 0xc600e83030dce 0xc0c02ac6e70039) (w 0x9241ec861e80bf 0x2d8c5b282d70e0a 0x2bd4446889106f2 0x9344b186c50d92)))) (q (q (q (w 0x14c438182010b3e 0x26ac00e8a590a46 0x1c2c2608a8316a6 0x15bc2c5805f0e1e) (w 0x4b437b825d000a 0xa5418182790066 0x1dea018c1b30062 0x6ca02fc77905ba)) (q (w 0x3de01980bd93e2 0xa84100412d8062 0xea4038886f0a62 0x15bc33d8b45049e) (w 0x2a143aa803304ba 0xc8407141958982 0x1df40128a83032a 0x7443f8031025a))) (q (q (w 0x38e07189dc832b 0x256a107ca2b0c2d 0x197c2ec85cd00b6 0xa9c0788a9704ca) (w 0x1ba41c5422d87ba 0xf541c6822d05fe 0x1dfc15387190dca 0xdc2d787f91032)) (q (w 0x65414180f110fe 0x6560198031003a 0x652121c05b0521 0x2bec0e941958b56) (w 0x43c084849b0d4e 0x9744c785650836 0xcc1a5856f063a 0x248c3a98acc83a7))))) (q (q (q (q (w 0x47c01b804d093e 0x19e433685e30cd6 0xc4012814d0962 0xd2c07389ab080e) (w 0x263c2b2841b08f2 0xc7443f803304ba 0x16bc0e9411f8ade 0x7443f8195023e)) (q (w 0xc844db835a823f 0xf2c29f8b08832b 0x93e00484cc83a7 0x1dc0b08205123d) (w 0xc4019811704ba 0x8144f8867a840b 0x97408a874b0a62 0xdc01881170066))) (q (q (w 0xd7c127846f0e56 0xc642d584a703a6 0xfac1ff8195168a 0x9742b283e907ce) (w 0x4562b7887f0066 0x1a9c33d85c51379 0xc8417f80cd1162 0x3840188033063a)) (q (w 0x74e235872a832b 0xbaa102c35111e1 0xec22d84f303c2 0x19841a589050c56) (w 0xc407180250efa 0x3dc2b780e110fe 0x3340ca81150062 0x38e00e811f0b5e)))) (q (q (q (w 0xe1407bc3c3001d 0x786533800e822b 0xd541ae82e7007a 0x38c35381d3022a) (w 0x740708195019a 0x10a2071c5af023e 0x1b942d58037054e 0x1dfc4fd80310066)) (q (w 0x2c5c07082cf0642 0x45643f8759019a 0x159420282e703c1 0x65608a856f09ea) (w 0xf41ae88c101ed 0x1a9a07bc115032a 0xc8406680f701c2 0x161c06b80cd0d4e))) (q (q (w 0xcc12e887f0ade 0xc4096802481af 0x96406f8b0d0e36 0x35c2b7858710fe) (w 0x7408f85af01c6 0x14f459f802481af 0x2fc35a84f1080e 0x1a9c33082d505a2)) (q (w 0x38443f80310ade 0xb5411140bf819a 0x9742b780bf01c2 0x2fe066887f0066) (w 0x14ea066c0df0e55 0xc443f8033017a 0x2fc23880cd01c7 0x161c12c8aa681ef)))))) (q (q (q (q (q (w 0x24da08ac4c10ade 0x2b6a08fc52f05e2 0x4544ee419584b2 0xbc40ca40f781ee) (w 0x1a944a141959366 0x38c3bf87e9100e 0xcc1ed83e9032a 0xc9c17f887f0062)) (q (w 0x65605f80f70652 0x20544a1897712b1 0x38c3bf87e9100e 0xbfc43f80310066) (w 0xb5c05f80f70652 0x13c2071c195080a 0x12407184c1022a 0x2fe2b780bf01ee))) (q (q (w 0x2652071c32909e5 0x16bc05f40f7841e 0x201a05fc0d7003a 0x95c18041158a76) (w 0x2cfc53781b50402 0x1c426085310a7a 0x654541872a832b 0x9438d419596c2)) (q (w 0x654395814d040a 0x16bc4d985ab006e 0x7443f8031017e 0x2fe00e80df0066) (w 0x65640a80250f01 0x10720dac3cf0bf1 0xbcc56d41d3808a 0xecc57041e18316)))) (q (q (q (w 0x1407c88ad06ca 0x168a107c8b904ba 0x1784438862116be 0xa9c12e80050bb2) (w 0x3a41074257829a 0x5341538257125a 0x1fe45a3877e84af 0x4544f887e9102a)) (q (w 0x2ca40e94267803a 0xa461ce813c83a7 0x19fc43883751112 0x2564317862d111a) (w 0x1423c81d305fe 0xb742c5840704ba 0x52407c41d389fe 0x1db41c9851106ca))) (q (q (w 0x19fc480837512b2 0x1b1436385e3111a 0x13fc0e98abb0d96 0x1fe440c877f05ba) (w 0xc4002856f0fd2 0x9fa0e9c03304ba 0x1f3442986210422 0x3e400b85d90bc2)) (q (w 0x28ec4578365107a 0x22e451784790906 0x2a940a6858b018e 0x1cec3c287790ef6) (w 0x101c0ca81d3004a 0x2fc06b800504ce 0x97443f80310b5e 0xcc00e85ab006e))))) (q (q (w 0x130412c81ce83a7 0x35c05f858703a6 0x2a5a05fc01d0ade 0x173447e826913d2) (w 0xa9c44486cb0d8e 0x35e019803101e2 0x222406b817f0d95 0xcc01880f1054e)) (q (w 0xc408b894481af 0x162c06b417f817e 0xbfc0c985a481af 0x35c29189dd09e2) (w 0x201c5068037054e 0x15bc0bf84410ff2 0x130405f80310066 0x1af)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,212951379493209001652161396740),(2,1491011),(4,119860593524869),(5,761166618121920597),(7,119860593524871),(9,119860593524883),(10,85771705958532),(13,841883855432524203454439358489),(14,180),(17,75264155698213596261949609),(18,8412530502476195242009),(19,116561655931021),(20,7674624745370176069774),(21,15504023735),(22,38387453524891685003911241),(24,16711999512),(25,16711999542),(26,99135754491495030840303621),(27,139654688727166),(28,7261909808262209505806627541467208),(31,136905708208311),(33,126457260597391),(34,74357461319984127709347991),(39,10330320810210796642311),(40,10330568516987066195975),(41,15385061985768746590214),(42,16711868569),(43,1261025489527644165),(44,31133566403654604560670725),(45,1261030437330010117),(46,986392784549593242),(47,7822320299544079278120),(49,1117002668414541833),(50,99135754568056224505733137),(52,972878684850626695),(55,12416639145),(56,127008962420909),(60,8449586183988451909796),(65,1117016417478754461),(66,1745053),(69,8412679151501206798377),(72,1745043),(78,67102983902946036691419280),(79,436900846606368800),(80,262472607989657013525521047569),(81,15302664292),(82,1724948479425716256),(83,36889768729767075243389153320981635214),(84,779215654804922503),(85,16711622839),(87,7674638256168252833927),(90,9408947493957323702462),(91,9371851293243634425982),(92,1040435979809603719),(93,125907840344228),(94,9187518933553432158233),(95,16711999704),(96,2287643989510319243286),(97,5679337152259769528084850221924358),(99,3726679198787596525600),(102,123159597981792),(103,31435871776152142173732896),(105,1499315),(107,9187519006129723703392),(108,1253460),(110,116560380346452),(113,1071983719336951943),(114,1148554809681158270),(121,14647106643980540108804),(122,948327659004252305221149712408),(123,402911936814955975608992307457888669081618),(124,123622995561076170835623961),(125,136354543165644),(126,140204377366732),(129,1950111970804293657),(133,14942785995908504469570),(138,68917036823248722171969561),(140,1745029),(142,32038969437731422594195460),(143,75264450855135321926574215),(150,136904700600407),(152,314467903397433401924597071904),(154,7674638254518985408648),(155,995412076687196295),(158,262472306053458114634320543810),(171,186922815889476),(172,1121520014555553928),(173,8302034753247350751377),(174,38387490355315692335022126),(177,16711622809),(178,193520556646417),(179,9076798001593970114583),(180,4990064567660894311008860789604486),(181,572010484829167648),(184,137455463973027),(185,15369609379),(188,1126023616599310493),(189,160535408844804),(193,9187519006127508758625),(195,46525130010742826557783018533422366745),(196,15369347237),(198,436899197473046560),(199,8302025743298780012704),(200,1026915284316102788),(202,68917036674622783079759897),(203,3456788389487519510242689031360460580903395346),(205,108202698242201285109817351),(209,7261830578286269596025549368918022),(210,9408654724793481052317),(217,16711999614),(218,68010268698602297154052241),(219,819750800968704134),(220,7969930302377963323527),(221,1035923583082487942),(222,172883715272965400055271010415038276583479),(224,4685909895568832258080),(225,3800484190580992712745),(226,99135754568056224505602065),(227,3800421132487614603289),(228,108210667240147478122979360),(231,1031448573710500004),(234,855785096552194183),(235,616561847453757594453954560153),(236,75566940325728392431321220),(237,4685909891718998056985),(238,3726625148991978020872),(240,8523427206229074026629),(241,99517077700648),(247,262470492148165809933201719345),(248,567511831393255470),(250,2576128492272046993798198600974340),(252,1148536114761842854),(253,572008835561480217),(255,4501460464282242752585),(256,102266259734690),(257,1026918033095172228),(258,69820151992636553367388185),(259,23690125380),(260,15906668685),(261,13134550210374361784393),(263,3122277209515718194198360187403970898538209298),(264,1396146124343336982),(268,9408879927867479441540),(270,16711622825),(273,74357461319984127709347974),(274,14020011941960398577737),(275,127008962617485),(276,9408956488511255027847),(278,314468809722822690777894035481),(281,477408501623488528),(284,102266460979345),(289,767607453075297791522329796630),(290,1108012517094187174),(292,1819664814458044492),(295,8043730788922128744582),(298,8707655931444088512657),(299,2576138398512518157953459049275417),(303,1040453574143058055),(304,124826092322162294569361431),(306,15237402456538739040278),(309,1878068120527716429),(313,15033639008),(314,15033171992),(315,855785096552431766),(316,16710893592),(319,1441205211233648665),(321,136903559741526),(325,1860056473280561207),(326,127001042673703),(328,274854728797776962301364633666),(334,1108009767241474203),(335,572010484828979232),(336,74357276762474696936931475),(341,314473646274736963223181254703),(342,1040442027190591623),(344,15369314469),(345,140200551743650),(346,105015642783906),(347,9076626847213997645974),(349,38387195238940657974698025),(350,1144045709810942134),(354,80273342496835),(356,1540300898059345987),(357,1261048029516054545),(358,14295433240),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(365,14227767320),(368,9187442435589269807188),(377,1031444175261311109),(378,64078676821784238792040472),(379,954875284611965060),(380,1026932878649892996),(381,1026937276696404100),(382,1026937276964839556),(387,31435797944143150066507784),(390,108202698242201285713911815),(392,229254953082957),(393,12027736546106405347334),(399,8818480503926320889992),(401,194070580994121),(405,136905708208281),(406,5172623584951930333818784113606856),(407,1035945575865442438),(410,14362550358),(412,1148536114828992693),(413,25503309946),(416,1026874047126118425),(420,589330793846625478553500041397),(422,10330424401798990340103),(427,31435650338658765257310216),(434,15053020595190753755202),(436,923326993851793540),(438,14093884496543895789647),(439,932334193106534532),(441,986377388634980484),(442,1531279404750774345),(443,1040457423105220809),(447,16644833407),(448,1720444883154165807),(449,9371981930071911170222),(455,7181353014),(456,436893148481191968),(460,886471457437845056170932953120),(463,1013431426018943109),(464,67103315912816914985099409),(470,9408807865323961450646),(478,186923084324932),(480,8302003220902126739618),(484,68010268680581851062206621),(492,1585336894332985417),(505,1878052727767605274),(509,75261240518106072144601112),(512,228704928792601),(516,886396504000112941366606348311),(517,59485508650031222213458178638443257922),(519,3800484190580992712726),(521,1031425482020004013),(524,311992929939422362203222278210),(526,999917878962077846),(529,1013428127551529110),(531,123709488275639),(532,34087612129297),(534,1121515609998917656),(545,17114792032),(548,75262347322750494717689881),(556,860288146155643045),(559,6896281735733863701920086403203078),(560,628949409239668492462915649722),(571,12986944728737324933137),(582,9076811514592278274198),(586,27985109077),(598,1745049),(601,240188780329932554224498057238),(607,1121500773102297223),(613,12618144960200965808201),(626,153934379556881),(627,255046176163273530137538510873),(628,108202919607636518232317959),(629,139654687866976),(633,130857387475110),(635,13208364209366676987945),(646,490950640211165230),(648,262472305868950137102397882384),(649,262472305868950136002550710288),(655,31434358890913976117501960),(660,61029741084718),(661,1648386740299874350),(669,68916667739741308687400985),(687,135802438246557),(702,10367642179909597126688),(704,135802035544228),(705,1585320400316342304),(711,1720444883154198590),(712,1148553160883396798),(715,1121500773102297238),(722,26297272838396777641328665),(724,22817710099),(728,1860056472475123774),(731,1787965337157812228),(732,572010484829167686),(734,1823994134176776196),(735,1842008532686258180),(737,27985395820),(739,26374651950),(741,3449113),(742,3547447),(743,382851050450919446),(744,980554901272097694701622673440),(746,51509735027119074550266493384966422532),(747,193520556703769),(752,3514649),(753,3547417),(754,3318043),(755,3252517),(760,31435650338658765123092488),(761,3481897),(765,14499618272979467206722),(766,26575978542),(767,14942340130748496445506),(768,27112849454),(769,27448393774),(771,15237560095721782919194),(772,1860056471401062438),(774,314473646274736963220564008998),(776,20871569493),(779,32038969437725924901666820),(785,3547457),(786,3252551),(788,3252585),(793,3481929),(797,3318111),(798,14610298737421724516418),(799,1720444884026662999),(800,80273342496875),(801,53331213099025),(802,176473763946504),(806,99135717629532080812924953),(808,16644030560),(810,14093884496543828656206),(812,75264118773201901591314632),(814,1121531561441304760),(816,756685010740740136),(817,1026900988382969956),(818,136904231075936),(819,900800198816596040),(820,954843394345042004),(827,1143994578694602878),(829,963850593599782998),(831,1878058225996832845),(832,13245230645675735433224),(833,3481957),(834,2924897),(837,3449191),(840,38387453520386983515840553),(842,819735405523927094),(847,1035908187637710950),(849,684627416702812184),(851,1008886589873487968),(853,657604719426961424),(854,125909249663177),(855,10201645080),(856,136354073264332),(859,8449622214435878797445),(861,7416370328338242347144),(862,391859900516663321),(864,4686022494356415168544),(871,85771571437601),(877,1108005919353659542),(878,13422362648),(883,136903627546777),(884,972891882211819653),(885,68916741666351189388239046),(891,1335320),(895,548888),(904,15089828501747556081668),(907,1144014920800567422),(908,279245718563242001),(913,9371972920119111884869),(921,9076653868811761819798),(924,1121514518205604009),(928,123709488177287),(930,41407996965785061592080406),(931,208915397386317),(932,101167217918085),(933,1121527164602957921),(939,9224493560170953719986),(941,936844940499099788),(942,1616826354777866278),(945,115465033918161135642271766),(946,32039670540121858879045636),(947,222109872504895),(950,99135643833552435346219033),(955,18858287172),(963,1878068120661958733),(968,382843353869525000),(976,13208422760010325221414),(980,89464311009554755215458329),(988,15385052987366054633508),(996,9076766462650938220725),(998,14647012062339038109700),(999,1117003217700716560),(1002,9150490364358582894632),(1004,136902620217416),(1005,1585320400316006417),(1007,136349240836228),(1009,210562987048992),(1024,1441205211233591313),(1031,1116979029653635204),(1037,1261055727171215367),(1045,125908377215139),(1046,631418941572030871145016434838),(1050,1531279404348096589),(1052,6567788573550718206006),(1055,436893146467737622),(1056,9076653869361651949718),(1057,210015244501054),(1058,1540282755446382614),(1059,140202431127709),(1061,67102135271651103778979985),(1062,1121531561642483893),(1063,3383639),(1064,2810185),(1065,3383607),(1066,462801633332181543617028386059181816881218),(1067,3416445),(1068,572016532814282784),(1069,4501460470880117825568),(1071,1261055728110796825),(1072,12618036865012607426579),(1073,18740379517029239962648584),(1075,4665484110048257434146167671890056),(1076,4685909891720541560857),(1077,22817726549),(1079,127008962617545),(1080,3383679),(1081,3137917),(1083,188567922065416),(1085,572010484829167671),(1086,136903627808952),(1088,3137889),(1089,1724931989905735712),(1090,40877614983828106289944744062851145801),(1091,1148519072331514006),(1092,1720444884832075831),(1093,1148519072331612310),(1094,3416405),(1095,210015244501039),(1096,3514721),(1097,923346236244992154),(1099,3449173),(1101,1148519072331636886),(1103,999917878962102407),(1105,436900846740611097),(1107,115758705980227952252215369),(1109,136903694672041),(1111,3911115110478942584878),(1113,7933005284632488460420),(1114,1031448570488635477),(1116,572010485097414688),(1117,9408695262138332397718),(1119,4501473983878291660877),(1121,105015844151461),(1123,572010484829167641),(1124,436895898468384800),(1125,9076770979996205916295),(1128,210560637861920),(1129,3383655),(1130,8523224521153614848135),(1131,7932928714644005372054),(1133,136901412503606),(1134,29319919505397767626555414),(1135,136903425769556),(1136,1121512867863625752),(1137,136899399237656),(1138,136901613240344),(1139,1396185707164614694),(1140,4501460464282242752580),(1141,972891882211803271),(1142,3579091736498885025817),(1147,274854729019115366590001463342),(1148,10921215642752396894246),(1150,3449175),(1151,1724930340168548422),(1152,3449161),(1153,1035923583082487951),(1156,3137847),(1157,38387896201690914952200230),(1158,1585336894333083680),(1160,7248453683),(1162,1031448572972007557),(1163,6789194545579271790725),(1164,1441221703438303264),(1165,262470492295739760873408970758),(1168,255044968012293734397450125334),(1170,27985092676),(1171,22079512644),(1174,10330505466592283009046),(1176,1396149973036507155),(1178,22817710131),(1179,9187519006129992007815),(1181,3121495),(1182,436895898602250262),(1183,69823731201487537983512728),(1187,125909249663172),(1189,1441221702901375008),(1192,153942432620552),(1196,99135643779503741924089881),(1199,549711876443429940326498017430),(1200,1531279404482338889),(1201,9076816018191838306482),(1203,9371909852130196578344),(1204,136354073288905),(1206,572010485298741280),(1207,8412616117598292582454),(1208,31133049971391631775309849),(1209,175933739221024),(1210,210019539738718),(1213,136901480063140),(1214,135805055565988),(1215,756683907134595081),(1216,12544263398417475641350),(1217,436893146467737608),(1218,140200014946457),(1219,8523395679381877997718),(1220,136902620463176),(1221,2793753),(1222,154487088627780),(1224,1265559329550417942),(1225,11806353090425982754833),(1226,89464347903039054343880729),(1228,7674638264415596716168),(1231,136901480063109),(1233,74357719596934550942761128),(1234,14295670918),(1235,9076694401758298259591),(1236,4685972950911753486402),(1238,1540282755445891091),(1240,3800484194429417726025),(1242,1126004372998078621),(1243,1108012517093875847),(1244,186923755413509),(1245,124806919266468),(1247,1040457422433992870),(1248,8523224525002509566087),(1249,436900846740611104),(1250,12618036865013211799574),(1252,8701995603821999208144865243430937),(1253,16644841598),(1254,9408654726442077364369),(1255,8301827554674377588872),(1256,13208332683068834390054),(1257,8781650092566125265041),(1258,6494006103054195196039),(1259,101166882300067),(1260,116558702772359),(1261,97020208188734512077996057),(1262,1121527164602982598),(1263,210015244632126),(1265,136903627710648),(1270,108202698242201285109932073),(1271,136354408882380),(1272,572010484828921881),(1276,38387305910397901178683438),(1278,3137817),(1279,3113067),(1280,9408965508355497582782),(1281,136353871487108),(1282,1720444884831576111),(1283,7932955736241568268438),(1284,14094708658021262041135),(1285,122408425186410819356295234),(1286,140204444541154),(1288,13208337187768711176199),(1289,1261030437799796741),(1292,968378385771675814),(1293,210015244607582),(1295,99135754491495030974652441),(1296,115465402853049207104331808),(1297,108312969494662),(1299,1035950524204638342),(1300,1711567977705144396),(1302,10367538570177045381128),(1303,4686022487209387999264),(1305,125907840303268),(1306,13134563722822712729673),(1307,37887298265750795507885342006801834129),(1308,932341890627543180),(1309,119688342092277903713206338),(1310,855785096552431751),(1311,1711554781082427469),(1312,32947139744651717431099458),(1314,222108462866487),(1316,4685936918815998140441),(1320,74961075566961964667256977),(1322,10331293683938851291161),(1323,62870636653085369849487496),(1324,125909249466541),(1325,25502253147),(1330,9076770979996205965513),(1331,127007486189734),(1333,7969961828125110313095),(1334,837764099563708551),(1335,129757876101284),(1336,1035947774888738918),(1337,4685936918815998386249),(1338,129757876101316),(1340,9076770979996407218326),(1341,815243902067982376),(1342,9187455948035270967336),(1343,7859128219300793450536),(1344,959366237707616296),(1345,1121527164602982497),(1346,1031448572972146821),(1350,936844940499099784),(1351,186923755413577),(1352,436899197472735254),(1353,186923352809557),(1355,12617964804669589348377),(1357,382843353869525014),(1360,153938137653270),(1361,136903493345433),(1362,1144014372185038888),(1364,262474119257666047147497807878),(1365,1148544913740783817),(1367,136901412257846),(1371,9408879910273146044582),(1372,11806353090425982885913),(1373,210015244501047),(1377,999917878962151559),(1378,1121518367436087431),(1379,153936527040529),(1382,981897982156013608),(1383,85772108308513),(1384,7674566190327542120583),(1385,1724912745834659862),(1387,1022421581367271574),(1388,1008926177124515936),(1389,127008962543780),(1390,8302034751047790600349),(1391,1396185707164614678),(1393,85771570913305),(1394,7563957791726800871560),(1395,1148518522240155798),(1397,1108016365720846471),(1400,999917878961954963),(1401,572017632325910560),(1402,981897982155882520),(1403,3579015145064824487953),(1407,125906363785385),(1408,1107986675685154966),(1409,119860593524892),(1417,136351724003460),(1418,1008906931979452512),(1422,1441182120482775072),(1423,1507491),(1425,1121476580557750368),(1427,74356280566225577106915463),(1429,1589817399853654021),(1435,136903425523796),(1440,1121476580557750398),(1446,17046683732),(1449,127008962699471),(1450,628933990896997336276363714585),(1454,38387305919409498479935534),(1457,127008962617540),(1459,999917328870719671),(1460,14647043593583743614985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c56c812b0e55 0x87c11081450692 0x268c49f8417082a 0x9742b789dd09e2) (w 0x8c26081170066 0x2fc2188433003a 0x254409c417f8062 0xe1c2f1872b0252)) (q (w 0x2b64365822716c6 0x162c12689631112 0x2d4c29880370402 0x5fc2918a0d00e2) (w 0x1d6426080330ade 0x8c3bf87e900ce 0x2fc2188433003a 0x1db2011c0d70062))) (q (q (w 0x24041ba89590a26 0x1b14363888d0cfe 0xb5206bc4ff05ba 0x1594212810f01b6) (w 0x74064856f09de 0x223433f885482ff 0x5fc17f83430c5e 0x222423c8523073a)) (q (w 0xb74203858b1576 0x35c395806709fe 0x206440a877f0292 0x2fc21984310fd2) (w 0xcc12e80050062 0x59c43140d78366 0x13cc27781930aca 0x24c41a680c282cf)))) (q (q (q (w 0x188c2e685e31296 0x30e153825d000a 0xbfc23c852302cd 0x1b2c4ac8abb1112) (w 0x162c15380c30c6e 0x19c06b85ab006e 0xb7440c856f0efe 0x10c440a84330fd2)) (q (w 0x35e0188033017e 0x246430d83110279 0x22241ce85290426 0x194c36583751576) (w 0x4f62c5825d000a 0x1a9c46a8ac70dc9 0x8ac39580c901b6 0x4f431185e30586))) (q (q (w 0xa9c40c840709b2 0x1a9c0c08916827b 0x1b94064824111aa 0xdc09e81490e56) (w 0xcc06b828f0b56 0x10cc3f4801d0062 0x1fe405f8431102a 0x35e01180bf0862)) (q (w 0x1b2c2e68931032d 0x162c12e80051112 0x8340db413d854e 0x1e1c55489f9005e) (w 0x13cc0c982690c16 0x97400284d90a46 0x121424382a70b16 0x7ec116813d05fe))))) (q (q (q (q (w 0x20643bf85ab006e 0x201c01980f10662 0xb8c474413d8062 0x121428086930bf6) (w 0x142c581fb090e 0x2c0d983dd04ba 0x2054198813d037e 0x136440c844b100e)) (q (w 0x2fc01881170066 0x2cdc2d780d70046 0x2c21c80cc8017 0x4b4005c01d017e) (w 0x93414e805c8047 0x14c408f820107d2 0x13040388a8302d2 0x15bc21587550a76))) (q (q (w 0x74018803304ba 0x167202ec00b017e 0x54c4bf812113fa 0x16244498479028e) (w 0x148c2b5829d084a 0x258c5a9800f126e 0x740388201049a 0xca40228a830a62)) (q (w 0x2fc01881170896 0x974198800b0952 0x116260856f0066 0x93402285631369) (w 0x804198802300ba 0x2a0c298801d00e2 0x32416840458016 0x258c0f080450446)))) (q (q (q (w 0x9742b78201049a 0x7403884c10066 0x8c02e844b16a6 0x12a405f8031022e) (w 0x2c54185310662 0x5cc17b8ada808b 0x174022800702da 0x2462022c3310046)) (q (w 0x17844388621140a 0x22bc1b280f90bb2 0x31c45c8a2f0906 0x1dec0a682a70b16) (w 0x11401287810f0a 0xc4005801d000a 0x8c02e803304ba 0x38a022c1b30662))) (q (q (w 0x1763a582d5035e 0x261c2ec84790b61 0x7ac026803b0242 0x28ea066c1af0652) (w 0x2bcc3c880e916d2 0x190416e80c71536 0x1504066866301ba 0x324225805d0a46)) (q (w 0x97400280df01b6 0xcc425480bf022e 0xc40a6801d051e 0x16ac01b8033054e) (w 0x2a06bc00b008a 0x35c071c01d0306 0x1742254045808a 0x45c06f80db0192)))))) (q (q (q (q (q (w 0x12a405f801d0062 0x3340ec405d8016 0x37c06d80c90896 0xaf44eb824d0536) (w 0xdc02e85230a82 0x2fc08b825d0b56 0x11415183310952 0xcc2b7801d051e)) (q (w 0x176018800b029a 0x336018814d0015 0x35e1f483ed0895 0x37e150800f049d) (w 0x224c0a9897f0241 0x1d5c06b80df128e 0x2fc08b856f0982 0xc4198800b0952))) (q (q (w 0x74126805d019a 0x35e02282990536 0x10ac3bd80c7041d 0x9408a81950f0a) (w 0x17342f1893101ae 0x14bc15e88890d96 0x12a405f801d0a46 0xcc12e80310546)) (q (w 0x2c022805d019a 0x35e2d580370b16 0x120c1b2877701f1 0x1dec45c80c7145e) (w 0x6543c2842b00be 0x35c5418025022a 0x2fc00e80050b16 0xc415183310952)))) (q (q (q (w 0x174066803304ba 0x2c2d58037008a 0xa8c2d5803703b6 0x2c0188033008a) (w 0x1140118728808b 0xedc398825680bb 0x22243648891096a 0xda066c14d0b16)) (q (w 0x11401980cd01ca 0x2c54185230062 0xc402e8407004a 0x1c6a02ec00b003a) (w 0x174202ec05d008a 0x1a0c3378b69146a 0x223407483b7067a 0x2a6c3c888c90c9e))) (q (q (w 0xb7412e8005151e 0x1ca2066c72d029a 0x334393842b040a 0xcc07185ab006e) (w 0xc4022814d017e 0x1fda022c05d0016 0x1143f284330046 0x2f43f3405d817e)) (q (w 0xcc02e843b0856 0x2fc02280310016 0x14ec0128a7c80bb 0x2c05f801d0062) (w 0x30c3654025808a 0xdc153858b0b3e 0x2834291877d017b 0xcc2608a8301c6))))) (q (q (q (q (w 0x20340058031029a 0x324156867a819b 0x14ec147872901b6 0xc4005801d019a) (w 0x2f2066c0bf0866 0x13045418a0d0a46 0x53401980250ef2 0x3343f7800b0062)) (q (w 0x199a012c0450046 0x11e406d80c904be 0xa9c2c58a2f0e4a 0x112c01285ab006e) (w 0xcc0a68023019a 0x12a400e8031022e 0x17405f804507ea 0x10ac3f3400b8016))) (q (q (w 0x10cc3be40238876 0xa9455c40258ef2 0x10cc3fb40318c02 0x107a019c0230fca) (w 0x22d201bc3ef0212 0x1d2400e404582ea 0x2f60cf826880bb 0x2b3205fc0850e35)) (q (w 0x26a414540cd9472 0x21343b980f90bb2 0x4c423e848306ca 0x1e0c3c287750ef6) (w 0x53400e858b0016 0x165c55240d78ef2 0x2a040878a2f0546 0xd9c06b865908f2)))) (q (q (q (w 0x162c005857106f2 0x1be40a685ab0f16 0x29fa06bc01d0dce 0x37e1f380e11196) (w 0x1f342e682110181 0x67c44480170d96 0x227c45789a90cc2 0x11e451d84830192)) (q (w 0x1dec098871b1172 0x21343b98aa501be 0xde43c2877501ae 0x162c00587830ae2) (w 0x1be40a685ab0f16 0x2722060c01d0dce 0x1b2412485e3111a 0x26a42cf86cb0d8a))) (q (q (w 0x1f2206bc14d0b16 0x35c1518aa5050e 0x1dec098847d1416 0x1be40a680c10856) (w 0x16ac3c5801d0dce 0x2c3c187850eea 0x226a060c57106f2 0x1dcc0738967050e)) (q (w 0x1dc408d885f0962 0x19bc32985e3029a 0x35e3be886b111a 0x1c6c068c0d10039) (w 0x1dec06b86f901bf 0x78a060c0c1017e 0xc940f140e1821e 0x1b6c56684a1083a))))))) (q (q (q (q (q (q (w 0x15c4060801d01c2 0x38e2cb801c81c3 0x3960a2812f0285 0x2fe06b80bf0ef5) (w 0x12c404f8b2b0001 0x25cc09a4001829a 0x2b3432983c70c46 0x10941ed83ed07f2)) (q (w 0xf4020800108f2 0x6ec01789d9134e 0x92c15188d7056e 0x1dd412e8597050e) (w 0x15c4203814d0016 0x1be43bd8771017e 0x4cc066400181ce 0x54c049813f0256))) (q (q (w 0x24c053409f94f6 0x1cec53d8153013e 0x407387710e36 0x101c01286430daa) (w 0x1be405f80e10856 0x1e2a000c0c101be 0x423c84a30262 0x53400587830eea)) (q (w 0x2fc070842b0ef6 0x170a000c0df0df2 0x17c1d985db1482 0x20fc08d854d07be) (w 0x1dd400085cf1536 0x94219814d0f0a 0x384215877b080e 0x606f86f9017e)))) (q (q (q (w 0x416c83b71191 0x38421580250ef6 0x1be40a680bf080e 0x1264196400181be) (w 0x267c00e402586e2 0x27e0be801c80bf 0x72053c25b0039 0x210400e40bf81b6)) (q (w 0x326064801c8183 0x72062c0c50039 0x96400e40cd81aa 0x35e0c0801c81ab) (w 0x7206dc2850039 0x62c00e40df849a 0x4264bd801c81c3 0x7208ac9850039))) (q (q (w 0x26ec00e411f856e 0x4be4d2801c825b 0x72099c4bf0039 0x104c00e41358672) (w 0x59e4e6801c827b 0x720b4c5810039 0x69400e41738e66 0x5fe57f801c82fb)) (q (w 0x720c0ca850039 0x1ce400e418394b2 0x6561a4801c8317 0x720cbc8d70039) (w 0x37400e407980f2 0x76038801c81bb 0x1c6401800b0ff9 0x22ba0d2c4c11229))))) (q (q (q (q (w 0xa4442141b38622 0x19ea0dbc58b0b3e 0x3020e9c10d020e 0x16bc3ef41d981b6) (w 0x78604887410232 0x2ec4be848d0011 0x10bc35b82ef0042 0x98c2a989ec8043)) (q (w 0x13fc3dc41e391a6 0x202c0058810840b 0x664153860c841b 0x84e2a184d0841f) (w 0x6e600783c30371 0xd5420283d308e9 0x20ac168836905a6 0x87e04282ed0122))) (q (q (w 0x87c0dc83cb11d5 0x1cd20dcc11905da 0x35426b421f810a 0x156c10f85870a86) (w 0x20ac08c837311d6 0x84c17681b90122 0x4640dc837311d6 0x246176882b0122)) (q (w 0xd6401e803b0501 0x11e0238b2681ab 0x6e628e818909ad 0x129405ac55b0169) (w 0x289c29980b48427 0x11e02380d4816b 0x87a05ac0b5065d 0x1d8a048c0910876)))) (q (q (q (w 0x356438884f0902 0x1e22111c5af0f11 0x6111877f0002 0x12a01fc573007d) (w 0xdec00d404b8136 0x14ac01c401b87fa 0x29c201cc6270d3a 0x1f7a04dc6b10016)) (q (w 0x88e000807500d6 0x28ca0bfc17f0001 0x2113c00905e6 0xac400041ed83da) (w 0x59c52b817c8493 0x7a4000424b951a 0x504049880e849b 0x4cc357424f8286))) (q (q (w 0x95e08a87130572 0x50c0b980951205 0x2b8c41c84970572 0x166c0a380d304ba) (w 0x20b20b9c2570af2 0x222a0b9c17301a6 0x5ce069817300de 0x5cc15c80e31039)) (q (w 0x2c520b9c257029a 0x96e3958259817e 0x95c0a681730b5a 0x2c0a6881c82e7) (w 0x2c38981730b5a 0x1caa0b9c11502e6 0x15cc39a4257959e 0x3fc069803d04fa)))))) (q (q (q (q (q (w 0x56439a425f81b6 0x16bc358415984be 0x3141b4836f06e6 0x56408b86f7019a) (w 0x1b720acc27301a2 0x10dc223872914e6 0x2704034872f0e6a 0x3643678737002a)) (q (w 0x5cc06980d1018a 0x33407f811701b6 0xf4568401582b2 0x1b340a686e480d3) (w 0x5240a78708818b 0x42446189d4819b 0x2fc064808d0d4e 0x38c13e82b5055e))) (q (q (w 0x34c3ac881d0ae6 0x2754101810881b3 0x1abc09e808d0152 0x38c13e82b5017e) (w 0x53437b87130ae6 0x3140a380d301b2 0x962054c015019a 0x2a408686af029a)) (q (w 0x16bc58940a9802a 0x16bc3b540d9817e 0x36606c80a881b7 0x5407fc5af0e25) (w 0x16bc37741598152 0x56605481590292 0x2b420b9c5af0151 0x212c0ea80fb011e)))) (q (q (q (w 0x1dac0498029056a 0x3243ef41d587ae 0x5640b981d5017e 0x2a60a380a901b2) (w 0x95c06cc5af0e69 0x1222054c0150152 0x26b42db415986c2 0x2a4055873482e7)) (q (w 0x2ac00a871283ab 0x2fc12740158152 0x2fc03487de8407 0xa0410180fb011e) (w 0x4e2034c3d701a6 0xa451c813b0106 0xf5c15a808d047e 0x23c3ad82008273))) (q (q (w 0x1a407d80290abe 0x1f7c589824f0126 0x32409c83d7017e 0x2a405581470dde) (w 0x1dac00a814903aa 0x53440e80a90156 0x5605480ab002a 0x2034c0db059d)) (q (w 0x19ec1a0808f8316 0x16ac33b81310902 0x2c37b869f029a 0x1a435382cf058a) (w 0xbf41bc82fb0cd2 0x87443e40a98fbe 0x36c1a0800081b7 0x1dac05480690d4e))))) (q (q (q (q (w 0xb3c37b82cf0cf6 0x4c637b82ce81b7 0x19dc524803f0e85 0x2c21d85ab0d3e) (w 0x4c405482cf0ed6 0x4e606d80690d4e 0x71c3a180ab163d 0x36c167800b0d3e)) (q (w 0x4e433387df0262 0x4ee2d5876e8273 0x7a414486951492 0x1a9c0b78a23009a) (w 0x409880db00d2 0x1dac005869f0272 0x4ec3b5416f859e 0x1aac33984768317))) (q (q (w 0xe0c1a182410c66 0xb5c33382f9060a 0x4e4000813103ee 0xb3c3b5800b0d3e) (w 0x1a9c240859b02de 0x1a520b7c0db00d2 0x75621d88ab1492 0x36c03486a702de)) (q (w 0x2a409c80010262 0xb3c3b5800b0d3e 0x4e6167876b0276 0x13ec3a681d50001) (w 0x1a9c005869f09f2 0x4c406d866300d2 0xb3c05481390316 0x162c45a40a98fbe)))) (q (q (q (w 0xb5451180a90cd2 0x5c42d5846081b7 0x2c0fe83e70ae2 0x292405587428263) (w 0x1a9c2d58677163e 0x2c34f86f700d2 0x2a441581310cf6 0x36c09d4069859e)) (q (w 0x1a63ef82cf00d2 0x372054c3410d4d 0x128456140db825e 0x4c608881d281bb) (w 0x92062c0cd0189 0x11b40da40258aee 0x4e6282850c819b 0x23da09dc5270555))) (q (q (w 0x1414520416f8a0e 0x62e149800082e3 0x20dac23b0001 0x27c00041d3847a) (w 0x7561448000813f 0x20f4c2410001 0x8d400041f7846e 0x1f603e800083fb)) (q (w 0x2040c0810001 0x1ac000407580ea 0x1ce039800080d7 0x206bc0d70001) (w 0x69c000406f80de 0x6a60d48000834f 0x20d7c1af0001 0x61400041ad835a)))))))) (q (q (q (q (q (q (q (w 0x1ee03d8000830b 0x20efc1df0001 0x87400041ab8356 0x7960f280008407) (w 0x20f5c1eb0001 0x6fc0dd400183ce 0x6460df81908377 0x21a0f3c1bf052d)) (q (w 0x92426a4087837e 0x87603482d5037f 0x1afc5b380c30d29 0x190442c859908f2) (w 0x162c0a682d305a2 0x15435185ab0cee 0x134456c8515043a 0x1a416a87df0b5e))) (q (q (w 0x8761b7837306d2 0xdcc1b480851605 0x2d0211ac16d06de 0x199c33483050b72) (w 0x111c21f867b0d4e 0x2c34f8437088a 0x21ec33d42378fbe 0x19a401f80550d2a)) (q (w 0x16ac35381d70cee 0xda416980690b5e 0x45c3ef86f706e6 0x5b426a41d7846e) (w 0x16ac0b5867682db 0x1a8c2d786a7029a 0x53435e423783ae 0x1a7c5248b408477)))) (q (q (q (w 0x2c8c0eb86a30016 0x1a5411a8108847b 0x1f7c11b8669047a 0x2d9c58082d0846b) (w 0x19bc25884790222 0x10cc33382dd124a 0x1a416a81bf0cc6 0x80c43e86690b0e)) (q (w 0x16bc3538571029a 0x1a8c11a867b0fbe 0x2c04169423783ae 0x3e434a8111046e) (w 0x176c337890d06ca 0xb7427c80cf124a 0x19a40a68667018e 0x198c35386770866))) (q (q (w 0x16bc2d5858710fa 0x19041628203037e 0x75c35182d500d2 0x19ec2b8800b0d3e) (w 0x87211bc7df046a 0x19ec16a806902da 0x16bc0544069846a 0x8dc11a81d70d46)) (q (w 0x8ca034c7df00d2 0x57c4e740a9940a 0x5b6044815f83d2 0x2b9c15c83ad0139) (w 0x6ac034409d8222 0x8762d485bc83af 0x74e0e981f70401 0x4c007800900d1))))) (q (q (q (q (w 0x3e04981ba8013 0x272009c01f010d 0x1cc034401f8946 0x6bc279407b80f6) (w 0x7a40f640878642 0x7de1018586813b 0x167a0eac1d50b0d 0x11640f5423391a2)) (q (w 0x75a0f5c27704fa 0x75e445888704a6 0x49c0948a6d00d1 0x302094c1410286) (w 0x35c04f8b15056a 0x7ac12640c18eb2 0x272039c1ab00e6 0x149c4ef409d80ea))) (q (q (w 0x10ec0ea41418552 0x264440d41d58ae6 0x21a0f5c0ef061e 0x27c0f640878a5a) (w 0x69e0d3803d0402 0x135a0d4c1a90489 0xbbc03442358492 0x69e0d381e4846f)) (q (w 0x65a007c095001d 0x25603781ab0226 0x44e0a680150df9 0x1584159853d1401) (w 0x128c0df82350372 0x25e04b8008847b 0x44003800d00d1 0x361e9818e800f)))) (q (q (q (w 0x4626b82d707f9 0x29a0c2c1850349 0x6d405940a781be 0x2ada059c153011a) (w 0x63e069806f035a 0x73a0d2c2210375 0x37c4b141ad825a 0x69602081a4836b)) (q (w 0x762120c0410375 0xecc0294105820a 0x76609c859880a7 0x142de80e91541) (w 0x924000424584ba 0x2b9404b80b08003 0xf1c004409782a6 0x25e0f48ae5012e))) (q (q (w 0x142c2838889071d 0x40608081228163 0x22404682b30251 0x5440804089800e) (w 0x25a03ec18b00fa 0x10b403e409782a6 0x53c0a686e10e0a 0x94413d407d880e)) (q (w 0x40600382b50402 0x205a091c49b0011 0x220c1b641518b5e 0xb7c01a418b8766) (w 0x9360d5827c806b 0x16641ef82d902e1 0x223442b83f907fa 0xb7c4938034849f)))))) (q (q (q (q (q (w 0x15a40d28a06806b 0x22021c04316ce 0x6962178423091a 0x59a100c0070401) (w 0x1c15a4167800e 0x5f6003817c84a3 0xf02129c0071095 0x1c1d04259800e)) (q (w 0x99e00382b284bf 0x86211cc0070471 0x1c4594219800e 0x92e003824a84ef) (w 0x74a094c0070251 0x1c0d341d3800e 0x1e003823c834f 0xf62021c0430285))) (q (q (w 0x10a11ec36d1102 0xc240fa40438222 0xfe450f84af07c2 0x178c44686330cf2) (w 0x48416c85db0bbe 0xd601a80670f22 0xfe44c085510335 0x17641d9888d11a6)) (q (w 0x48401a83330bb6 0x1a8a01ac0670f22 0x194c4c04037806e 0x7d611f82528337) (w 0x50a129c47d115d 0x56a007c26f001e 0x52c027415b81f6 0x3541c0816e809f)))) (q (q (q (w 0x3562ec857d10e2 0x52e026809700c5 0x2942137c223012d 0x12a142c3d503d2) (w 0x23fc2ce404b8636 0xa2629f8590850f 0x1c1a145c52313bd 0xf14004428f866a)) (q (w 0xa4e1db83568523 0x20c214ac4ad0df9 0x41c034429796aa 0x75e0eb810d03ae) (w 0x193214cc4830315 0xa6e16382c910a2 0x141c28488a71435 0xa861e88008853b))) (q (q (w 0xa1a155c0910fb1 0xa1e24385250616 0xab623d847f0815 0xac638181d50df9) (w 0x84a021c4930085 0xa42109caab0a6e 0x7f44cc4291879a 0x181c4d6812483fb)) (q (w 0x213c23d83e30b1a 0xad607585b68567 0x4442bf83c90349 0xade2708888834b) (w 0x7da15ec3790271 0x6e2162c42b0ae2 0x47c08081b98806 0x214c0f1410181ce))))) (q (q (q (q (w 0xb1e256871283c7 0x5042c78583115d 0x17642f188710cf2 0x2164c58b0532) (w 0x13403182cf83d2 0x5c61be817085a3 0x97400282c90241 0xb4e153814d00ce)) (q (w 0x34c0d8810d1175 0x87c19587028363 0x11e4562803685ab 0x27b201bc5711086) (w 0x39c2a98a7905fe 0x1734345826904c6 0x13f401b86cb0d8e 0x239438682a70332))) (q (q (w 0x15c4005887d00aa 0x2442b882d4806f 0x46401b42d5843e 0xde16a821f058a) (w 0xdc2d580550e29 0x87c1fa842d051e 0xb560428724806f 0x13f41698507041d)) (q (w 0x21439742d38b16 0x21439542e385a6 0x1c7a171c2d505c6 0x2c17182e7810a) (w 0x16bc10f82c50122 0x16ac5a642c5843e 0xb16162821f07ea 0x924101816903ed)))) (q (q (q (w 0xb4c14141f7843e 0x2442d587e71026 0x7dc10f800b1016 0xa0e01b82c50f5e) (w 0xa0c124820300f1 0x16ac10f42e3843e 0xb8c169881305d7 0xa0c0118439100e)) (q (w 0x2c16287af1016 0x7da011c037043e 0x87c124820300f2 0x1cbc15d8724806f) (w 0x1e613c800b010a 0x5420fbc2ab043d 0x76c00581f7038e 0x87c01b809100f2))) (q (q (w 0x1c5203cc2a70046 0x1e410f85ab095a 0x2442d5829682a3 0x8c01b807902a2) (w 0xa5403cc21f0016 0xa4c29388ae82a3 0x5340168299031a 0x162c27e830500ce)) (q (w 0x1edc0028aaf005b 0x1eac46d800b0f6a 0x1e401b80230122 0xb32011c151043e) (w 0xde011821f1546 0xb5203cc0850e51 0xa7401641518122 0x2d3427e84810536))))))) (q (q (q (q (q (q (w 0xdc03c83f502a2 0x2ac2d5887d02fe 0x3520a8c21f0046 0x2a4449684b3076e) (w 0x1fb441881010902 0xdc03c81510fa6 0x16ac048800b002a 0xfc2b980ab10fa)) (q (w 0xde011821f02fe 0x2c5407181b904a1 0x87c08c85af007e 0x1cd2011c0370046) (w 0x284422f403781a2 0x163c2a98555048e 0x21c444b88e704d2 0x1acc35c85cd11a6))) (q (q (w 0x93a03cc2a70d7e 0x9dc1ae40918b16 0x40601b871281ab 0x5460c281af00d1) (w 0x12c425a847d02e1 0x24340c341719442 0x215c19d8010830b 0xee40ae4011911a)) (q (w 0x175c4448a090152 0x182c33786c51232 0x22e424180110c36 0x9240a682a712da) (w 0x4b445a415d8b16 0x8c0ae8802825b 0x14cc1d741879066 0x9dc004804b0082)))) (q (q (q (w 0x1ec2298a0300d2 0x1c064841905de 0x11e441d8833080e 0x2912003c2490176) (w 0x204423d80a10bfe 0x20cc3ed80070097 0x12c42eb83950762 0x1e0c387f3029a)) (q (w 0x1f3c0d7c1530495 0x20ec3f980070dde 0x1e2eb83b1030e 0x1bbc0d780c90445) (w 0x175c1d8800702ca 0xfe2003c1871076 0x223412480110a9a 0x1c33780231006))) (q (q (w 0x5c60b88598800f 0x30c33c86bf0d96 0x3920c3c14d0b16 0x99c0348a030132) (w 0x4b40c480e102fa 0x200c203841908ae 0x11e441d88330046 0x1402540998192)) (q (w 0x1f6c04c87bb1066 0x5342588395000a 0x4042eb811703ce 0x2660648a508097) (w 0xec402586ef02ce 0x20cc0c3883b0bae 0x140808007098a 0x914018404b8f76))))) (q (q (q (q (w 0x2cac31185e3069a 0x2ba018c14d0cf2 0x4c0a9803b0112 0x5943778167035e) (w 0x12c1d884790fe6 0x20ec01885d70962 0x8c40184c5030e 0x1c08b814d1066)) (q (w 0x1e08087bb000a 0x1a642ed88571451 0x12c42c18a0b030a 0x1cd2009c3d90b16) (w 0x8c16d4007800e 0x34443d87368077 0x226068871e8097 0x1542d583350096))) (q (q (w 0x48a025c0070076 0x604034889f01ba 0x232c35740af8d5a 0x1bcc06480af0aca) (w 0xa3a06ec5710866 0x12c37e80dd07f6 0x1cda01dc0070076 0x80c09640dd81a2)) (q (w 0x1c382858b0492 0xb0447c41238046 0x24446484d70bde 0xdf416c80bf05ee) (w 0x166428a813906f2 0x183403c86f30a4e 0xa9c091819909fa 0x14262858b047a)))) (q (q (q (w 0x2c386870f0dfa 0x1c1401d8703000e 0x95201dc0230096 0xec47140918a3a) (w 0xd7a01dc0070096 0x1b6c2a180e70e8a 0x384177822709ae 0x15944658a6500d2)) (q (w 0x2fc034404b815e 0x29c0e981a70247 0x36a0b3c2490192 0x32405785651196) (w 0x1fdc01987270ae2 0x237c011833113e2 0x20340ae41a78046 0x1af4409415d90d2))) (q (q (w 0x80c2d589e302ba 0x2c20aec14d034e 0x21a40c389ff10e6 0x6e60648122830f) (w 0x10cc39b81db913e 0x8ec258881308f2 0x61c0a688370062 0x16ac26281a702ba)) (q (w 0x4b62c5812c82bb 0x92410185ab0f7a 0x69e01187ad000e 0x2bc2b288cb0245) (w 0x1c21985710192 0x1c002815d0e3e 0x11243d741f78076 0x8c0ae87ad03ee)))))) (q (q (q (q (q (w 0x576003803b000a 0x8c10181670e4d 0x7dc16988de83ef 0x7de01180710fca) (w 0x16ac09681670e6d 0x59e0fb82490406 0x7dc0b381871311 0x262c5494223898a)) (q (w 0x160c1d984190242 0x20dc01885d70962 0x13140c3814d052e 0x59c11185ab00ce) (w 0x574002800b03ee 0xd2018c0070076 0x2c3da84fd029a 0x1edc01187ad000e))) (q (q (w 0x1eac0d388db000a 0xec003815d0062 0x22442c18184800f 0x53430e86210b96) (w 0x260c02985da8063 0x8c0d640358242 0x1a201dc2490406 0x200a029c06d00ee)) (q (w 0x3fc384406d8b5e 0x34406c827480ef 0x1de0038077000e 0x272a06cc5af006d) (w 0x6640f1415d8b5e 0x61649a826282cf 0xee10189e30075 0x14c465823706bd)))) (q (q (q (w 0x2bc062856507aa 0x45c21980c90096 0x2c40b803b0332 0x12e0038571054e) (w 0x42057c6490309 0x183c2f987a902ea 0x9ac0ec41858c16 0x1ea20c3c5ef10ae)) (q (w 0x10942b28187008a 0x18240b3847905fe 0x9a4057855501ce 0x83c293818511ce) (w 0x8c3fc84c509fa 0x2c40b803b0332 0x20742b8858b054e 0x1caa01dc00700ee))) (q (q (w 0x207401d87e90096 0x20743328077000e 0x2043f4403b800e 0x218c2d280c5060a) (w 0x7b40f2804d0326 0x29c40f81d3054e 0x45c12482030b56 0x2c40b80230ff2)) (q (w 0x1844134404581e2 0x66407882a70097 0x2c40b80450cca 0x201c01180070ff2) (w 0x1dc003881d0076 0x3243ea80d48077 0x16bc1e9842f017e 0x462c58010808b))))) (q (q (q (q (w 0xefc35982610595 0x1d9428a864714b6 0xb6448d82350b7e 0xd0c1a282d705be) (w 0x137427084df05a2 0x1c00281930342 0x8c40180771066 0x18ec0ac404d8fe6)) (q (w 0x2be2cc86010272 0x2bc35c88971301 0x1494026826901da 0x131455d814113be) (w 0x1fcc419858b000e 0x182c498862f0bb6 0x8c20388030022 0x1dc124803b0b5e))) (q (q (w 0x11400886c5054e 0x16bc01182491006 0xec2d787350076 0x11601d85af1396) (w 0x80428d81b50135 0x2d4c2bd81a914de 0x92441784c1003a 0x7601d85af008a)) (q (w 0x1164df83290245 0x66a026c7410371 0xa9c43180ed0186 0xb044ca40d580ce) (w 0x162c4738555030e 0x1b2c0578aba81db 0x3b430585cd10ae 0x83c293852501aa)))) (q (q (q (w 0x66402687f309fa 0x162c2038007098a 0x8c40187351066 0x1dc01d85af003a) (w 0x1b2c1458aea81db 0x38406480c300d2 0x38626082a7025a 0x6544db8027063d)) (q (w 0x2fc28a806914ea 0x130401188e71222 0x72a013c1470af6 0x442f981750582) (w 0x64c013860b0c1e 0x324377804507ae 0x1fcc03380e10292 0x3b441783770af6))) (q (q (w 0x8c40188330e6a 0x7408b85af03ce 0x16bc4e580770076 0x1e1c4fc401d8076) (w 0x46c2c585db004f 0x7ec078819f008b 0x3b6078804a81c3 0x52437787cf059d)) (q (w 0xa9c076819301c2 0x38601188031066 0x92453785450001 0x46e06481508003) (w 0x404183530971 0x13040df811b14ce 0x11e40aa80e1105e 0x16bc408873503f6))))))))) (q (q (q (q (q (q (q (q (w 0x9a000c00507a6 0x27142d28657033e 0x3c42c582a7060a 0x73a013c1fb07ba) (w 0x1fcc013882f0982 0x16bc40188331022 0x1401182490002 0x603b803b003a)) (q (w 0x5e2013c19901d9 0x13d404d85590aba 0x64c025409b94ce 0x20bc260886f0136) (w 0x3c411682ff004e 0xa9c41988110e6a 0x74011800100da 0xec2d780770076))) (q (q (w 0x20c29789d2804f 0x11e41eb80cd02b6 0x7ec17f882f0dde 0x8b407881c70e32) (w 0x204422787f30e6a 0xa9c08b88031066 0x401385af0097 0x1dc01d801d0046)) (q (w 0x5b2000c03b02ba 0x1a6c514401d80ea 0x1ec42d787ba804f 0x2182000c0070002) (w 0x1e2df871110ee 0xd94013893b0995 0x25c416f82d9000e 0xf742c5828703d6)))) (q (q (q (w 0x1d743d0400780ce 0x1a2013c60d0a9e 0x5fc000403b8192 0x1d6011880280db) (w 0x48407182a30591 0x16bc40287f90222 0x101c1c780150b56 0xac3fe87c304ba)) (q (w 0x2ac4f187e500ce 0x8c03a82db00da 0x28b427240778002 0x2bc4034408380c2) (w 0x44424987410042 0x554021402184b2 0x6240484043809a 0x8ac11886ef04be))) (q (q (w 0x26a2026c06d0002 0x215c44885d7147e 0x8cc30d8621111a 0x1cd423c804d0586) (w 0x1f7400a8a2f1172 0x1dc01b87130b16 0x2074000802b105e 0x5c204dc2bf0123)) (q (w 0x17d442b88711122 0x3362c585ef0bda 0x7340e8801902f5 0x13142fe85e7019a) (w 0x28640c9809b00da 0x207404882a30552 0x101c1c7801501a6 0x6600087dd04ba))))) (q (q (q (q (w 0x6439a84930099 0x215c0578842809b 0x186c293852510e2 0x13416182330c32) (w 0x101c1c78015098a 0xac417858b04ba 0x13600c84a90002 0x13415180430e69)) (q (w 0x1b4000802b0032 0x442ed8a128033 0x54262817502f6 0x1cd2008c06d0002) (w 0x1bbc021c00f02a6 0x179c00881cb00c2 0x5426285fd019a 0x1f7412e8407071e))) (q (q (w 0x26c03680370e26 0x15fc088827b0552 0x1dc40e8a190326 0x34c04882a30056) (w 0xaf442c40118002 0xaa4008847913de 0x54262881d0122 0x10bc01040118002)) (q (w 0x6427e87f30022 0x4015882f00da 0x2b41e382a08023 0x7e4251800e8033) (w 0x1bbc0a981350572 0x1b401580d30462 0x86008883b0002 0x175c25883950035)))) (q (q (q (w 0x188444685cb1122 0x8413f861b0c3a 0x5401b87130e6a 0x412e8407071e) (w 0x39200dc077103a 0x401581bb0082 0x884072402180da 0x41400f81610042)) (q (w 0x34c0fc81110afe 0x128c02184a30002 0x6c151813503f2 0x4036802b01a6) (w 0x20ec2d680111076 0x4f412840118022 0x44400dc0e30002 0x4600080110156))) (q (q (w 0x2ac00d401f9022 0x17c098401b8002 0x7e000801f0036 0x1d408088c71039) (w 0x5540944037803e 0x60c07d81288087 0x9b413881810d5a 0x1360aa80010ab6)) (q (w 0x8ac11880990ddd 0xba4023803a80ef 0x1bba01dc00101a6 0xec07d800f0106) (w 0xa040c981550056 0x1b403b800101a6 0x1bbc11f8a50801f 0xa8c12884290192)))))) (q (q (q (q (q (w 0x3a023c06d0002 0x3e02683d3017e 0x11c00780bf1625 0x1a007c00107a6) (w 0x3ea003c06d098a 0x1de0218ad70d5a 0x11c05f813d1626 0x1c3f983d3001e)) (q (w 0x4015882f0fba 0x7c01b87351066 0x902003c10100ea 0x3ec021814303e6) (w 0x1b401580bf0076 0x4069828102aa 0x1da007c04d07a6 0x2fc589800f027a))) (q (q (w 0x13f43f983d3008e 0xdc4178735000e 0x40403680010056 0x15e41448968800f) (w 0x3f40a2400f8572 0x1a42a481270a36 0x14d40d8821b0442 0x415c80d31176)) (q (w 0x62405d80fc806f 0x34c45d817d0042 0x1ba2010c0010572 0xdc01dc181016a) (w 0xae401580210362 0x2c4a010c001001e 0x3c010810d0076 0x415c802b0e6a)))) (q (q (q (w 0x440808117089a 0x3e01180071076 0x1fcc03381eb0069 0x1b400a881d001e) (w 0x20bc03a83dd0202 0x7c41980010056 0x1e003883b0b5a 0x41c03480bf0e4d)) (q (w 0x1c011801b021a 0x96c00d400f8002 0x1c00a85af02d6 0x3e00f800f0002) (w 0x6c38b80bf0e6d 0x3c00080070b56 0x4fc09580968003 0x54c087809300d6))) (q (q (w 0x3e16080f6800f 0x6da008c05d0321 0x6e44683750622 0x406f8011014d) (w 0xf8430b890a8023 0x8141fb81770aaa 0xa9c55d86c5111a 0x257a00fc58b05ba)) (q (w 0x8bc0d9402187da 0x5342eb83910cde 0xae0a681c08047 0x18a411989a90a01) (w 0x8c1dc8a3b03de 0xa9c0a688b90b16 0x1bba011c02b0906 0x27f4502402b84de))))) (q (q (q (q (w 0x31c1b288af01f2 0xa9c01882c30b16 0x2540dc4031829a 0x82c3428582806f) (w 0x1a406b809c8077 0x11e23c8043800e 0x1bf40b28abb0d9a 0xdc064866f0d8a)) (q (w 0x1c2c38182dd124a 0x161c2198055085a 0x13600082030ae2 0x1760a682a712d9) (w 0x132035c2070961 0x1eca02ec37f00ba 0x1aa036c001006e 0x1743d6896f029a))) (q (q (w 0x15c42c3843310fa 0xdfc01b804d0406 0xec0de405d8002 0xcc25e84f90b16) (w 0x1c43fd87ff00fa 0xce0008037000a 0x24c40a085550ba9 0xd942e6887104d6)) (q (w 0x19e4337866d1656 0x162c164801301f2 0x1fac410814d054e 0x1002009c0011046) (w 0x4ec457867f117e 0x1b7a01dc4bd0b16 0x32401d80230086 0x10cc00587ef0fda)))) (q (q (q (w 0x1410185710b0e 0x2c4018406b806e 0x1ac16e89250d8a 0x10cc01b80050026) (w 0x161c02680330016 0x11e4101887d0ae2 0xdfc02e847d0906 0x71402186d88027)) (q (w 0x13e406489250c5e 0x1eb43da87ab12de 0x17423c801300da 0x161c219804d006e) (w 0x80c005857110fa 0x28da009c00106fe 0x7a41ea886715ca 0x8c371803382a6))) (q (q (w 0x32401d87e700f6 0x22e44b684830062 0x2c15380850fee 0x1c1c0a6880d0f8e) (w 0xdfc1068809066a 0x4cc0dc40238002 0xee2c58a2f0546 0x27c098825101c5)) (q (w 0x8c3d7810900be 0x1c92009c37f0026 0x1c9c398872d0062 0x25b423e84830de6) (w 0x9740028acf054e 0x4c43e80550002 0x80c2b885870866 0x4396402386fe))))))) (q (q (q (q (q (q (w 0x1c9c19187248063 0x1b140a040438962 0x1cbc16e892516ba 0x1c9c39280c70e42) (w 0x2c08980310086 0x161c011838f0866 0x80c2b8887d00aa 0x4ba011c01306fe)) (q (w 0x1ca2026c27d0356 0x6a009c0130046 0x2b1c054402390e2 0x186c2ed86c51232) (w 0x17616e858b124a 0x249436280471575 0x1ec402e80c50192 0x1543848819006e))) (q (q (w 0x1fa443e87f905ba 0x15c410185870866 0x41bf8815100e 0x1bca009c0130e56) (w 0x40b180478682 0xdfc009887d00bb 0xfcc2ff406b810a 0x1b141238379024a)) (q (w 0x126c421890b15ea 0x17940ed84790942 0x66438784330c02 0x149427d858b0276) (w 0x1c34153870b0d22 0xdfc00580130682 0x1447088e50002 0x4c05581630682)))) (q (q (q (w 0x161c000837f00d6 0x1b61bf84330ae2 0x10cc036805d0b0d 0x1761bf85710026) (w 0x4c02e83410db9 0x145c129405d8002 0x1c3c03c8225003e 0x66401385250a4e)) (q (w 0x4153870b09f6 0x1bf4470870d00db 0x2ac0b18341000a 0x1ac009837f0016) (w 0x1b203ac00100ba 0xdfc005870d0dfe 0x400983410e0a 0x4dc010801880db))) (q (q (w 0xec411c808d0052 0xf402480410d9a 0x12d415782510376 0x38c0cb811f00ca) (w 0x444317866f08f2 0x13ec2b889250076 0x1c34382870b05ba 0x44c37e80010016)) (q (w 0x4c1bf834100da 0x1ac02e807501a2 0x402340198002 0xdfc009801900aa) (w 0x314030851e8033 0x6e2010c7090dca 0xa621983d514d6 0x161420e810f0371))))) (q (q (q (q (w 0x139c00f82ff08f2 0x8401487e905ba 0x1fe427d88190f96 0x3443848815010a) (w 0x2ac3d88199054e 0xdfc0058019102e 0x265200fc0010026 0x35449282c10bde)) (q (w 0x149401487e905ba 0x13ec40c80270042 0x1c2404287f9102a 0x205c0cc82a701a2) (w 0x4c1bf800b0032 0xa8c01140218002 0x48407185db0bb2 0xdfc40c87cb0222))) (q (q (w 0x20540098067002a 0x1ec44f187e90002 0x344384801f0042 0x641bf80850ff2) (w 0x22a00cc0190e56 0x644038013066a 0x441340138002 0x1bc0d58a3c8033)) (q (w 0x21425686f2803f 0x8e00989f10043 0xbd4068887b0e4d 0x4a014c013004f) (w 0x8e011802913e2 0x25d2014c1d505cd 0x15cc01f888501ea 0x1c3437e82b101a6)))) (q (q (q (w 0x80c00584810e16 0x68a01ec4ad0002 0x17ac363802f0d16 0xa8c2ff8843025e) (w 0x22140c584bd031a 0x1cbc39884f9060a 0xc442d87210e4a 0x21438f80d30ae6)) (q (w 0x2c240814d0052 0x4c01e858b0406 0x1bf2014c02306fe 0x111c379402f8112) (w 0xbc00a803f0076 0x1ed44d887aa805f 0xc201ec0010f66 0xf400a803b0086))) (q (q (w 0xb6c0058481005e 0xc646387ac805f 0x80c06d810d00e5 0xc40b582e10ae6) (w 0x4c0178407029a 0x8e1bf80230052 0x19b2014c14d053d 0x12044d484b10566)) (q (w 0x237400b82b4807b 0xe6c1cb806900a2 0x20bc32a80b90afa 0x216c3ee863f007a) (w 0x27c43dd80d3029a 0x42c58481104e 0x17f42f280cb0fc6 0x20cc01482a30ece)))))) (q (q (q (q (q (w 0x5e2408735029a 0x5c014c0a5111d 0xb1c0098481029a 0x228c40140178046) (w 0x4c24080170202 0x179401e86c0802f 0x1ed442d896d0ece 0x162c00287b30f6e)) (q (w 0x4240814d13e2 0x4c005843b007e 0x1cbc398802c807b 0xf404287250e42) (w 0x2c01180130042 0x9c0174021802e 0x8e00980170042 0xc40b5803b0e4d))) (q (q (w 0x4c24089f1029a 0x5e01080170046 0x21c413282b704d1 0x5c13a80f110a6) (w 0x9d2010c2a70026 0x8e00b801310be 0x9cc011808504ad 0x2c40b80210bb2)) (q (w 0x9f2011c58b002e 0x234c4e88193162a 0x34c00b88150026 0x34c02640278002) (w 0x2ac00b8119162a 0x1024421402d8ae6 0x38c13e82a30326 0x15cc05580d301ce)))) (q (q (q (w 0x9a017c87111a6 0x205c2b980ab00be 0x482013c0170016 0x1fa403380270bb2) (w 0x542b9802d0cba 0x207401187b10156 0x27e2011c01704ea 0x20643e58027906a)) (q (w 0x8c3fc801307ba 0xb60008017102a 0xb40a0819f15a5 0x840fd82a70c92) (w 0x3c440e800b102e 0x4c00b858b04ea 0x2ac06081088043 0x843d8881d0ae6))) (q (q (w 0x114422402d802e 0x213c4388141005e 0x5425e88190f96 0x1fe413a80210f62) (w 0xb427d80130046 0x205440e800b102e 0x1802017c001002e 0x252c5098051043a)) (q (w 0xbc30c85d90c92 0x1f2c13a8015005a 0x4c01187f91032 0x4e00b80210f62) (w 0xe7a00bc0010146 0x3403486eb062e 0x10bc0aa80c915ba 0x36000874107a6))))) (q (q (q (q (w 0x4a010c5af0025 0x8e00980ff01b2 0x1e00e800700d1 0x78439a84930019) (w 0x18c3c8401d8026 0xb63f9880305ba 0x1e0648493000d 0x1c37781490059)) (q (w 0x1cd400e8013010a 0xff2016c0170046 0x3a017c0c30ca6 0x1407489250bde) (w 0x3e16e802f04ba 0x1b2c2e685e30485 0x2b7c02d811c805f 0x6c30585db04d2))) (q (q (w 0x12a4401800f005e 0xa9c41980050026 0x1fcc016821f04ba 0x16bc00b8023003a) (w 0x10bc0d2400f8026 0x77200dc1550926 0xdc00d87f300ce 0x5400984271006)) (q (w 0x3c2d787350f76 0x3e00b80230026 0x1bbc03181490f21 0x1fcc27f82dd000e) (w 0x2144018493001a 0x3c00b80230026 0x1e00985af0e6a 0x1e00380211021)))) (q (q (q (w 0x994134828d13bd 0x277a006c85310e2 0x21c4132826909c2 0x1924013400f90a6) (w 0x3c400b813b001e 0x7ec1ee858b054e 0x8240af401b800e 0xf5c0f481df0a92)) (q (w 0x52417f86ef09e6 0x281410b89190b4a 0x1cd44ef852302de 0x18640fd8485090e) (w 0x20bc00686b30e8e 0xa9c41987dd0036 0x200c03787bb01e2 0x1c080858b043e))) (q (q (w 0x7600080170026 0x2a5c0ce89610625 0x173447e8269115e 0x189400e86cb0d8e) (w 0x1acc32487470c7a 0x121400d882f001a 0x200c1ee81fb090e 0x3c43ee8833043e)) (q (w 0x1c00b858b054e 0x76080806f0f76 0x8626e84db0b49 0x1b2c4fc85cd0179) (w 0x1acc3a380211112 0x162c15380f1001e 0x3e00381fb002e 0x18f431489610a01)))))))) (q (q (q (q (q (w 0x3435986490e8e 0x121c242800f105e 0x7410f880303f6 0x1eec07882a70b16) (w 0x404003801700de 0x6a00ec7dd1066 0x2424108400f801e 0xf4c04c401b940a)) (q (w 0x1fca010c6ef03d2 0x24640a4802112c2 0x1cd400989f90036 0x1d1c324861903f6) (w 0x3c417800d0d66 0x3c415388330fba 0x4042c5821f1006 0x6e2006c017000e))) (q (q (w 0x9340dc400f803e 0x27c05f81691626 0x1eec069800f04a2 0x3600e8735001a) (w 0x26411c823f0021 0x12c1e987190dde 0xa9c0f38735010a 0x45c00684070026)) (q (w 0x1c08087bb01e2 0x284c0288172801f 0x1b1c2f188fd0bfa 0x4601488430d96) (w 0x32458981f514a1 0x1bbc0088479017e 0x543ee88330852 0x6e00983d30e6a)))) (q (q (q (w 0x16f4172898d1425 0x173c1ee80ef01d6 0x5c00383dd0ece 0x7fc2888306803b) (w 0x12143f984ff00ce 0x10a4008801b090e 0x200c1ee858b003a 0x4040078015043e)) (q (w 0x12a400688330fba 0x16bc00380170026 0x3601c80078026 0x20ec4088229025d) (w 0xc34006400f800e 0x223430085c7043a 0x4625e888d1372 0x171c33783990019))) (q (q (w 0x53425e81c90022 0xd6405f8276801b 0xed420c83bd05ae 0x224425885d70762) (w 0x1a24347888d0622 0x46003807b029a 0xcc40a689db0019 0xef42638a5a801b)) (q (w 0xc4442b888d0832 0xa944c94013800e 0x175c1da8012802f 0x178c33c80138962) (w 0x26e410e87cd009e 0x5c2fe8601111a 0x1f34027401b829a 0x6c2ed8057048a))))) (q (q (q (q (w 0x53400b86010bfa 0x18844488012802f 0x4400680170c36 0x1406482850dde) (w 0x200c0a688111066 0x6408087bb001e 0x1cd4003883b0886 0x17c41dd802a801b)) (q (w 0x943f980c90296 0x214401845105ba 0x204441d811709b2 0x12a400c87f309f2) (w 0x1c080800d029a 0x1c41d84430e6a 0x11fc1da8920801b 0x53457b88ae801f))) (q (q (w 0x2840078011854a 0x5f2009c14d01e2 0x54c14880b303fa 0x211c00986ef0f9e) (w 0x16b440e814d1522 0x3c441d8833000a 0x1c00687bb0202 0x4405040138e6a)) (q (w 0x11fc0a680f11522 0x24f2008c3dd11da 0x8ec401401781e2 0x4043dd800d0026) (w 0x207400389ca8027 0x87c40140138026 0x6400987f3081e 0x343dd810101e2)))) (q (q (q (w 0x20ec03781d6801b 0x1cd2006c007001a 0xe00680030372 0x862006c0870371) (w 0x45c0068451017e 0x20bc2d6821f0202 0x1c41d88110006 0x8ec038400d8e6a)) (q (w 0x1eec0068101043e 0x3600386510006 0x3441d818f105d 0x372001c0070006) (w 0x1c006c715000e 0x1cda009c0030b56 0x1c5a64019810a 0xca00dc0030b56))) (q (q (w 0x4439b86f10102 0xfd4002808f1026 0x2c00988370036 0x1c00087bd0006) (w 0x138c19b80348023 0x724350852b09d2 0x19bc34480f90bae 0x33c492861b0bb6)) (q (w 0x4439187f509f2 0x20dc4188829097a 0x14001800b0f7a 0x1c00d8013029a) (w 0x1600185ab0002 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,2031656),(2,12214607912),(3,127),(4,14631420108),(5,2040039),(6,17046683672),(7,31133418915283601339891729),(10,1499169),(11,3579060210201981804569),(12,17047396478),(13,688168),(27,118209782194216),(31,16711876791),(41,110510717673609),(44,31133566403654604560670725),(47,16711606405),(57,74356354326180272301727784),(65,3837138962656239230993),(91,9371851293243634425982),(92,1040435979809603719),(99,3726679198787596525600),(100,1286291),(104,1286297),(105,1499315),(121,14647106643980540108804),(128,2031640),(129,1950111970804293657),(132,16711606436),(133,14942785995908504469570),(138,17114259609),(171,186922815889476),(200,1026915284114505769),(215,1148532264726044808),(220,1286278),(225,3800484190580992712745),(228,108210667240147478122979360),(248,567511831393255470),(257,16711622696),(265,1148544912465666238),(285,436896998315450393),(342,59485508650031222471748629415198269506),(373,2089173),(392,229254953082957),(416,1026874047126118425),(586,27985109077),(629,139654687866976),(635,13208364209366676987945),(661,1648386740299874350),(712,1148553160883396798),(753,3547417),(766,26575978542),(769,27448393774),(802,176473763946504),(832,13245230645675735433224),(861,7416370328338242347144),(913,9371972920119111884869),(1024,1441205211233591313),(1111,3911115110478942584878),(1170,27985092676),(1249,436900846740611104),(1314,222108462866487),(1322,10331293683938851291161),(1352,436899197472735254),(1422,1441182120482775072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x142d5800709d5 0x1cc0dc40058006 0xc00285730406 0x4408681b88023) (w 0x1c3fa8737000a 0x1cda008c0030b56 0x12c41568813006e 0x31c492866f0d12)) (q (w 0x1c8c3f08005002a 0x2c418801b0662 0x1c00888290006 0x1600185ab0002) (w 0x1440f85af0005 0xe00185ab000e 0x200a002c0071075 0x14c0d740118b56))) (q (q (w 0x44402401387aa 0xbac00380188023 0xa008c0070022 0xd0440e4019963a) (w 0x6e08080030002 0x22bc27b83110d11 0x44548800f0a56 0x162007c0070006)) (q (w 0x1a8400780f305ca 0x53c00c86030bfa 0x6ba007c0110006 0x186a00cc07f07aa) (w 0x44007801d892a 0x7e4e18010801f 0x1644109810b0011 0x262ba82a3148a)))) (q (q (q (w 0x11fc004801d0585 0x20bc296801f08f6 0x1bbc118814f001e 0x1f7441388330032) (w 0x400880030e26 0x207400d87f30e6a 0xf7400b80050f76 0x443dd881d0036)) (q (w 0x34408187128013 0x6c0ab86530e6a 0x209c3dd800905ba 0x260008011103a) (w 0x7c410a86810391 0xc03082311002 0x854041400f800e 0xc118880103e2))) (q (q (w 0x3240094017800e 0x1bbc00e80168027 0x1c4c12e88330026 0x6e2009c011022a) (w 0x13ec41780d30172 0x2439a82b90026 0x1fcc00d8827103a 0x4e0008003000a)) (q (w 0x178c08a8a550e25 0x5400d81570ca6 0x209c16e83310012 0xc00880050026) (w 0x1600285ad0002 0x1c20383410019 0x1c27580010006 0x16ac0024009800a))))) (q (q (w 0x8ec00640098012 0x4400380091026 0x184322800e801b 0x3e001801509f6) (w 0x3240c880b70d75 0x1c0a9810900be 0x1cda009c0010006 0x3c3788013000e)) (q (w 0x1ef401f84470e2a 0x207c0e187f5001a 0x20dc41488311026 0x4400280090016) (w 0x16ac00080070006 0x16bc0024001800a 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2752651 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4119,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),Z2154,Z3524⟩,⟨Z186,Z1393,Z2388,Z3778⟩,⟨(R u79 Z545 79),Z1770,(R (R Z2672 u56 56) u60 60),Z3927⟩,⟨Z923,(R u37 Z1911 37),(R u128 Z3084 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2220,Z3618⟩,⟨Z372,(R Z1496 u94 94),(R u79 Z2426 79),Z3825⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1801,(R Z2804 u126 126),(R Z3947 u14 14)⟩,⟨Z956,(R u101 Z1986 101),(R (R Z3234 u59 59) u64 64),(R Z4045 u26 26)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1227 120),Z2266,Z3670⟩,⟨(R u65 Z450 65),(R u32 (R u30 Z1620 30) 32),(R u121 Z2516 121),Z3880⟩,⟨(R u79 Z773 79),(R Z1840 u44 44),(R u128 (R u120 Z2894 120) 128),Z3985⟩,⟨Z990,Z2042,Z3328,Z4080⟩⟩,⟨⟨Z158,Z1355,(R u101 Z2316 101),Z3733⟩,⟨(R u74 Z505 74),Z1728,Z2613,Z3907⟩,⟨(R Z829 u96 96),(R u37 Z1875 37),(R u121 Z2939 121),Z4004⟩,⟨Z1029,(R u57 Z2074 57),Z3437,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),Z2188,Z3572⟩,⟨Z284,Z1429,(R Z2404 u15 15),Z3786⟩,⟨(R u79 Z551 79),Z1775,(R u37 (R u21 Z2719 21) 37),Z3931⟩,⟨Z927,(R u101 Z1937 101),Z3105,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4147,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1171 85),Z2251,Z3645⟩,⟨Z400,(R u32 Z1562 32),Z2435,Z3840⟩,⟨(R u79 Z647 79),Z1811,(R Z2829 u56 56),(R Z3951 u14 14)⟩,⟨Z969,(R u101 Z1996 101),Z3263,Z4052⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1256 u26 26) u29 29),Z2270,Z3707⟩,⟨(R u74 Z491 74),(R u37 (R u1 Z1672 1) 37),Z2560,Z3885⟩,⟨(R u32 Z794 32),Z1845,(R u120 (R Z2908 u116 116) 120),Z3992⟩,⟨Z1008,Z2048,Z3335,Z4084⟩⟩,⟨⟨Z172,(R (R Z1366 u28 28) u59 59),Z2359,Z3756⟩,⟨Z515,Z1750,(R Z2619 u59 59),Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R u121 Z2944 121),(R Z4011 u60 60)⟩,⟨(R Z1039 u116 116),(R u121 Z2096 121),Z3496,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4130 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),Z3578⟩,⟨Z300,Z1436,Z2413,Z3792⟩,⟨(R u79 Z557 79),Z1787,(R u101 (R u85 Z2745 85) 101),Z3935⟩,⟨Z932,Z1958,(R u121 Z3143 121),(R Z4037 u26 26)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4153,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1199 32),Z2255,Z3654⟩,⟨Z404,Z1592,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3868⟩,⟨Z701,Z1818,(R u120 Z2839 120),(R Z3955 u14 14)⟩,⟨Z979,Z2011,(R u128 (R (R Z3313 u96 96) u126 126) 128),Z4056⟩⟩,⟨⟨Z149,(R u121 Z1274 121),Z2275,Z3713⟩,⟨(R u74 Z497 74),(R u101 (R u65 Z1698 65) 101),(R (R Z2588 u116 116) u122 122),Z3898⟩,⟨(R u79 Z804 79),Z1855,(R u57 Z2926 57),Z3996⟩,⟨(R Z1014 u28 28),(R u120 Z2053 120),Z3399,Z4088⟩⟩,⟨⟨Z176,Z1377,(R Z2376 u126 126),Z3760⟩,⟨Z522,Z1755,(R Z2642 u116 116),Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R u121 Z3028 121),(R Z4017 u26 26)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R u121 Z2109 121),Z3510,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4135,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2207,Z3614⟩,⟨(R u79 Z343 79),(R u85 Z1487 85),Z2420,Z3816⟩,⟨(R (R Z587 u10 10) u44 44),Z1797,(R (R Z2776 u22 22) u56 56),(R Z3942 u14 14)⟩,⟨Z945,(R u37 Z1969 37),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4041 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4161,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1218 120),Z2261,Z3661⟩,⟨(R u74 (R u65 Z441 65) 74),(R u79 Z1598 79),Z2483,Z3876⟩,⟨(R Z721 u94 94),Z1830,Z2851,Z3981⟩,⟨Z984,Z2026,Z3322,Z4060⟩⟩,⟨⟨Z153,(R u74 Z1328 74),(R Z2299 u46 46),Z3719⟩,⟨(R u74 Z501 74),Z1723,Z2594,Z3902⟩,⟨(R u79 Z810 79),(R Z1867 u116 116),(R u121 Z2935 121),Z4000⟩,⟨Z1018,Z2059,Z3432,Z4093⟩⟩,⟨⟨Z182,Z1389,Z2382,Z3764⟩,⟨(R Z538 u15 15),Z1761,Z2650,Z3922⟩,⟨(R (R Z904 u22 22) u26 26),Z1905,(R u121 Z3038 121),Z4022⟩,⟨(R u85 Z1066 85),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3517,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4121 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u74 Z2158 74),Z3525⟩,⟨Z187,Z1422,Z2390,Z3780⟩,⟨Z546,Z1771,Z2700,Z3928⟩,⟨Z924,(R u101 Z1932 101),(R u128 Z3085 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2221,Z3619⟩,⟨Z378,Z1553,(R u79 Z2427 79),Z3830⟩,⟨Z616,Z1808,Z2806,(R Z3948 u14 14)⟩,⟨Z957,(R u101 Z1987 101),(R (R Z3236 u59 59) u64 64),(R (R Z4047 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),Z2267,Z3689⟩,⟨(R u74 Z486 74),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2537,Z3881⟩,⟨(R u79 Z775 79),(R Z1842 u44 44),(R u128 (R u120 Z2899 120) 128),Z3986⟩,⟨Z992,(R u120 Z2043 120),Z3331,Z4081⟩⟩,⟨⟨Z159,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3735⟩,⟨(R u74 Z507 74),Z1729,(R Z2615 u59 59),Z3908⟩,⟨Z830,(R u37 Z1879 37),(R u121 Z2940 121),Z4006⟩,⟨Z1036,(R u57 Z2076 57),Z3439,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1128 u94 94),(R (R Z2191 u44 44) u59 59),Z3574⟩,⟨Z285,Z1430,(R Z2408 u15 15),Z3787⟩,⟨Z554,Z1782,(R u37 (R u21 Z2720 21) 37),Z3932⟩,⟨Z929,(R u101 Z1938 101),(R u62 (R u57 Z3106 57) 62),Z4033⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4148,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1182,Z2252,Z3651⟩,⟨Z401,Z1571,Z2444,Z3854⟩,⟨(R u79 Z648 79),Z1813,(R Z2830 u56 56),(R Z3952 u14 14)⟩,⟨Z970,(R u101 Z1997 101),(R u128 (R u120 Z3295 120) 128),Z4053⟩⟩,⟨⟨Z139,(R u121 Z1265 121),Z2271,Z3708⟩,⟨(R u74 Z492 74),(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58),Z3886⟩,⟨Z795,Z1848,(R u57 Z2923 57),Z3993⟩,⟨(R Z1010 u28 28),(R u120 Z2049 120),Z3337,Z4085⟩⟩,⟨⟨Z173,Z1369,Z2362,Z3757⟩,⟨Z516,Z1751,Z2636,Z3912⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),(R Z4012 u60 60)⟩,⟨(R Z1040 u116 116),(R u121 Z2100 121),Z3505,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),Z2198,Z3579⟩,⟨(R u79 Z331 79),Z1440,(R u79 Z2415 79),Z3794⟩,⟨Z558,Z1788,(R u101 (R u85 Z2746 85) 101),(R Z3937 u60 60)⟩,⟨Z936,(R u37 Z1959 37),(R u121 Z3144 121),(R Z4038 u26 26)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1205 u22 22) u56 56),Z2257,Z3656⟩,⟨Z405,(R u79 Z1595 79),(R (R Z2460 u44 44) u64 64),Z3873⟩,⟨(R u74 Z702 74),Z1819,(R u120 Z2840 120),(R Z3956 u14 14)⟩,⟨Z980,Z2016,Z3318,Z4057⟩⟩,⟨⟨Z150,(R u121 Z1277 121),Z2276,Z3715⟩,⟨(R u74 Z498 74),(R u101 (R u65 Z1703 65) 101),(R (R Z2589 u116 116) u122 122),Z3899⟩,⟨(R u79 Z805 79),Z1859,(R u57 Z2927 57),Z3997⟩,⟨(R Z1015 u28 28),(R u120 Z2054 120),Z3425,Z4089⟩⟩,⟨⟨Z177,Z1378,(R Z2378 u126 126),Z3761⟩,⟨Z528,Z1757,(R Z2643 u116 116),(R Z3918 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R u121 Z3029 121),Z4018⟩,⟨(R u85 Z1060 85),Z2112,Z3512,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4136,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2217,Z3615⟩,⟨(R u79 Z344 79),(R u85 Z1488 85),(R u79 Z2421 79),Z3817⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1798,(R u120 Z2791 120),(R Z3943 u14 14)⟩,⟨Z946,(R u37 Z1970 37),Z3211,(R Z4042 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4166 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,Z2263,Z3663⟩,⟨(R u65 Z443 65),(R u79 Z1599 79),Z2488,Z3877⟩,⟨(R u79 Z764 79),Z1831,Z2858,Z3982⟩,⟨Z985,Z2029,Z3323,(R Z4062 u60 60)⟩⟩,⟨⟨Z155,(R (R Z1336 u94 94) u122 122),(R u101 Z2304 101),Z3721⟩,⟨(R u74 Z502 74),Z1724,Z2600,Z3904⟩,⟨(R u79 Z812 79),(R Z1868 u116 116),(R u121 Z2936 121),Z4001⟩,⟨Z1020,Z2064,Z3433,Z4094⟩⟩,⟨⟨Z183,Z1390,Z2383,Z3774⟩,⟨(R u79 Z539 79),Z1762,Z2651,(R Z3923 u26 26)⟩,⟨(R (R Z908 u22 22) u26 26),(R u37 Z1906 37),(R u121 Z3039 121),Z4023⟩,⟨(R u85 Z1068 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3519,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R Z2164 u122 122),Z3545⟩,⟨Z188,Z1423,Z2394,Z3782⟩,⟨Z548,Z1773,(R u37 (R u21 Z2710 21) 37),Z3929⟩,⟨Z925,(R u101 Z1933 101),(R u128 Z3097 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2222,Z3620⟩,⟨Z386,(R u32 Z1558 32),(R u79 Z2428 79),Z3833⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),Z1809,Z2823,(R Z3949 u14 14)⟩,⟨Z967,(R u101 Z1988 101),(R u128 Z3240 128),(R Z4049 u26 26)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2268,Z3690⟩,⟨(R u74 Z488 74),Z1659,Z2541,Z3882⟩,⟨(R u79 Z776 79),(R Z1843 u44 44),(R u128 (R u120 Z2900 120) 128),Z3990⟩,⟨Z996,Z2044,Z3333,Z4082⟩⟩,⟨⟨Z160,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3752⟩,⟨(R u74 Z509 74),Z1732,(R Z2616 u59 59),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4007⟩,⟨(R Z1037 u116 116),(R u57 Z2080 57),Z3447,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R (R Z2193 u44 44) u59 59),Z3575⟩,⟨Z287,Z1434,Z2409,Z3789⟩,⟨(R u79 Z555 79),Z1784,(R u101 (R u85 Z2736 85) 101),Z3933⟩,⟨Z930,(R u101 Z1941 101),(R u62 (R u57 Z3111 57) 62),(R Z4034 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1187 32),Z2253,Z3652⟩,⟨Z402,(R (R Z1579 u15 15) u29 29),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3861⟩,⟨(R Z669 u69 69),Z1814,(R u120 Z2837 120),(R Z3953 u14 14)⟩,⟨Z971,(R u101 Z2000 101),(R u128 (R u120 Z3298 120) 128),Z4054⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2272,Z3710⟩,⟨(R u74 Z495 74),(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58),Z3895⟩,⟨(R u32 Z796 32),Z1849,(R u57 Z2924 57),Z3994⟩,⟨(R Z1011 u28 28),Z2050,Z3339,Z4086⟩⟩,⟨⟨Z174,Z1374,Z2370,Z3758⟩,⟨Z520,Z1752,Z2639,Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R u121 Z3026 121),Z4015⟩,⟨(R Z1041 u116 116),(R u121 Z2102 121),Z3508,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),Z2201,Z3610⟩,⟨(R u79 Z334 79),(R Z1441 u96 96),(R u79 Z2417 79),Z3795⟩,⟨Z562,Z1791,Z2753,Z3939⟩,⟨Z941,(R u37 Z1960 37),(R u121 Z3150 121),(R Z4039 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4157 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1214,Z2258,Z3658⟩,⟨(R u1 Z421 1),(R u79 Z1596 79),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3874⟩,⟨(R u74 Z708 74),Z1824,(R u120 Z2841 120),(R (R Z3958 u14 14) u60 60)⟩,⟨Z982,Z2020,Z3320,Z4058⟩⟩,⟨⟨Z151,Z1282,(R u37 Z2287 37),Z3716⟩,⟨(R u74 Z499 74),(R u101 (R u65 Z1704 65) 101),(R (R Z2591 u116 116) u122 122),Z3900⟩,⟨(R u79 Z807 79),(R Z1865 u116 116),(R u57 Z2928 57),Z3998⟩,⟨Z1016,(R u120 Z2056 120),Z3427,Z4090⟩⟩,⟨⟨Z179,Z1384,(R Z2379 u126 126),Z3762⟩,⟨Z532,Z1758,(R Z2644 u116 116),Z3920⟩,⟨Z883,(R u101 Z1901 101),(R u121 Z3036 121),Z4020⟩,⟨(R u85 Z1064 85),Z2117,Z3514,Z4113⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4138 u60 60),(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1157 85),Z2218,Z3616⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),(R u79 Z2424 79),Z3820⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1799,(R u120 Z2792 120),(R (R Z3944 u14 14) u26 26)⟩,⟨Z953,(R u37 Z1972 37),(R (R Z3232 u59 59) u64 64),(R Z4043 u26 26)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1221 120),Z2264,Z3665⟩,⟨(R u65 Z447 65),(R Z1601 u96 96),(R u57 Z2490 57),Z3878⟩,⟨(R u79 Z771 79),Z1837,(R u128 (R u120 Z2887 120) 128),(R Z3983 u26 26)⟩,⟨Z988,(R Z2034 u56 56),Z3325,Z4064⟩⟩,⟨⟨Z156,Z1341,(R u101 Z2307 101),Z3722⟩,⟨(R u74 Z503 74),Z1726,Z2601,Z3905⟩,⟨Z814,(R Z1869 u116 116),(R u121 Z2937 121),Z4002⟩,⟨Z1021,(R u57 Z2067 57),Z3434,(R Z4097 u60 60)⟩⟩,⟨⟨Z184,Z1391,Z2385,Z3775⟩,⟨(R u79 Z543 79),Z1763,Z2657,Z3924⟩,⟨Z920,(R u37 Z1908 37),(R u121 Z3040 121),Z4024⟩,⟨(R u85 Z1069 85),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3521,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),Z2170,Z3557⟩,⟨Z191,Z1424,Z2399,Z3784⟩,⟨(R u79 Z550 79),Z1774,(R u37 (R u21 Z2716 21) 37),Z3930⟩,⟨Z926,(R u101 Z1936 101),(R (R Z3102 u116 116) u122 122),Z4029⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4145 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),Z2250,Z3644⟩,⟨Z388,(R u32 Z1560 32),Z2429,Z3835⟩,⟨(R u79 Z645 79),Z1810,Z2824,(R Z3950 u14 14)⟩,⟨Z968,(R u101 Z1995 101),(R u128 Z3246 128),Z4051⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),Z2269,Z3696⟩,⟨(R u74 Z489 74),(R u37 (R u1 Z1666 1) 37),Z2553,Z3883⟩,⟨Z777,(R Z1844 u44 44),(R u128 (R u120 Z2905 120) 128),Z3991⟩,⟨Z999,(R u120 Z2047 120),Z3334,Z4083⟩⟩,⟨⟨Z161,(R (R Z1365 u28 28) u59 59),Z2325,Z3755⟩,⟨Z512,Z1749,(R Z2618 u59 59),Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u121 Z2943 121),Z4008⟩,⟨(R Z1038 u116 116),(R u121 Z2093 121),Z3491,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3577⟩,⟨Z288,Z1435,(R u79 Z2412 79),Z3791⟩,⟨(R u79 Z556 79),Z1785,(R u101 (R u85 Z2742 85) 101),Z3934⟩,⟨Z931,Z1957,(R u57 Z3117 57),(R Z4036 u26 26)⟩⟩,⟨⟨⟨Z88,(R Z4151 u60 60),Z88,Z88⟩,(R u32 Z1190 32),Z2254,Z3653⟩,⟨Z403,(R u79 Z1591 79),(R (R Z2457 u44 44) u46 46),Z3866⟩,⟨(R u74 Z698 74),Z1817,(R u120 Z2838 120),(R Z3954 u14 14)⟩,⟨Z972,Z2009,(R u128 (R u120 Z3307 120) 128),Z4055⟩⟩,⟨⟨Z146,(R u121 Z1271 121),Z2273,Z3712⟩,⟨(R u74 Z496 74),(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58),(R Z3896 u14 14)⟩,⟨(R u32 Z797 32),Z1853,(R u57 Z2925 57),Z3995⟩,⟨(R Z1013 u28 28),Z2052,Z3341,Z4087⟩⟩,⟨⟨Z175,Z1375,Z2373,Z3759⟩,⟨Z521,Z1754,(R Z2641 u116 116),(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u121 Z3027 121),Z4016⟩,⟨(R u21 Z1052 21),(R u121 Z2106 121),Z3509,Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u21 Z1142 21),Z2205,Z3613⟩,⟨(R u79 Z335 79),(R Z1445 u96 96),(R u79 Z2418 79),Z3810⟩,⟨Z565,Z1796,(R u62 Z2770 62),(R Z3941 u14 14)⟩,⟨Z944,(R u37 Z1961 37),(R Z3155 u126 126),(R Z4040 u26 26)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1215 120),Z2259,Z3660⟩,⟨(R u74 (R u65 Z434 65) 74),Z1597,(R u128 Z2475 128),Z3875⟩,⟨(R u74 Z710 74),Z1825,Z2849,(R Z3960 u14 14)⟩,⟨Z983,Z2022,Z3321,Z4059⟩⟩,⟨⟨Z152,Z1316,(R u37 Z2290 37),Z3718⟩,⟨(R u74 Z500 74),Z1712,(R (R Z2593 u116 116) u122 122),(R Z3901 u26 26)⟩,⟨(R u79 Z808 79),Z1866,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨Z1017,(R u120 Z2057 120),Z3430,Z4092⟩⟩,⟨⟨Z180,Z1388,(R Z2381 u126 126),Z3763⟩,⟨(R Z534 u15 15),Z1760,(R Z2645 u116 116),Z3921⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121),Z4021⟩,⟨(R u85 Z1065 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3515,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4140,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1166 85),Z2219,Z3617⟩,⟨Z353,(R u85 Z1493 85),Z2425,Z3823⟩,⟨(R (R Z590 u28 28) u44 44),Z1800,(R u120 Z2795 120),(R Z3945 u14 14)⟩,⟨Z954,(R u101 Z1985 101),(R (R Z3233 u59 59) u64 64),(R Z4044 u26 26)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1224 120),Z2265,Z3668⟩,⟨(R u65 Z449 65),(R u32 (R u30 Z1608 30) 32),Z2511,Z3879⟩,⟨(R u79 Z772 79),(R Z1839 u44 44),(R u128 (R u120 Z2893 120) 128),(R Z3984 u26 26)⟩,⟨Z989,(R Z2035 u56 56),Z3327,Z4079⟩⟩,⟨⟨Z157,Z1353,(R u101 Z2311 101),Z3724⟩,⟨(R u74 Z504 74),Z1727,Z2607,Z3906⟩,⟨Z818,(R Z1870 u116 116),(R u121 Z2938 121),Z4003⟩,⟨Z1023,(R u57 Z2070 57),Z3436,(R Z4098 u60 60)⟩⟩,⟨⟨Z185,Z1392,Z2387,Z3776⟩,⟨(R u79 Z544 79),Z1765,Z2663,Z3926⟩,⟨Z922,(R u37 Z1909 37),(R u121 Z3041 121),Z4025⟩,⟨(R u85 Z1073 85),Z2148,Z3522,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
