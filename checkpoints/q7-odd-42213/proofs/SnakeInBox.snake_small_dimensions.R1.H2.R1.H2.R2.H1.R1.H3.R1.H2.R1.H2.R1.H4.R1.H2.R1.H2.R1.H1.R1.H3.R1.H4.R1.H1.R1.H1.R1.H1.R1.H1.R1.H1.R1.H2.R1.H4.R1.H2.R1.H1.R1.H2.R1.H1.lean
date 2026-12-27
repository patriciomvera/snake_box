import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2572454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 57349) (lf 57349)) (lf 4094009357) (lf 1679437) (lf 17114718439)) (node (node (lf 112709673787525) (lf 15436374118) (lf 112709673787525) (lf 112709673787525)) (lf 12550824083) (lf 51132995510293) (lf 16577781943)) (node (node (lf 47832446984199) (lf 15436636262) (lf 47832446984199) (lf 47832446984199)) (lf 139101174472891) (lf 69825498701915) (lf 17249067261)) (node (lf 29140078370853) (lf 1630403) (lf 61029808365639) (lf 3326241))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 15906611405) (lf 16040730801)) (node (node (lf 26940249612297) (lf 15033172008) (lf 26940249612297) (lf 26940249612297)) (lf 9002857884217955877012) (lf 51682885550102) (lf 17114833147)) (node (node (lf 14429642887) (lf 15772336214) (lf 14429642887) (lf 14429642887)) (lf 35738356244535) (lf 17114603743) (lf 141303956119745)) (node (lf 25841275035655) (lf 125907840311429) (lf 9076870067985174806694) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3277179) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 13893165199) (lf 2007267)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 1107986125593821334) (lf 14698569883) (lf 141304224768221)) (node (node (lf 14698373275) (lf 139653278580836) (lf 14698373275) (lf 14698373275)) (lf 12953575607) (lf 53332622835744) (lf 3227913)) (node (lf 22542605918217) (lf 127007486173319) (lf 16712016101) (lf 3309885))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 1712333) (lf 16712114389)) (node (node (lf 12147925139) (lf 139650191573046) (lf 12147925139) (lf 12147925139)) (lf 12550824091) (lf 139103053766869) (lf 69827243663423)) (node (lf 122058542629006) (lf 35738356162593) (lf 59930430971973) (lf 3211543)) (node (lf 1433773) (lf 647245) (lf 16980484325) (lf 3211591)))) (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (lf 12685025453) (lf 6241755205) (lf 17114718383)) (node (node (lf 13758472325) (lf 16643981347) (lf 13758472325) (lf 13758472325)) (lf 33538661834773) (lf 50583239688212) (lf 1153058410315284712)) (node (node (lf 12282159251) (lf 16913031292) (lf 12282159251) (lf 12282159251)) (lf 106115557138605) (lf 69825364451415) (lf 141304358969569)) (node (lf 55528088969221) (lf 55531042086981) (lf 495453140528414790) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (lf 4228243471) (lf 6376005711) (lf 1153052362330144976)) (node (node (lf 792713258540826760) (lf 1925160) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638307680279) (lf 1108007568553951382) (lf 17114816699)) (node (node (lf 10067542152) (lf 125359358771296) (lf 10067542152) (lf 10067542152)) (lf 69823350956079) (lf 140202699579599) (lf 3187075)) (node (lf 56627600613383) (lf 56630687948871) (lf 66527500754985) (lf 3244337))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 8781650092566125265038) (lf 2023651)) (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (lf 4094124083) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 14832607387) (lf 138553901154406) (lf 14832607387) (lf 14832607387)) (lf 17114341567) (lf 140752589668572) (lf 3244301)) (node (lf 468400752277372964) (lf 15637995717) (lf 909419) (lf 3244351))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 1843409) (lf 16980549813)) (node (node (lf 1220741) (lf 123158187999296) (lf 1220741) (lf 1220741)) (lf 35738222026805) (lf 139103322218709) (lf 69827176546366)) (node (lf 158336117121040) (lf 35738289045536) (lf 468429893160960036) (lf 3326231)) (node (lf 1532079) (lf 876635) (lf 16980484269) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 6241755149) (lf 140203773255855)) (node (node (lf 9731956871) (lf 17046683683) (lf 9731956871) (lf 9731956871)) (lf 32988906012692) (lf 1098995421161226388) (lf 140754200461544)) (node (node (lf 1761431) (lf 15772319828) (lf 1761431) (lf 1761431)) (lf 139101174472877) (lf 123710025195735) (lf 17249050873)) (node (lf 88255274414894044026257412) (lf 14295867589) (lf 131407277777063) (lf 3211559))) (node (node (node (lf 2508919334607006007301) (lf 3244399) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12819243183) (lf 5302181903) (lf 1153052362061512880)) (node (node (lf 936845489248239752) (lf 100067638165556) (lf 936845489248239752) (lf 936845489248239752)) (lf 34088551858198) (lf 1794139) (lf 68727732019293)) (node (node (lf 1212552) (lf 136354475212896) (lf 1212552) (lf 1212552)) (lf 11732696719620923932726) (lf 9371954918371161194702) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 14430101703) (lf 15638257893) (lf 3227955))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 1513262256791076940) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254906427) (lf 68725987057741) (lf 9445872513900345131228)) (node (node (lf 120958896783500) (lf 16912449643) (lf 120958896783500) (lf 120958896783500)) (lf 12819292335) (lf 1859683) (lf 3211535)) (node (lf 385069) (lf 15637995657) (lf 1958123) (lf 3350935))) (node (node (node (lf 9731907719) (lf 14227767331) (lf 9731907719) (lf 9731907719)) (lf 3691405331) (lf 14430150867) (lf 17114800375)) (node (node (lf 14295408773) (lf 15772155968) (lf 14295408773) (lf 14295408773)) (lf 68723839311925) (lf 16980386013) (lf 572024230268092478)) (node (lf 319523) (lf 141300197728433) (lf 9003074085041039229092) (lf 3277083)) (node (lf 1053944579064430754) (lf 1794253) (lf 9298226494919463764140) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 15906513101) (lf 16040960177)) (node (node (lf 13892706439) (lf 12885426216) (lf 13892706439) (lf 13892706439)) (lf 846776247694688404) (lf 52232641372183) (lf 8389615675)) (node (node (lf 12282159251) (lf 123159664394326) (lf 12282159251) (lf 12282159251)) (lf 16980091061) (lf 140202833862871) (lf 17249050817)) (node (lf 810742502000967812) (lf 14295801989) (lf 9076870068535266394278) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 14966989007) (lf 811059)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 135801968320663) (lf 549490837760466970) (lf 68727664902204)) (node (node (lf 1269907) (lf 15301697636) (lf 1269907) (lf 1269907)) (lf 106115691405495) (lf 53332689952801) (lf 3326211)) (node (lf 819750800901554310) (lf 14430036103) (lf 1908967) (lf 3178813))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 12953460911) (lf 14027448465) (lf 1728691)) (node (node (lf 1243022085866012676) (lf 12214689846) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 12685107355) (lf 12839492372788973043788) (lf 9335178535360133824700)) (node (node (lf 14966841487) (lf 138555109113976) (lf 14966841487) (lf 14966841487)) (lf 9371810785588751548590) (lf 1876069) (lf 3227925)) (node (lf 483375) (lf 1044949476048404616) (lf 68726792429645) (lf 3260741))) (node (node (node (lf 1122437) (lf 15033720928) (lf 1122437) (lf 1122437)) (lf 12550840499) (lf 14430134419) (lf 17114783975)) (node (node (lf 14295670933) (lf 14228676692) (lf 14295670933) (lf 14295670933)) (lf 11658900736126696767532) (lf 16980353229) (lf 9445881521099197104318)) (node (lf 1368227) (lf 1153027620231151792) (lf 9003074085041038983332) (lf 3211553)) (node (lf 7315267629) (lf 1925327) (lf 69826438094895) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (lf 7315365933) (lf 5436448837) (lf 16040911055)) (node (node (lf 11611021453) (lf 1925155) (lf 11611021453) (lf 11611021453)) (lf 6863008549520194945170) (lf 6174711876) (lf 16577650871)) (node (node (lf 1252030384766599174) (lf 1597547) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 12685107381) (lf 53332690001999) (lf 141304359002337)) (node (lf 55528357437477) (lf 1728707) (lf 61029808365607) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 8707854109071898083468) (lf 17248919785)) (node (node (lf 2951623176328392572936) (lf 15301640232) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1098981675319459988) (lf 122609976533143) (lf 16980599003)) (node (node (lf 14429905047) (lf 136353804124246) (lf 14429905047) (lf 14429905047)) (lf 69823350956091) (lf 140202699612375) (lf 17248821441)) (node (lf 56628003282983) (lf 125908377182341) (lf 1908841) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3309947) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 16040845519) (lf 2007251)) (node (node (lf 10403094675) (lf 15772057652) (lf 10403094675) (lf 10403094675)) (lf 1107989974220062870) (lf 9224371956933029675162) (lf 139105067180253)) (node (node (lf 12684845205) (lf 15435915366) (lf 12684845205) (lf 12684845205)) (lf 140200686117047) (lf 53332488618016) (lf 3293449)) (node (lf 26940786663433) (lf 127008023044231) (lf 2040041) (lf 3326269))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (lf 12953460881) (lf 14027432081) (lf 16712114357)) (node (node (lf 14295408787) (lf 13087801408) (lf 14295408787) (lf 14295408787)) (lf 16845856923) (lf 14832853205) (lf 69827243532351)) (node (lf 122058542596238) (lf 35738221944865) (lf 59930162274341) (lf 3227927)) (node (lf 1532077) (lf 745549) (lf 15906676941) (lf 3227975)))) (node (node (node (node (lf 1161947396767268868) (lf 3244383) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 11879686285) (lf 7315497029) (lf 16040714415)) (node (node (lf 13758734477) (lf 16644333688) (lf 13758734477) (lf 13758734477)) (lf 29140480991253) (lf 1098999269653364932) (lf 140754200477940)) (node (node (lf 14429642899) (lf 17047249022) (lf 14429642899) (lf 14429642899)) (lf 12953559221) (lf 69825364418639) (lf 17249067233)) (node (lf 55528894341157) (lf 55531042021381) (lf 495453140528414758) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 7449747535) (lf 1153052362330144944)) (node (node (lf 936828446616682632) (lf 16643981352) (lf 936828446616682632) (lf 936828446616682632)) (lf 30239992635415) (lf 1108003719927611542) (lf 16846119099)) (node (node (lf 1228948) (lf 126458870415456) (lf 1228948) (lf 1228948)) (lf 69823216705591) (lf 14967038159) (lf 3195139)) (node (lf 56628540203047) (lf 56630687883271) (lf 66527500738601) (lf 3260721))) (node (node (node (lf 2617319431) (lf 9664004112) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 1712209) (lf 2023635)) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (lf 8254890043) (lf 68725718605909) (lf 139104664527069)) (node (node (lf 103364428988556) (lf 139653412798566) (lf 103364428988556) (lf 103364428988556)) (lf 12819325111) (lf 1153045214564942032) (lf 3260685)) (node (lf 468396903785332744) (lf 13356277897) (lf 876643) (lf 3277119))) (node (node (node (lf 1188959098322862084) (lf 12886237248) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3959857203) (lf 15101206673) (lf 16443547861)) (node (node (lf 1482901) (lf 125357211287616) (lf 1482901) (lf 1482901)) (lf 68723839311931) (lf 15101305045) (lf 69827176415294)) (node (lf 158336117375009) (lf 35738154827808) (lf 486445941139210276) (lf 3162395)) (node (lf 1925295) (lf 1486246157188972620) (lf 15906480301) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 7315496973) (lf 9372022478413690945710)) (node (node (lf 11745239183) (lf 17046986878) (lf 11745239183) (lf 11745239183)) (lf 29140413874196) (lf 9003002017000365523092) (lf 2056315)) (node (node (lf 12282159239) (lf 136353669906516) (lf 12282159239) (lf 12282159239)) (lf 16980123837) (lf 140202833862875) (lf 141304224751841)) (node (lf 99517413499013) (lf 15369609413) (lf 128108608413863) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 7449862223) (lf 1153051262549885104)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 30239925518358) (lf 6376104027) (lf 68727731888189)) (node (node (lf 155035032051730) (lf 138553498501216) (lf 155035032051730) (lf 155035032051730)) (lf 11732696719620923932718) (lf 1843297) (lf 3260675)) (node (lf 100617059360903) (lf 15503843527) (lf 136904835916005) (lf 3277107))) (node (node (node (lf 4765048839) (lf 9664552976) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 1513254010252525584) (lf 2056371)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 4501284810151336230938) (lf 68725718556749) (lf 9445872513900345131196)) (node (node (lf 120958896734348) (lf 16913358972) (lf 120958896734348) (lf 120958896734348)) (lf 140200551833775) (lf 6913040483) (lf 3244303)) (node (lf 368675) (lf 14027366537) (lf 1925347) (lf 3178821))) (node (node (node (lf 1122439) (lf 14228414548) (lf 1122439) (lf 1122439)) (lf 3959840787) (lf 14698586323) (lf 16712130791)) (node (node (lf 14295670933) (lf 136352327729216) (lf 14295670933) (lf 14295670933)) (lf 68723839311917) (lf 139103053717709) (lf 9445881521099734106334)) (node (lf 417827) (lf 106115624304816) (lf 8707908163813707907236) (lf 3293467)) (node (lf 1417261) (lf 1925325) (lf 1957999) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 14832738501) (lf 17248936169)) (node (node (lf 13892968591) (lf 1597480) (lf 13892968591) (lf 13892968591)) (lf 1098981675319574692) (lf 6308945990) (lf 8523833435)) (node (node (lf 14429642899) (lf 125358687682646) (lf 14429642899) (lf 14429642899)) (lf 16980091053) (lf 15101321431) (lf 141304224555201)) (node (lf 1026915284114751620) (lf 15369543813) (lf 8781695141208057757862) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 16040730831) (lf 8188084274)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 14967087323) (lf 68727664771132)) (node (node (lf 1532059) (lf 15772450916) (lf 1532059) (lf 1532059)) (lf 12953575611) (lf 53332622934096) (lf 3350935)) (node (lf 1035923583015338118) (lf 15503777927) (lf 16712016103) (lf 3195197))) (node (node (node (lf 13355786375) (lf 139647641436176) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 15101206735) (lf 9224480056518695862450)) (node (node (lf 1243039678052057092) (lf 15772074038) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 16845873339) (lf 123709890978005) (lf 9445872510601273245884)) (node (node (lf 104463940632718) (lf 139654620758136) (lf 104463940632718) (lf 104463940632718)) (lf 1581121) (lf 59930162520133) (lf 3277077)) (node (lf 876591) (lf 127556637982856) (lf 68726792429613) (lf 3293509))) (node (node (node (lf 1187977) (lf 15301640227) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 14698569875) (lf 17114783959)) (node (node (lf 117110136283269) (lf 14362894422) (lf 117110136283269) (lf 117110136283269)) (lf 11658900734477227950124) (lf 9298167940976811344076) (lf 9445881518900173848766)) (node (lf 1466531) (lf 140750441922736) (lf 1892455) (lf 3244321)) (node (lf 4094009381) (lf 1794243) (lf 13503584176538450182222) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 286725) (lf 286725)) (lf 7315234829) (lf 6241787981) (lf 16040911023)) (node (node (lf 13758505101) (lf 1335403) (lf 13758505101) (lf 13758505101)) (lf 1482805) (lf 6174711828) (lf 2039929)) (node (node (lf 1252047976952643590) (lf 1925315) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 139100906021045) (lf 69825498701911) (lf 141304359002305)) (node (lf 29139809902597) (lf 1859779) (lf 56631493189671) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 1695823) (lf 17248919729)) (node (node (lf 2951695233922430500872) (lf 15435874344) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1499191) (lf 1108007568553951430) (lf 16980598971)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (lf 35738356211759) (lf 14967070935) (lf 9482770506747171569856)) (node (lf 30239321546759) (lf 8412670172895966150788) (lf 66527500755045) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3342715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 14966972559) (lf 2007219)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (lf 9076653868811560468630) (lf 1810525) (lf 141304224719069)) (node (node (lf 14832328853) (lf 15772467302) (lf 14832328853) (lf 14832328853)) (lf 12953575599) (lf 1153045214564942032) (lf 3326217)) (node (lf 26940786647049) (lf 8486466157489704943750) (lf 1925227) (lf 3162431))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 864788446912544912) (lf 15101206733) (lf 16980549861)) (node (node (lf 12147925139) (lf 116561118134336) (lf 12147925139) (lf 12147925139)) (lf 9224227824150620029082) (lf 16980353243) (lf 69826438225983)) (node (lf 53330676293649) (lf 35738289143856) (lf 486445941139456068) (lf 3277079)) (node (lf 1925293) (lf 745551) (lf 15906676909) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 5167947789) (lf 140203773452495)) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661720085) (lf 990909030104334484) (lf 136905708437736)) (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (lf 139101174472885) (lf 12913153249393756520526) (lf 17249067201)) (node (lf 55528894275589) (lf 1459212463857246212) (lf 468430992672604198) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 6375989319) (lf 1071986469257216176)) (node (node (lf 936845489248256140) (lf 16912449576) (lf 936845489248256140) (lf 936845489248256140)) (lf 34638307581975) (lf 1108007568553853078) (lf 9372081034554964132026)) (node (node (lf 10067542152) (lf 15033262176) (lf 10067542152) (lf 10067542152)) (lf 69823216672815) (lf 17114587351) (lf 3219847)) (node (lf 56628540137479) (lf 1468220762757849094) (lf 1621361843598311524) (lf 3309873))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 53331750412305) (lf 2023603)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 4228341811) (lf 53332555767885) (lf 139104664527037)) (node (node (lf 120956615032972) (lf 16643981419) (lf 120956615032972) (lf 120956615032972)) (lf 140200551866551) (lf 140752589668560) (lf 3326221)) (node (lf 468400752277372936) (lf 15638077639) (lf 1007723) (lf 3309887))) (node (node (node (lf 1188972292462395396) (lf 1597475) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3557187603) (lf 1712273) (lf 16443547829)) (node (node (lf 1745045) (lf 126456722931776) (lf 1745045) (lf 1745045)) (lf 68723570860085) (lf 139103322218701) (lf 572024230268092478)) (node (lf 1335331) (lf 106115691421873) (lf 128108474179749) (lf 3195163)) (node (lf 1532067) (lf 1695949) (lf 139104127590605) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 14027432133) (lf 17248936173)) (node (node (lf 13892722831) (lf 12080021544) (lf 13892722831) (lf 13892722831)) (lf 32988905898004) (lf 1098999269653250196) (lf 8523849851)) (node (node (lf 14429642887) (lf 138552693194836) (lf 14429642887) (lf 14429642887)) (lf 12685058221) (lf 15101321435) (lf 141304224751809)) (node (lf 125906229502117) (lf 13758931077) (lf 131407143297191) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 6375989263) (lf 1007715)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 34088551759894) (lf 8255152219) (lf 68726792364093)) (node (node (lf 155037179535378) (lf 139653010145376) (lf 155037179535378) (lf 155037179535378)) (lf 11732696719620923899950) (lf 53332690051153) (lf 3293443)) (node (lf 127005875364007) (lf 13893165191) (lf 15638257893) (lf 3309875))) (node (node (node (lf 9597689991) (lf 15771762704) (lf 9597689991) (lf 9597689991)) (lf 11215908654132681342992) (lf 15101206735) (lf 1859795)) (node (node (lf 46732801122323) (lf 125356540198966) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 12839366271999406669900) (lf 9445872513900345000124)) (node (node (lf 12819062927) (lf 17046683755) (lf 12819062927) (lf 12819062927)) (lf 17114325175) (lf 13060772241828668530722) (lf 3326223)) (node (lf 483373) (lf 127557309087940) (lf 2056427) (lf 3195205))) (node (node (node (lf 9731907717) (lf 14362001443) (lf 9731907717) (lf 9731907717)) (lf 92484965266054652776169490) (lf 14295916691) (lf 16712130775)) (node (node (lf 12147925125) (lf 138551351017536) (lf 12147925125) (lf 12147925125)) (lf 68723570810925) (lf 14832804045) (lf 9445881521099734106302)) (node (lf 811043) (lf 1153027620231151792) (lf 9003056068993060733092) (lf 3326235)) (node (lf 3288703013) (lf 1695939) (lf 69826438291535) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 15906480325) (lf 17248936145)) (node (node (lf 927837190414786694) (lf 14227767336) (lf 927837190414786694) (lf 927837190414786694)) (lf 1098981675319574676) (lf 6308945942) (lf 8523833403)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 9298023808194401697964) (lf 140202833862863) (lf 17249018081)) (node (lf 1368103) (lf 125908377247941) (lf 9076843046387410583718) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3195259) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 14966972615) (lf 2023669)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 1107989974220161190) (lf 14832853203) (lf 563017030879117372)) (node (node (lf 1794203) (lf 136354743648356) (lf 1794203) (lf 1794203)) (lf 140200686117051) (lf 436900847076114464) (lf 3178761)) (node (lf 1035927981061849222) (lf 127008023109831) (lf 16712016101) (lf 3244349))) (node (node (node (lf 11208351879) (lf 327715) (lf 11208351879) (lf 11208351879)) (lf 106114751766673) (lf 14027448465) (lf 16980582645)) (node (node (lf 1243039680132456466) (lf 136351656640566) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 12819325083) (lf 139103322218715) (lf 2089087)) (node (node (lf 122056126677134) (lf 139654889193596) (lf 122056126677134) (lf 122056126677134)) (lf 35738356260913) (lf 59930162520101) (lf 3293461)) (node (lf 876603) (lf 127557309087880) (lf 13429720636300764741676) (lf 3342661))) (node (node (node (lf 1207006484530044932) (lf 15302156388) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12550856883) (lf 8043744303020015894674) (lf 17114783927)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 106115557187765) (lf 1826911) (lf 9408965512754617893054)) (node (lf 1859747) (lf 140750441906352) (lf 61029942616135) (lf 3277089)) (node (lf 3020201997) (lf 1925339) (lf 13503516619794991923246) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (lf 11879686309) (lf 7315529805) (lf 17114718415)) (node (node (lf 11610988677) (lf 1925283) (lf 11610988677) (lf 11610988677)) (lf 33538661834789) (lf 5704810516) (lf 1153058410315284712)) (node (node (lf 1237139) (lf 16644595832) (lf 1237139) (lf 1237139)) (lf 16980091067) (lf 69825498701903) (lf 17249067257)) (node (lf 55528894308389) (lf 1613893) (lf 61029808136231) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3260781) (lf 1409392645) (lf 1409392645)) (lf 7449468967) (lf 5436465223) (lf 17248886961)) (node (node (lf 2951695242168969052172) (lf 876584) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 34638307680295) (lf 999917328870719638) (lf 17114816731)) (node (node (lf 10067542152) (lf 139652339056726) (lf 10067542152) (lf 10067542152)) (lf 69823350956087) (lf 17114587355) (lf 3162371)) (node (lf 56628540153895) (lf 1630279) (lf 57731273498665) (lf 3178801))) (node (node (node (lf 1105927) (lf 9663963152) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 16040714383) (lf 2056439)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 4228358203) (lf 53332555817045) (lf 141304224719037)) (node (node (lf 14832328845) (lf 136354877866086) (lf 14832328845) (lf 14832328845)) (lf 140200686117039) (lf 123709958095056) (lf 3178765)) (node (lf 216195324652584968) (lf 14027382981) (lf 893035) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 14027432081) (lf 16980549845)) (node (node (lf 14295408787) (lf 117660629778496) (lf 14295408787) (lf 14295408787)) (lf 1548349) (lf 123709890928845) (lf 69827176546398)) (node (lf 158333969637392) (lf 35738289143840) (lf 486445941139456036) (lf 3293463)) (node (lf 1433763) (lf 876623) (lf 16980484301) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3293535) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 7315628109) (lf 140203773452463)) (node (node (lf 1216014783430647814) (lf 16912769148) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 32988906012708) (lf 1098999269653364884) (lf 140754200477928)) (node (node (lf 1499287) (lf 123159530176596) (lf 1499287) (lf 1499287)) (lf 12953559213) (lf 12913288357932669026382) (lf 141304358772929)) (node (lf 88255274378863047984037892) (lf 1459221259950268420) (lf 495453140528185382) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 7449731143) (lf 1153052362329948336)) (node (node (lf 936845489248256136) (lf 17046683688) (lf 936845489248256136) (lf 936845489248256136)) (lf 34088551858214) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 1228936) (lf 15772418144) (lf 1228936) (lf 1228936)) (lf 11732417495893935570990) (lf 17114587343) (lf 3227907)) (node (lf 88859811084653856798556166) (lf 1468229558850871302) (lf 1621353597059760168) (lf 3162419))) (node (node (node (lf 2617434119) (lf 13087408144) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 53331750395921) (lf 2056419)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 4228341787) (lf 68725987057749) (lf 139104127525053)) (node (node (lf 120958896783508) (lf 16644923512) (lf 120958896783508) (lf 120958896783508)) (lf 17114325179) (lf 140752589652176) (lf 3162383)) (node (lf 468400752277356552) (lf 14027382921) (lf 1941739) (lf 3326271))) (node (node (node (lf 9731907719) (lf 1597603) (lf 9731907719) (lf 9731907719)) (lf 3959873587) (lf 15101206673) (lf 16443416757)) (node (node (lf 12147925125) (lf 12885778496) (lf 12147925125) (lf 12147925125)) (lf 35738221977645) (lf 15101305037) (lf 69826371108926)) (node (lf 303139) (lf 141300197744817) (lf 9003074085041039229124) (lf 3244315)) (node (lf 1925307) (lf 1679555) (lf 139104127590573) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 14832771277) (lf 16040960209)) (node (node (lf 11745222791) (lf 12214255656) (lf 11745222791) (lf 11745222791)) (lf 103915996881045) (lf 1761367) (lf 8389615707)) (node (node (lf 14429905047) (lf 139652204838996) (lf 14429905047) (lf 14429905047)) (lf 139100905971885) (lf 123710025162959) (lf 17249050849)) (node (lf 125906229436549) (lf 15369674949) (lf 9076870068535266394310) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 14027448519) (lf 1007667)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 8255168603) (lf 68727664902236)) (node (node (lf 155037179789339) (lf 126459138850916) (lf 155037179789339) (lf 155037179789339)) (lf 11732696719070832541742) (lf 53332690051105) (lf 3318163)) (node (lf 127005875298439) (lf 15503909063) (lf 16712016103) (lf 3326259))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 1712335) (lf 1859763)) (node (node (lf 46732801122309) (lf 126456051843126) (lf 46732801122309) (lf 46732801122309)) (lf 12685107379) (lf 12839492374438441861196) (lf 9445872513899808129212)) (node (node (lf 14966546575) (lf 17047576702) (lf 14966546575) (lf 14966546575)) (lf 17114325167) (lf 15504023779) (lf 3178773)) (node (lf 385059) (lf 114362498449544) (lf 1941613) (lf 3227973))) (node (node (node (lf 9731907717) (lf 14362632278) (lf 9731907717) (lf 9731907717)) (lf 12282405043) (lf 14698602707) (lf 16712130743)) (node (node (lf 14295408773) (lf 139650862661696) (lf 14295408773) (lf 14295408773)) (lf 11658630518499585720364) (lf 16980353237) (lf 9445881521099733975230)) (node (lf 1351843) (lf 140750441922748) (lf 9003074083391570215076) (lf 3178785)) (node (lf 4094042157) (lf 1794255) (lf 69826438291503) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 13758931085) (lf 17248936113)) (node (node (lf 1187857) (lf 14362001448) (lf 1187857) (lf 1187857)) (lf 1098977826827436180) (lf 5839044630) (lf 114248139091603012690067514)) (node (node (lf 12282159239) (lf 14362173526) (lf 12282159239) (lf 12282159239)) (lf 1564735) (lf 15101321423) (lf 17249018049)) (node (lf 30239724216359) (lf 117111747289221) (lf 9076870068535266164902) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 16040714439) (lf 2056437)) (node (node (lf 225194276496244755) (lf 126455917625396) (lf 225194276496244755) (lf 225194276496244755)) (lf 1107989974220161174) (lf 14832853147) (lf 68726725247036)) (node (node (lf 14698111123) (lf 138553766936676) (lf 14698111123) (lf 14698111123)) (lf 106115691372719) (lf 53332622934048) (lf 3211529)) (node (lf 26940786663461) (lf 118211393151111) (lf 1908965) (lf 3277117))) (node (node (node (lf 13355835527) (lf 1335336) (lf 13355835527) (lf 13355835527)) (lf 12953460909) (lf 15101206733) (lf 16712114405)) (node (node (lf 1220755) (lf 138550679928886) (lf 1220755) (lf 1220755)) (lf 16845889723) (lf 15101305051) (lf 69827243663455)) (node (lf 122058542629014) (lf 35738356260897) (lf 55531981545509) (lf 3326229)) (node (lf 10994736881380318609442) (lf 127557309071496) (lf 13429788191944845393964) (lf 3162439))) (node (node (node (lf 9731940485) (lf 15435874339) (lf 9731940485) (lf 9731940485)) (lf 12282388627) (lf 1744981) (lf 16577781975)) (node (node (lf 47832446984211) (lf 15302418532) (lf 47832446984211) (lf 47832446984211)) (lf 12953559227) (lf 53332690034775) (lf 141304359002361)) (node (lf 1351717) (lf 1614019) (lf 57731273252903) (lf 3293473)) (node (lf 7315234853) (lf 1053962173398220994) (lf 13503584176538449985582) (lf 3178845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a34fc5cd0d3d 0xb0a4afc3a90a06 0xa8a15dc2bb0c9a 0xafa14cc2990c8a) (w 0x1a5437542c384ee 0x83c108814a92c3 0xcf41a381f092c7 0x259620f808c867b)) (q (w 0x1b5e36d863f0dad 0xaca36dc30b0539 0x14fa4b3c58d0c72 0x8ec162496989a2) (w 0xc6c0f883530dea 0x15e24b5c6d7060e 0xaba2b9c5730c82 0x63c0ef832d033e))) (q (q (w 0x1ca439887830f3e 0x15e600587270e5e 0x16624b6c2410139 0x1bca4b7c64d0cae) (w 0xac24b8c64b0ca2 0x14541ff49738c6e 0x190c24649758a3e 0x9a4158448d892a)) (q (w 0x25de35086d0892b 0x19ec25449798cce 0x724bec11112f7 0x12b24bfc107021a) (w 0xec4253c4a70c96 0x18f414e44ad8a2e 0x3ec1cc84909303 0x1e5641987949307)))) (q (q (q (w 0x25de32e86ff12ed 0x261646385e11179 0x261e331866912b1 0x7c24c4c6470da1) (w 0x162219dc33b068a 0x1c1436a498b8aa6 0x3cc247498d8d42 0x1a4431e868e931f)) (q (w 0x1a4641f87ec8d1f 0x404783eb0ea2 0x209e41988269323 0x56a4c9c4690a89) (w 0x19a44c649958692 0x19843434997861a 0x266e38785489333 0xd5c0f8499d8a42))) (q (q (w 0x19f41aa82be933f 0x268e2f0856e9343 0x12a24d2c3b70955 0xe4424549a78a36) (w 0x26ae35086d29353 0x129a4d6c66f131d 0xc9c37549af8772 0x1db641f876c9363)) (q (w 0x1a3a4d9c7610205 0x1d8408249b58b86 0x8a411282ae936f 0x26e61c8848c844b) (w 0xa4a4ddc4690a9d 0x19d449349bd84d2 0x197446349bf8ce2 0x19dc34649c18cc6))))) (q (q (q (q (w 0x27162f086d69387 0x244a39bc7370ecd 0x245a3b3c65d0cce 0x1fca489c8c901e6) (w 0x77c1f587a31022 0x272630481f0938f 0x272e18083110ba2 0x2736334865d1189)) (q (w 0x1b524e7c6770d15 0x274e33489d1861a 0x1e924eac34906f5 0x12aa3d2c1df0e76) (w 0x19f415f49d78c86 0x276e1a4816293b3 0x15a24eec27f057d 0x19a436a49df8c72))) (q (q (w 0x14b44be49e18632 0x1d8e41c876292fb 0x278e07580ed116d 0xa724f2c6450581) (w 0x10541ee49e784ee 0x1cec3b449e987b6 0x27ae10381f08ed3 0x241e44589070039)) (q (w 0x27b627c85e70dad 0x7c24f7c3190539 0x175c36b434d869a 0x27ce28889ae93e3) (w 0x1baa4fac51b094d 0x196416049f78d36 0x19f416049f98c96 0x1e8e3d181de93f7)))) (q (q (q (w 0x27824fec5210a99 0x10fc30949ff89e2 0x280632286d0887f 0x4fc261496b92d6) (w 0x14844ed413f88f6 0x276e075813088f7 0x44443b88fb12fd 0x219c34182c092ff)) (q (w 0x27ba501c17902f6 0xdf24f7c2770cd2 0x9a41484a058626 0x26e627a89b8940f) (w 0x1aea504c07b0251 0x1c1c48b4a0b8d2a 0x283e19382ae941b 0x284607480df0039))) (q (q (w 0x4c2509c2f11415 0xe5c2ba4a1581d2 0x1aae355865a942f 0x1aea50cc46107bd) (w 0xc7c1574a1b8c6e 0x287e282849a943b 0x20ba510c7110d0d 0x17f4348c3eb0d22)) (q (w 0x289638386869447 0x283c513c6371361 0x1a843794a298a0a 0x1e7c41c872e9457) (w 0xc5c0f84a2d8016 0xbc0e54a2f860a 0x1cac39689b29463 0x194c37e472d8016)))))) (q (q (q (q (q (w 0x28d6134828e9467 0x159a51bc8390fdd 0x5942a14a398c6a 0x4f427284c29477) (w 0x28fe2f6856e947b 0xaba520c2e70539 0xc6c0f84a4384d2 0x61c2b44307860e)) (q (w 0x57416e8358948b 0x1cec39c4a4782c6 0x1cee06984888e73 0x7c2524c5d70d6d) (w 0xa7c14e834b041e 0x196a525c2770586 0xe1c2b74a4d84fa 0x1dc1ef4a4f8906))) (q (q (w 0x294e0c381c894a3 0x4ca52ac27d03e1 0xc9c52140b7816e 0x295e351865a8267) (w 0xaba52cc3a7143d 0x133c5054a5b8c6e 0x297e17886ba94bb 0xffa530c33906ed)) (q (w 0x18c431584370bd6 0x83431445eb8702 0xd5437a4a638c62 0x18a453185f094cb) (w 0x29a635481f094cf 0x12a2535c2f106d5 0xc3c19d4a6d8a4a 0x150a537c37d06f6)))) (q (q (q (w 0x1a5435b4a718896 0x2926524857094e7 0x29d634a84cf14bd 0x1cbe398872f0015) (w 0xdd2398c65f1491 0xafa524c237045e 0xe1c2444a778682 0x29ee09d815e94f3)) (q (w 0x20da355c4770d55 0x102c35b4a7d8f4a 0x6d452a82be94ff 0x9dc14d4a5582f2) (w 0x2a0e18f86e89503 0x77a542c71f1195 0x6545404a2d945a 0x2a2631b8290950f))) (q (q (w 0x77a545c7071191 0x18e4157479f8f3e 0x2a3e31b86b6951b 0xfaa548c6350ac9) (w 0xbf40f847ef8fde 0xc5418181f09527 0x257218ac8f10607 0x130a54ac7070e22)) (q (w 0x2a5e3538527027a 0xa7254cc5e10ae1 0x3341414a9b841e 0xa0e13382a0819b) (w 0x121a54ec5ef0ae1 0x18dc3754a9f870e 0x1ca4393800a9543 0x27040c3893e8e4f))))) (q (q (q (q (w 0x1c7c1bb47298cbe 0x2a8e07e84a09383 0x13f4552c3550df9 0x29a62ea8a68954f) (w 0x120a554c4fd0a7d 0x1a8437a4aab870e 0x17f41918a7c955b 0x29f637386eb0456)) (q (w 0x1282557c2690565 0xe8c2ba4ab18a0a 0x2ad6282853e9567 0x53a55bc645057d) (w 0x20c0564ab98272 0x2af650d82909577 0x12323b5c83b0ed5 0x14144574abf8746))) (q (q (w 0x4e40684ac1913e 0x9fc562c0e71587 0xd3c37e4ac788ea 0x164c339868c9593) (w 0x2b3608781269597 0x2aa567ca1f1529 0x3f40934ad180ea 0x2b56330868c95a7)) (q (w 0x1a3c32e8acf1249 0x164c1d383b70d1a 0x13dc2474acf8ce6 0x2b6609e814e95af) (w 0x1a3a56dc13902b5 0x3f41594add8b26 0x2846508812a95bf 0xe040bc819d15be)))) (q (q (q (w 0x2a1256fc26900ca 0x2384267869514be 0x19845678adf119e 0x2a1626786ba94bf) (w 0x297c08783811421 0x2846565806502f2 0xb8e17182e10cb5 0x2b4252fc25306d5)) (q (w 0xb6418e4acb80fe 0x2b22567c14d0412 0x8e404e4ac98d52 0x28ce51989a095a3) (w 0x1a32508c7071421 0x287c5454adf8cc6 0x28441db88b9074e 0x2a2e1848a929423))) (q (q (w 0x164c3398adf1421 0x5fc14a459395ba 0x2a4e28d85469423 0x24d2570c3870919) (w 0x2b8e56e85930e3a 0x1242572c07907bd 0x1c1c5714ae788e2 0x43c15f4add95ba)) (q (w 0x2ba631c856695c7 0x10643154aeb8526 0x170c3464aed8c62 0x2bc62de868895df) (w 0x1b4c1bb85ef0679 0xa6a579c6a1061a 0x8343698653040e 0x2bde0ca833a95eb))))))) (q (q (q (q (q (q (w 0x2ba57cc25906f5 0x1c743444afb8126 0x54a57ec6730b6e 0x183c0f84aff8106) (w 0x82417f81f09603 0x12aa581c37b06ee 0x2c16341811d08f2 0x2c1e1be82070531)) (q (w 0x2c2631785910c65 0x2c2e18689531515 0xbfe17f830f03e1 0xdf2586c25f03e1) (w 0x20fc3ea4b0f84be 0x2c462e0868c8fab 0x78c13c819b0535 0x18c03282c083c7))) (q (q (w 0x2c5610881529627 0x2c5e2fa85f7138d 0x1a3a58cc46907bd 0x155c2cc4b1b8b6e) (w 0x2c7e2dd868c963b 0x4ba590c2370375 0x2c4c5904b2380b2 0x45c25582c1057e)) (q (w 0x4c401b829e9643 0xcfc17f4b2581de 0x2982593c37b06fa 0x97c12c81f105fe) (w 0xc245874a61964e 0x2c9e22f854e961f 0x175c3694b2989da 0x22d446189749657)))) (q (q (q (w 0xdf412f833a92eb 0x116c2a64b2d86ee 0x280e08b8a02965f 0x13bc2a74b219642) (w 0x8bc08981ba9663 0x2cce15e82bf02f2 0x258250ac0791429 0x164415e4b35863e)) (q (w 0x4aa2c8c3430dea 0x123a59bc12f006a 0x197c3464b3981e2 0x2cf633985b31677) (w 0xa6259fc71d1635 0x8bc1bd4b4181d6 0x2d1604982429687 0xa725a3c0fd057d))) (q (q (w 0x2c325a4c6d50ca6 0xddc1be8339067e 0x2d2e0da82bc961b 0xaf25a6c13b05c9) (w 0xa625a7c67d0686 0x165a01ac035006e 0x1840dc4b518be6 0x1b4a15bc237056e)) (q (w 0x1b4c4a94b538bc2 0x27ae11889ea96ab 0x27aa5abc05b0b39 0xdf414e82a304f2) (w 0x2d6604b81628547 0x1bd25adc0f30921 0xcf457c4b5d8c9e 0x2d8630086f296bf))))) (q (q (q (q (w 0x2d6a5b1c67f0b41 0x1bd25b2c66f08e2 0x2d9e19e837b046a 0x166239cc7390015) (w 0x19fc2ce4b698cf2 0xaf25b5c5570b62 0xb025a1c33f1686 0x24c0b14b6d836e)) (q (w 0x2dc604880ae96df 0xa7a1a6c3530699 0xaf25b9c66d032e 0x1a841a986f50476) (w 0x8dc1604b758cfa 0x7c45bbc2770586 0x162a5bcc6470d4a 0x1a041614b7b8aa6))) (q (q (w 0x2dfe1dd83dc96fb 0x15da54dca9b053d 0x8e40b14b818bc2 0xaea5c1c3510576) (w 0xd341614b85845e 0x2e262a9858c970f 0x2e1a525cb771495 0x19f41614b878cfa)) (q (w 0x2dd45174b8b8686 0x29a437a4b7584ee 0x11a42dc83dc971b 0x2e4619d837a971f) (w 0x2be25c9c2a51405 0xc040f84af9867e 0xe9c5a84b958622 0x1bd25cbc6e716a3)))) (q (q (q (w 0x155c2cb4b998ca6 0xcfc5c2837a9737 0x2e7601c8490970b 0x4aa5cfc3410575) (w 0x1a543744ba1821e 0x2e3e1dd8b8e9747 0x1bec37b860914d1 0xfac51b87d6974b)) (q (w 0x43c4d04a37871e 0x267c5d249a184ee 0x267e33c86011592 0x2b26368864f0aed) (w 0xa8c32985cf0da5 0xa8e1868377053a 0x1be637c86470df5 0x1bee01d82110335))) (q (q (w 0x25924b6c44712d9 0x1745684965807a 0xade0bc82b695a3 0x6f237dc1770df5) (w 0x175435641bd82f2 0x184e2e886128d5b 0x11f21e2c3810789 0xdfc1d2447d8706)) (q (w 0x6e60bc81b8874b 0x17c20ddc1790375 0x5dc0cd45f18b9e 0x6660bb81988337) (w 0x1ca221fc5d1087d 0xb8406647298cba 0xb860bb89ea819b 0x1b6a4f5c71d1369)))))) (q (q (q (q (q (w 0x171c2ef4ba781d6 0x17762e385dc8bbf 0x6c24c0c64d1301 0x5c40d741b182e2) (w 0x9d60b98274835f 0x17ea2ffc5c90bfd 0x17242fe45fb8b92 0x15562e585548bfb)) (q (w 0x6420c7c16f031d 0x21ac18a419182de 0x285e3358a16862b 0x2b8a54ec6651539) (w 0x19ac5594ae38cee 0x2ade33b8ab69567 0x2b225adc66f16b5 0xc5c57a4ac98cca))) (q (q (w 0x29563408a5495eb 0x78a2f5c1e50bd5 0x19f42c841e383da 0x16462e48b1683db) (w 0x2c82579c66515e5 0x1a844b54b17854a 0x15e60b7857892d7 0x2a39ac7350015)) (q (w 0x1ccc005472b8e56 0x1cce3cd81de8017 0x77a3cdc79d03bd 0x1ec413a41df8f42) (w 0x1e863d982748f3b 0x9d23d8c7b504e9 0x1edc13a47af8f5e 0x1ece3f583ea84eb)))) (q (q (q (w 0xfaa3dac7ed07d5 0x1fcc1f547b78fe2 0xfae3fa83ea8fd7 0x15523f6c8190aa9) (w 0x205c2aa47f1903a 0x1fd640d85548fe7 0x1a7a2aac8150aa9 0x211434f48159082)) (q (w 0x206641e869e902f 0x1f1234fc8430d3d 0x20ec3a747c59076 0x1e3e41d878e8e9f) (w 0x20b23efc83b0fbd 0x20ec399481b9076 0x1ebe41d87ae8e67 0x15523d9c83b0f65))) (q (q (w 0x20fc3c245559076 0x1eee41f87ba8f0b 0x1caa40ec83f1045 0x20fc3cd472b907e) (w 0x1ed641f87b48f37 0x20623f9c83f0fe5 0x20e43a04819907e 0x1d6641c87588e83)) (q (w 0x1e4a3c3c8390f0d 0x20e43eb47939072 0x1f8e41c87e28faf 0x1fb23cec8390f39) (w 0x20cc3c447ed9072 0x1f6641987d88f13 0x1eaa3a5c8330e95 0x20cc3f247ab9066))))) (q (q (q (q (w 0x2e419800a8fcb 0x1eda0efc83303bd 0x20443a147b79066 0x1d76408875c8e87) (w 0x1dfa3b9c8110ee5 0x20443ed477f9022 0x1f9e40887e68fb7 0x20123fdc8110ff5)) (q (w 0x204440748059022 0x1cd64088734901f 0x1f3a3f5c8110fd5 0x1f443aa47cf8fa2) (w 0x1e363e8878c8eab 0x1e623bac7d10ee9 0x1f443a247998fa2 0x1d7e3e8875e8e8b))) (q (q (w 0x1d323e1c7d10f85 0x1f443c0474d8fa2 0x9d63e882748f03 0x723e8c9050039) (w 0xe0c00e43f587ea 0xdfe1bf801c8707 0x72408c86d0039 0xe0400e48239206)) (q (w 0xe161c2801c8703 0x721f7c3ef0039 0x226c00e43fb87f6 0x20ce47f801c905b) (w 0x7241cc8f90039 0x242400e483b91c6 0x20fe485801c907b 0x72420c8fb0039)))) (q (q (q (w 0x240400e4843919a 0x21b647e801c908b 0x7244dc8b50039 0x6c1ff401d909e) (w 0x213e43783fe8037 0xffa008c01107fd 0x221c4274017802e 0x1f4644387d087ff)) (q (w 0x2042066c17b0199 0x2214411481182da 0xe160be83849047 0x1fd23f8c1750fe1) (w 0x5d42aa47f582ea 0x1fce0ba87f28aab 0x20b23f6c1750fd9 0x21f4419482d90be))) (q (q (w 0x20e643988389067 0x20f241dc86b1075 0x224c41f483d911e 0x210643b8840907f) (w 0x2112421c8671085 0x21e443648459102 0x21b6431889a909f 0x2bd200ec8490039)) (q (w 0x295415d48498cd2 0x226e3828af290df 0x25aa45ac683162d 0x61c57548cd8cfa) (w 0x44c084883a91c7 0x1afc2eb857691f3 0x123424884c50caa 0x61c2b548fb8cd6)))))))) (q (q (q (q (q (q (q (w 0x61c4ef828e91fb 0x24060398b8e91ff 0x240e136826b1459 0x241614a8291030a) (w 0x24262df839707bd 0xa7c54d80370335 0x5c00d89069217 0xf7a4b5c94f0022)) (q (w 0x277e2df84690736 0x29560898109120d 0x18a2575c6810b39 0x5a579c5e308ca) (w 0x20b257ac5130a3a 0x271a58bc0e301e2 0x15a42e381f90816 0x18043154b218ace))) (q (q (w 0x2ea622d8544971f 0x11d41bf4bab8a3a 0x20b25d6c48d135a 0x21b25d7c1130212) (w 0x124a5d8c1130212 0xb9c1b54bb3870e 0x2ede01f829a976b 0x7c40f1c1e304f2)) (q (w 0xdf41bb88490462 0x1bec0a948498546 0x18d435b4bb98532 0x6a45164bbb8ace) (w 0x1a8437b4bbd8346 0xc343348848977f 0xfc109819a9093 0x1b54329829b053a)))) (q (q (q (w 0x6740e44bc18dae 0x78c14e4bc382fe 0x95c0f841e384f2 0xc7c1b9425784ba) (w 0x27de28089f684bb 0x12aa05dc0bb0269 0x69c5bd4bc58ca2 0x2f2613c8b4c978f)) (q (w 0x2f2e0b8816f0391 0x1a8c29284771479 0x11e408d80d0947b 0x2f36072813904f6) (w 0xac25e7c3b70b41 0x48c53b4bd184e2 0x18ea53bc68304ee 0x131c2414bd38ab6))) (q (q (w 0x131c280853e97ab 0x2f660d881c897af 0x27c25edc67b177d 0x76419a4bdd898a) (w 0xd2447043318662 0x131429f43358682 0xbec0ef87be97bf 0x2f8e103819a97c3)) (q (w 0x154c5f2c1a70b19 0x26a627989a897cf 0x20ea5f4c0fb091d 0x2fae00880170036) (w 0x20fa5f6c1a50565 0x2fbe4ab8011002e 0x2fc603f80770161 0x2dc25f9c705177d))))) (q (q (q (q (w 0x13142424b7180e2 0xde25fbc6d917eb 0xd041b94bf98692 0x5d42b3887a97f7) (w 0x4844d74bfd82de 0x173435c895097ff 0x1ee417b4c018b8e 0xccc0ef87ca9807)) (q (w 0x34c2474c05858e 0x30262e686b6980f 0x129a605c26f0c75 0x1a6435d4c0d8a56) (w 0x304633d86fc981f 0x2dc65f88b71120d 0x2fc24c1c66f1305 0x8843744bf188da))) (q (q (w 0x8843774c13843e 0x1c144d54c15843e 0x17342e486e8982f 0x2fe63868bf89833) (w 0x306e34181230955 0x171c3d988210bbd 0x304a60fc1f9183b 0x296e10f821d14b6)) (q (w 0x308612a87330f4d 0x1fda611c02d0ad5 0x1292612c4530f66 0x177a613c67f076e) (w 0x1ce43ee4c2983f2 0x2d12615c02d071a 0x1c045154b4586a2 0x2efa617c601185b)))) (q (q (q (w 0x30ce3808c3186aa 0x159a141c17f0505 0x1c045ed4c358b96 0xb343ce879e97b7) (w 0x30e631c858c986f 0x30ee10f821d0569 0x18ea604c5c71811 0x154c31d4c3d8f3a)) (q (w 0x31060fb86be987f 0x303a621c3890905 0x16e43164c0f85d6 0x100c54886b6988b) (w 0x157431d4c478bb2 0x3126028858c8abb 0x312e110821d16f5 0x1622626c5530acd))) (q (q (w 0x279a627c42d0866 0x3122628c669061a 0x14b437b4c49809e 0x3156168833298a7) (w 0x308a62bc5530ac9 0xc345404c238312 0x103c2b54c598cd2 0x48c1624c5b8812)) (q (w 0x123a62fc68318bb 0x194c36a4c6188e2 0x1e944154c638542 0x1b9a632c5c71852) (w 0x1baa633c5cd0b92 0x31ae1918c698d3a 0x2544477899712a9 0x1c0438c88f698db)))))) (q (q (q (q (q (w 0x23d4386895c98df 0x103c2b24c6f98de 0x318e3348c6298e3 0x31ce2dc846d0c59) (w 0x16e463ac3b70b2d 0x154c6244c778c02 0x150421586e698f3 0x171c61a4c7b8a0e)) (q (w 0x176c0fb86b8986b 0x19bc238898e98fb 0x1576358855c931f 0x1574548ca910d71) (w 0x3206021837e98ff 0x28e62ed8a3918f9 0x72a63ec5e90335 0x5c4194c838056))) (q (q (w 0x3102642c0110036 0x180437e4c4183f2 0x322623889a4990f 0x11b4645c5b907b1) (w 0x1a8438086d4991b 0x1a0c1614c8f8cd2 0xc344478b0a9923 0x19ec300859e9617)) (q (w 0x325618f86ea9927 0x2faa640c1771901 0x5fc2b54beb91e2 0x171c2e58564992f) (w 0x326e34e86e89933 0x26aa64ec6071455 0x19a418b8c9f8bd2 0x25422e80ac9943)))) (q (q (q (w 0x2a0e2f98a829947 0xb12652c13505a5 0x6c1c04ca7833a 0x32ae20184829953) (w 0xd245d2825f06f1 0x20a42ee4cad8e1a 0x20dc2fe4caf8fd6 0x32ce00888329963)) (q (w 0x1aea65ac2f31459 0x9343d14cb78d2e 0x6d42cc4cb9848e 0xc646474cbb8c0a) (w 0x32fe3808ca0997b 0x6c00880171081 0xd041ba4cc19242 0x331619b83669987))) (q (q (w 0x165a663c5d90d7d 0xedc30084af0caa 0xc841b34cc98b72 0x193c37e4ccb85d6) (w 0x324c6648597056e 0x324e1db867f0c02 0x1a0c1dc81250955 0x32841a686f69993)) (q (w 0x72a650c6a10e02 0x31ac4e34ccd833a 0x1bb634e86ec999f 0x25aa668cc250a81) (w 0xac2669c4f909ca 0xcf45d24a27944e 0xcf45c64cd58e1a 0x2e36386825f04b2))))) (q (q (q (q (w 0x17f266bc1a70395 0x16e46494cd9906a 0x25c64b884a49927 0x163266dc4070d6d) (w 0x154c2d38bc7085e 0x18045764cdd834e 0x7e42b34cdf8b72 0x309e2388c2699c3)) (q (w 0x16742cb823b03e1 0x1b542f4864f0d4a 0xedc1ee4ce38dae 0x11844b54ce58b72) (w 0x11740554ce788ae 0x1a943694ce9812a 0x33b6193896099d7 0x7c451785e90da5))) (q (q (w 0x33c600b8c8099df 0x1804379864f0b31 0x165a679c5b70e0e 0x18042c986f30c9e) (w 0x33ce38385b719e6 0x33d628385010fd5 0x2fba67bc5f30ddd 0x25525f7c9570036)) (q (w 0x5c6594cf98dd2 0x133c29f4cb39276 0x14942958bea99f7 0x33fe227854299fb) (w 0x340612f825903e1 0xa6a666cccd0581 0xc2c681c17b02ee 0xec41dc8ca89a0b)))) (q (q (q (w 0x341e1db84a69953 0x34264f483a507b5 0xf72513c327144d 0x6e203bc46d00ee) (w 0x342e2ce85970476 0x3436038846d07b9 0x343e1ee803907a9 0xa72688c3a507a9)) (q (w 0x69c0e44bb7976e 0x2caa68ac17f1a27 0x4942534b2b85ce 0x11e41c14d178772) (w 0x346e34a86e69a33 0x25e268ec60714cd 0x2b268fc5e709e6 0x1bd2690c25b0126))) (q (q (w 0x2d2a691c60906ae 0x19c45124b4b86a2 0x349613d82a0944b 0x1b4c5db8c7d0535) (w 0x120a63ec6470c9a 0x14b437e4d278ac2 0x313e62785409a53 0x20a2695c0530759)) (q (w 0x34b62ee838f0fb6 0x34be2428203005a 0x34c619281ab055d 0x34ce21584270b11) (w 0x9441b54c4f989e 0x34de29184a49a6b 0x34e630085b90b2d 0x166263bc67b18ed))))))) (q (q (q (q (q (q (w 0x1b742cb8add95ba 0xbc435c4d3b8ce2 0x34fe41085dc9a7b 0x1c7c3474d418e66) (w 0xa726a2c5c31a87 0x147c5974d4781d6 0x57411e809c965f 0x19842484d4982be)) (q (w 0x3536039882c9a97 0x1e46a7c0ef0261 0xcf41848b069aa3 0x19a41514b078e1e) (w 0x2ab26a9c71b0547 0x4344164d558cfa 0x1c5c3684d57820e 0x356e27e849a9ab3))) (q (q (w 0x357633285e10da1 0xd045c28b9506ed 0x1c2c2a44d5f821e 0x358e09c882c9ac3) (w 0x2c0a6b2c68116d9 0x2c0e3878343170a 0x359e33c86011719 0x15ca4d3c111134d)) (q (w 0x1645ab4d698bae 0x35ae2f1863296af 0x35b616080590259 0x1a2a6b7c10b1059) (w 0x45c2544d718e22 0xdd430c8c169ae7 0x2ab43048b951aeb 0x8ec2ca81ba9aef)))) (q (q (q (w 0x1c14556459580ca 0x357e38c8d5e9af3 0x1a2a6bdc0750261 0x54a38ac65d0e2a) (w 0x35fe0438d7d81d2 0x35c26c0c075175d 0x27e42554d718cba 0x2d9c17f4d83822e)) (q (w 0x13f429d4b67861e 0x361e03983829b0b 0x20b259dc5c11675 0x41c0868d8980ea) (w 0x3636086812e9b17 0x41c4164d8f80de 0x364e2de868e9b23 0xdda6cac6751ae1))) (q (q (w 0x22626cbcb0f067a 0x15c0984d998e32 0x4440954d9b8256 0x367e38689d49b3b) (w 0x368639387d3071d 0xa7c6d1ca9b0335 0x8e434081ba9b4b 0x36a621783ae9b4f)) (q (w 0xa726d5c71906ed 0x6542b84dad8cde 0x16dc3444daf8bca 0x3a44164db18ce6) (w 0x164c2cc4db381be 0xd445714db58b2e 0x36e62ab85709b6f 0x49a6ddc70715e1))))) (q (q (q (q (w 0x1b626dec0e900ea 0x1c445784dbf8bc2 0x183c5cc8b4e9b83 0x1840dd4b99836a) (w 0x37160ce82ba9b87 0x36ee338865f1b75 0x371e18984f71319 0x19cc2d985571b69)) (q (w 0x2bc632f8af09b93 0x197c2f089891b81 0x37361db83d49b97 0xbfa6e7c4710915) (w 0xd241bb86f9046a 0xe5c2454dd194de 0x375611781ba9ba7 0x2dca6ebc4690c65))) (q (q (w 0x31041b540f581ea 0x11a42a64b7385e6 0x376e25984849bb3 0x37760b88173055d) (w 0xdf41bb82dd05c1 0x377e34a863a85bb 0x32026f0c1a70565 0x378e14c829d04f6)) (q (w 0x58a6f2c6090df1 0x379e37c82418482 0x37a607b83990919 0x1c5c6f5c46f0a95) (w 0x277e03c89de9bdb 0x321a6f7c4690a8d 0xecc2cb4c878cf2 0x37ce33c860d1be3)))) (q (q (q (w 0x2d826fac09b02c5 0xb2c6054b618cf2 0x37e6238897c9bef 0x31d26fdc2690c75) (w 0x1c2c4fe4dfd8cfe 0x2d4e3328b529bff 0x23ea700c2130331 0xc4c36b48fb872e)) (q (w 0x381603c81309c07 0x1b524d2c67f1349 0x381e38286650626 0x124216ec2dd0531) (w 0x148437c4e09872e 0x181c29786f89c17 0x199c27b86d89c1b 0x34466878d109c1f))) (q (q (w 0x4a2708c6930c75 0xce07481530066 0xd92709c6a11a45 0x10f42554e15864e) (w 0x170c512443d8952 0x386619383669c2f 0x386e247841b0921 0x286270ec25306d1)) (q (w 0x198c14e4a19872a 0x1c86390868e9c3f 0x12a2710c4e70919 0x129a711c4a500c6) (w 0x28821dfc121077e 0x11dc00b4a218cba 0x27a425584a70872 0x164030867507ba)))))) (q (q (q (q (q (w 0x33ce3398cf293d3 0x190469dc6011a75 0x5a344c5b70d12 0x4340b14e2588ca) (w 0x38a61cb856e9c4f 0x33b2715c1a71451 0x34c1484e2d8a0a 0x38263358e089c5f)) (q (w 0x11c44d4c6671351 0x199c0768ad69c63 0x4a2719c47115af 0xcec1b94e3581a6) (w 0x38e603981289c6f 0x1be271dc0d30255 0x1c6c2a44d759aea 0x45428d89ae9c7b))) (q (q (w 0x38fe0868128935f 0x151a6c6c0731b19 0xe4c1eb4e4188be 0x14646ec4e4388be) (w 0x1c6c18689c49c8b 0x392611a86289c8f 0x3cc725c3970919 0x12b44f980169c9b)) (q (w 0x393e23a848e93e7 0x18ba675c5e119d5 0x390c4f94e518462 0x27ce03981150772) (w 0x151a721c4751c11 0x1c6c4e84e538a3e 0x3956034812893a3 0xf5a6e3c6671b8d)))) (q (q (q (w 0xedc2cf4e5780f2 0x13bc2a34e598cfe 0x397619382b09cb7 0x269272fc4771c45) (w 0x27a42ce4e6188f2 0x16ec1db86751a16 0x398e075812a93d3 0x19d4732c5c315bd)) (q (w 0x39a604280b09ccf 0x2d4a735c3191389 0x18c2736c6a10632 0x10ec3154e6f88ae) (w 0x1c047094e718c66 0x16fc1cb83d49c27 0x3822739c3b108ae 0x3ac0a74e7581e6))) (q (q (w 0x39e60dc85989cef 0x26b273dc4cf0905 0x373a73ec29f0cb2 0x197c6e04dcf872e) (w 0x29b623b8a6c9b83 0x15ba73fc4770951 0x38042b74e818caa 0x380632186550aea)) (q (w 0x4ba721c0e31c85 0x3a160898e8380e6 0xd926b6c1131ad9 0x5941b54e87863e) (w 0x3a2e38b89c49d13 0x1b42746c6830589 0x199435085e10e02 0x3a4633e8aa49d1f))))) (q (q (q (q (w 0x1a2e32e86ff0d15 0x122a749c3430575 0xa7a74ac4e90cce 0x2b5274bc0f30cde) (w 0x3a1c15d4e998cee 0x3a6e32b82c09d0f 0x30ca74ec3cb0259 0x19dc59d4c338cfa)) (q (w 0x3a7e26286d89677 0x3a8613b866d053d 0x1bca751c90b0259 0x147464e4ea58a32) (w 0x3a9e1688364993b 0x662754c7930361 0xbc41b34eab8422 0x343c20e83a49d5b))) (q (q (w 0x116c68e4eaf87aa 0x20e268ec70b07da 0x244400b80110036 0x2f261a78bc89d63) (w 0x96c0f88a690606 0x3bc41c4eb384c2 0xf0c68c4eb581c2 0x346633f84a70952)) (q (w 0x3ade06f80e91071 0xacc19080b51459 0x287a75cc2af1a62 0x1a0415e4ebb8752) (w 0x28863398a209d7b 0xfaa75fc6790b2d 0x3222760c40f0966 0x1a045264c898cfe)))) (q (q (q (w 0x180433c859e949b 0xcac19689c69d87 0x3b1e02181989d8b 0x3b2618987190dad) (w 0x3b2e06a80d70e71 0x3552712c4551c49 0xb540f84d55869a 0x1b5436882171d9b)) (q (w 0xac39c8ec09d9f 0xa3c35d82910d72 0x3b4e08782ba9da3 0x240c1484ed595a2) (w 0x373e3358dce9207 0x34de33d84771a6d 0x309276bc2f50d75 0x14ec34b8407084e))) (q (q (w 0x133c35d86bf0936 0x9b4017872c9db3 0x1204148829504d2 0x3b6e08b84a68e5b) (w 0x103c2ae81ff1a81 0x63a6a0c6bb0d72 0x1cd43c3810117da 0x1afa76ec7a30f3e)) (q (w 0x3b7e17a828f03fe 0xbfc5b386531685 0x19f41a1870f06ee 0xacc029849e9687) (w 0x109c1d74b678202 0x3b8e282849c9dc3 0x2172772c7eb0d3d 0xe9c2504ee78b52))))))))) (q (q (q (q (q (q (q (q (w 0xa7406088109dd3 0x399633b8e649dd7 0x1a540ba81730c75 0x3bbe2628a0a9ddb) (w 0x1cf254dca9b170d 0x10bc03585ff1036 0x72c2c5858d04a6 0x5c42dc887f1796)) (q (w 0x5d40b78009000a 0x217477685a303ae 0x206e5db8eea83af 0x2e1e0eb830b10d1) (w 0x2d3c52481ed0375 0x2e1c40d863f0e1a 0x2e2c13b8b4f00c2 0x3bb444881d710d2))) (q (q (w 0x177c40e873e83af 0x2ff42b4840b00d6 0x72c12985bf10f6 0x2400281711796) (w 0x75c0e9817502de 0x21a2002c5a310ba 0x19a413b8005174e 0x2042002c1d7111a)) (q (w 0x342004c1130212 0x3bc40841d38c86 0x18f436d41d781c2 0x2d1442346db84ee) (w 0x162c12282530be6 0x5c436d88691796 0x21fc773885d02ea 0x1b6e73288890d02)))) (q (q (q (w 0x5c415c8e550395 0x21fc773885d02de 0x1b6c73288890d02 0xae40878b768573) (w 0x1b6e234862c8573 0x2d2a40dc1b51639 0x2c7613b88478d02 0x163403483a700cd)) (q (w 0x204415d823d0396 0x5c407080ef0012 0x16a415c817502de 0x39944448b1d10fe) (w 0x6cc0eb481190ba 0x2daa0d9c2b91022 0x16ac43d81d7876e 0x11e452b801a8573))) (q (q (w 0x15c42b78c810726 0x377c44648118bc2 0x165c44886031022 0xae41db8c77036e) (w 0x1a040ba888302e6 0x21fc2d5887b0aae 0x377c44842b98b52 0x20460ba81730c02)) (q (w 0x295e0ba81731c21 0x1a5427e8aa51121 0xe9c52b863b0936 0x5d40b988110b2e) (w 0x16a443f85570d02 0x21ec33682b910ea 0x2224002885d0b56 0x120a0bac2771cca))))) (q (q (q (q (w 0x21c435282b99d3e 0x6541c3839703e2 0x28bc2f085710ade 0x220c0b68175111a) (w 0x155c002866d0366 0x16a443f85ab10f6 0x16732888910ba 0x1a40b6c0eb024d)) (q (w 0x140b781710396 0x9dc5d3400590ba 0x16087800482eb 0x342a0d9c55718ed) (w 0x196414f48118cfe 0x21d60ca8a9c90e3 0x2ab243dc4711c11 0x1aa43fc6010cf2))) (q (q (w 0x155c63a48838e8a 0x1bf432884ae9113 0x1a5428286e6911b 0x295e26784849123) (w 0x282254ec5dd0d71 0x19e437b4aa581d6 0x2d1608889a4963b 0xacc5a5c0fd1cc5)) (q (w 0x14432817302e2 0x2c3c5af8a8a800b 0x181c7374b0f9b2e 0x2dae07e812a96bf) (w 0x2dde33985b715a9 0x21a24f8c2e713e1 0x71c122835d06e6 0xc7c07e812700d2)))) (q (q (q (w 0x5cc0b88ddd0566 0x4aa0b8c2e702de 0x219456680790012 0x5cc42e828f02e2) (w 0x26002886102de 0x107c1d286651b7d 0x120c2628153007a 0xa4a0b8c47f070e)) (q (w 0x14430816f02e6 0x1efa002c00901a6 0x2617c838f0fb2 0x2b820b7c4f10da9) (w 0x14842a4417381a6 0x21863048b9490bb 0x18ea432c4390a9d 0x109c50f48698d36))) (q (q (w 0x206e340881a959b 0x34ea344c7070d11 0x191445a4ae18b6e 0xb9c5ee4b878c86) (w 0x2f2e0858e60976f 0x196a5eec31313d9 0xb8c066813d0d5a 0xb8e380887e819b)) (q (w 0x1a2a356c0f31d69 0x19e4344468b8ce2 0x21fe38c8bdc8d13 0x2e225d5c70b1755) (w 0x16945bd4b898b4a 0x2ff62d28c7897bb 0x33aa63ac6731b69 0x1c446e54c778cca)))))) (q (q (q (q (q (w 0x274633489d098f3 0x39b25f4c66f17d1 0xc2c73b4ceb8e02 0x28862dd8a209a77) (w 0x31326cbc5c71d81 0x134c6214db58b4a 0x360e3418d829b7f 0x2eb268ec3f91a39)) (q (w 0x19f46504bad81e6 0x31f631e8c7c9943 0x2c3a5e0c6691781 0x1a045cc4b0f8e1a) (w 0x33be3348cee9733 0x28e25e3c5a7178d 0x1c146bb4a3983ea 0x166c324859e9aef))) (q (q (w 0xd4e1a98b988b37 0x32aa2cfc405188d 0x1046844b9989a6 0x16ac49b4c4787b6) (w 0x61c4de4cab8b52 0x131c26683ea9a13 0x29162a98a449b97 0x33c26eec4f11cd5)) (q (w 0xc645a44cf18036 0x2d2633384f701f2 0x28b26efc5a51489 0x87c16380b51892) (w 0xacc0e48293051e 0x140d382691486 0x7240fb828e945b 0x28b60d38269145a)))) (q (q (q (w 0xa4a708cc4b0391 0x28b61348a2d0042 0x69c2d38e558396 0x2f1c2e481870aa6) (w 0x2f1c2e48a2c9cc3 0x154c0d385a70396 0x39963f8863a945b 0xa4a736c0d705ed)) (q (w 0x146d04e6f831a 0x39de3818a2a9b43 0x1b5a6f5c70b1bd5 0x1c444da441d883a) (w 0x30c633e8c309d3f 0x3ad616382c9055d 0x88410f8a8d0b15 0x1a843828b1c951b))) (q (q (w 0x321649d8c84963b 0x3b06350867d0cb5 0xc5e2f483170dad 0x2572773c7051c05) (w 0x3bae46388df1342 0x1c8c23484eb0a9d 0x3bc62d588ae9ddb 0x3bce3da88090a1d)) (q (w 0x132c2414ef592aa 0x1ce46d08ef787d6 0x9c41594ef9800a 0x29fc2414efb81fe) (w 0xb465a4efd89a6 0x1424284830d76 0x1c9c3ab80d8996b 0x7d40c84eff800a))))) (q (q (q (q (w 0x35ee0778d7a9e03 0x368e3378da31d2d 0x183c37e4f0381e6 0x16842e88b009e0b) (w 0x21942a44b018cf2 0x3c1e267853a90cb 0x3c2607f81011dfd 0x152a785c4f10db1)) (q (w 0x1aea786c46509de 0x8547664f0f85e6 0x5740a6814f047a 0x13c082421582be) (w 0x129a082c2b1055e 0x1b9a11ec05700b6 0x1ba2766c69b0a12 0x1fa41d74f1192e6))) (q (q (w 0x3c565fa85469e27 0x14284850b138d 0x3c663818c309e2f 0x3c6e2a084050a7d) (w 0x164253ec00514f9 0x144824591800a 0x2ef60028bbc920b 0x1c9a590c0051641)) (q (w 0x140054727800a 0x1cae002872a8017 0x1cba39cc0050e71 0x1439a472f800a) (w 0x1e8e00287a28e6b 0x1e7a3d2c0050f49 0x14399479f800a 0x1e6e002879a8e67)))) (q (q (q (w 0x333a0efc00503bd 0x144e34ccf800a 0x30de0028c36938f 0x308265cc0051971) (w 0x145f04c21800a 0x30ae0028c2a97c3 0x3012632c00518c9 0x1475c4c05800a)) (q (w 0x3b160028ec49d73 0x240a396c0050e59 0x147684903800a 0x35060028d409da3) (w 0x3b72765c0051d95 0x3a44834005800a 0x1edc4014edd81be 0x22262da88889e3b))) (q (q (w 0x1e8a78fc5bf142d 0x1cbc4184f218e6a 0x9444e34f238bfa 0x81c3164f25984a) (w 0x1c9c39e42138426 0x63c39a878a9e4f 0x3cae28586ee9e53 0x18ec24284b51dc9)) (q (w 0x3cb628286ee9dcb 0x252a40ac63b102a 0x213a797c6710ce6 0x24bc00d8011002e) (w 0x179c23086289e63 0x3cd639c83ea9e67 0xd9c1b583211971 0xacc31c858a9e6f))))))) (q (q (q (q (q (q (w 0x1a0c08e84a89e73 0x106c20e4f3b88f2 0x10760c382928837 0x2802430c8611af1) (w 0x85c0a94a018ca6 0x45c15f4f3d8432 0x135279fc6590c96 0x3ca226ac7b30ffe)) (q (w 0x3d0614782910056 0x271c5d182271485 0xbb426984cb1d8a 0x1cac4d94f4385ea) (w 0x3d160c5828e9367 0x1fba7a3c0b51dfd 0x17f27a4c50309fe 0x19dc6b842218442))) (q (q (w 0x3d362d588a89e97 0x1ec063808d0295 0x366c098812b0fa2 0xfcc0f280d3142a) (w 0x121426289ba818f 0x3d3e1b680c706de 0x173c2e884690c51 0x3d4e0698b6a9ea3)) (q (w 0x3d5e2428f55893a 0x131426786d712a5 0x31c2428f598b9e 0xfe41f98f4f1e62) (w 0x31e1b6836f07fa 0x173c33585b51c51 0x14144b04e298ba6 0x3d6e076812a9e9f)))) (q (q (q (w 0x9a41588f5d81fa 0x244418f834111b6 0x34c4de40c7818e 0x3d862d885989ebf) (w 0x19645ad4f639276 0x3cc6cd829d1bc6 0x1942cb4de38cde 0x3d962e985d10b32)) (q (w 0x3d9e3f787e3075d 0x1b4a01ac0351a9d 0x353e2e785d50cd2 0xa627b4c1a7055d) (w 0xd40f280eb0336 0x3243e84f6b86da 0x3ac6cd812b053a 0xdb401a8f6b0cda))) (q (q (w 0x3260d381cc806b 0x230a1b6c2691ed1 0x4c201ac035018e 0x1f42063c12f0182) (w 0x3cd27b4c1090226 0x16a44544f6b8202 0xe5c335856e9edb 0x364a7b7c5d30b9e)) (q (w 0xf4c4ed4d938e3e 0x15bc2b886291d8e 0x174c2e785d103ca 0x344c46d43d38b7e) (w 0x122406989e71a27 0x3b1c1cb8911099e 0x15bc2b8838702fe 0x189c1b88f3112a6))))) (q (q (q (q (w 0x9141e987230e32 0x22a42e985cf03ca 0x3db41f983fd07f2 0x12a21b8cd93129e) (w 0x13f42828cc10222 0x112c79884cf0a76 0x17442df86291ea2 0x173c1fe83f907e6)) (q (w 0x69c15e88da87a7 0xf4c4ab4f51833a 0xf4e2e885d50dea 0x5fc1468a790ae5) (w 0x133c5058f510392 0x1c343138f3112ae 0x24444a983d30e46 0x19b433586651186))) (q (q (w 0xdc431e86430c8a 0x9146c9894f1eda 0x173c1fe83f907e6 0xdc649d88a9006a) (w 0xa7a1e9c5d11c15 0x61c4618a7981d6 0x364e12281c902fe 0xafa705c1a714a5)) (q (w 0x29e27a8c2bd1b86 0x370c15e4f6d84ee 0x276a6e1c2770586 0x9142d380c900d2) (w 0x276e45488db06e2 0x7947b68b250335 0x276c6e182770c7a 0x15642bd803503d6)))) (q (q (q (w 0x67476949db86e2 0x169c01a82450392 0x230c4548371030e 0x230c0c38d1313b6) (w 0xdc42d3824513b6 0x1a0c32d43719152 0x9dc2e985d508e2 0x19e437a49db8cde)) (q (w 0x3db639c8f129a27 0x254a7b8c7a51961 0x31d47984f739c1e 0x197436847218e42) (w 0x353a7bac5cf0baa 0x3dde4a981eb1616 0x166449d863d0ae1 0x73c0ce817f030e))) (q (q (w 0x174c2e785d1039a 0x15c4763856e9ef3 0x174c2e781e51d8f 0x26f406981309ef7) (w 0x364c03488a90382 0x1a0446d8f7b190a 0xa142cc896f0c7a 0xfe41fe85d31ef2)) (q (w 0x251445485d107e6 0xafa6c9c24506e2 0x3d943e881b90212 0x15cc31e86450736) (w 0x5fc0c3893b0ae2 0x9146c9819d0392 0x22a401a85cf03d6 0x364e2e98371128a)))))) (q (q (q (q (q (w 0xe9c0dc8b47093d 0x19142cc85971eca 0x3d3449d8f7b0c7a 0x7ac6fe89211b26) (w 0x1c844a78285006a 0xff42e98371128a 0x1c862e883f307f2 0x18ea5a3c0d51221)) (q (w 0x16e44a24d938fda 0x3da44ee4f4d86e2 0x3d3439049dd8fa2 0x3d3607f849c8e43) (w 0xb0a7b4c6791af1 0x251401a8681021e 0x3de639088c306e2 0x3df607080ef0fa1))) (q (q (w 0x3dfe031805f02c5 0x3847c0c1070255 0x18402e81629f07 0x35447c183809f0b) (w 0x38c0954f87910e 0x3e1c39088c29f13 0x126c27e8f7e9f17 0xf0c49083a7006a)) (q (w 0xd61b889451f16 0x2e9a7c5c0610371 0x230a7c6c63d0c9a 0x164093872101d6) (w 0x3e342d081b900c2 0x17443908f791186 0xdc44a285d303d6 0x1845914035806a)))) (q (q (q (w 0x13146ad854686e3 0x3e1c46182f10d76 0x1a547b283b71242 0x255c478871712a6) (w 0x173c23786290e16 0x79401a82650ba2 0x3c22390c3a703d6 0x127c78a8483005a)) (q (w 0x151c26284eb1222 0x33b41b284fd05e2 0x19fc46d8921064e 0x9141d387210d02) (w 0x255c478871712a6 0x173c23786290e16 0x79401a82650ba2 0x13f4523472183d6))) (q (q (w 0x6e4676806100ba 0x165c2cd868111b6 0x23c438b89530ba6 0x11bc314870b12ae) (w 0xd413285d10b9e 0x291a591c1eb03ca 0x2c8a02fc06300be 0x175455340638e42)) (q (w 0x14c47c247218ba2 0x1a0433f83590372 0x17442cb859b1d7e 0x174c1fe83f903de) (w 0x2a9e01a81eb00c6 0xe02591c1eb00bd 0x57c50480410186 0x1ec1ef8ab101fa))))) (q (q (q (q (w 0x125c2988b2308da 0x24bc1fe83f9110e 0xe9c0f2826500c6 0x7bc1ac8957154e) (w 0x39e2031c03503d6 0x18c490867f0786 0x2a9c2e981eb0ba2 0x1ec087812e80c7)) (q (w 0x7ac01a81e504ca 0x1c8424d406380c6 0xe02558c679074e 0x2c8e09480e901be) (w 0x6e455883b71241 0x18c33c85991eca 0x7ac2e985d1154e 0x2a9e13b8f0280c7))) (q (q (w 0x18a558c9b3093d 0x2a8415740638b72 0x255c33c86fc9cf3 0x17442ea831f064e) (w 0x3a562388e949e07 0x351a4fcc9f90951 0x3d961b28d4785ce 0x175417382f11ee5)) (q (w 0x34a44ab4f738b9e 0x1c2c37a4f79864e 0x3e1e24c82b49f0b 0x15044974f8d9712) (w 0x255c37e84fd0a42 0x175418f832706be 0xc7c7bc4f8f8ba2 0x159a7bcc5d10baa)))) (q (q (q (w 0x2d027c8c1fb0406 0x19ec4ab4b4185ce 0x24ea7bccf79064e 0x3a927c9c5a51ede) (w 0x3a962e885d50cf6 0x24ba769c3551da5 0x3dd44a94f958e3a 0x3e5e08782c09eeb)) (q (w 0x3e6633b89c30c8a 0xf72705c5a71c15 0x28a44904f9b80f6 0x1a3438e8675125e) (w 0x28a601a88f10d1e 0x24ec70588c30cc6 0x18c4a281a7048a 0x197c5144e0b9152))) (q (q (w 0x18c4a281a71c16 0x3e6446d4a299152 0xaec46d4a299452 0x23c44b08ced063e) (w 0x398c4614e0b806a 0x151c2628a0b05e2 0x23c42378e0b09fa 0x7ac0f2803504ca)) (q (w 0x69c61c8a0e9c17 0xeb439c87e89873 0x9c424c842f1f33 0xad437480490046) (w 0x3245078c390392 0x1a540d3832719da 0x34341bf4f9d8b52 0x1de1ea8077160a)))))))) (q (q (q (q (q (q (q (w 0x2822686c51b1e75 0x79413280410246 0x253c7ce88db03d6 0x23c403189451152) (w 0xee43e88245006a 0xee468687d114a2 0x3e7446d888700ee 0x11bc314871712a6)) (q (w 0x7942e885cf04ca 0x28a44a7892f03d6 0x23c403189451152 0xf62528c245006a) (w 0xf147cd4d0d80f6 0x271a7cfc06307f2 0x382a7d0c2eb05e6 0x236c5288f9f023e))) (q (q (w 0x18a438b89531f3a 0x173c2e8892f08de 0x7ac0f28265048a 0x253c03189451152) (w 0x294601a88f11452 0x24403380fd1dc5 0x17dc3cf406780e2 0x2cc5de872f16f6)) (q (w 0xe9c03383ab0fa2 0x15a40c18189143e 0x3dbc1cc893b0aa6 0x7ac0f282650b8a) (w 0x22a42d4850518d6 0x28a44a78063128a 0xe1c01a88f114a2 0x5c418c88c280cf)))) (q (q (q (w 0xeac0698dcb1d96 0x287c75d84870906 0x17541c380671222 0x11b431487250b8a) (w 0x173c0f581e504ca 0x251436e85330ba2 0xd45288a2900c6 0x9942368d0c80cf)) (q (w 0x19c01a81eb03ca 0x29444908a591242 0x1dc1dc87d080cf 0x48c50480df01d2) (w 0x16a44438c3911b6 0x253c03189451152 0x99423688f11452 0x19c0f5803503ca))) (q (q (w 0x19c1d38f9a80cf 0x7ac0f2826508da 0x1cac4db4067806a 0xe660c281ce80ef) (w 0x26de18f80fd0589 0x1744237870b0c51 0x3f45524a298b9e 0x3de452182b51186)) (q (w 0x1aa528c03511e2 0xad40808aa59e4e 0xeac080849e9a1b 0x248477d8aa51c17) (w 0x18c4a2809f14a2 0x3b4c46d4a518046 0x7240e68a511d77 0x251445485a9048a))))) (q (q (q (q (w 0x994033895700c6 0x3b4e01a81eb03ca 0x251476981a71d75 0x19c4ab88a900c6) (w 0x13142678f749d77 0x19c46c286f29da7 0x244476985d10baa 0x18a422586711332)) (q (w 0x253c2e885cf0e0e 0x255c514892f1d76 0x7ac0f2826500ce 0x29440e44067806a) (w 0x266646d81a70192 0x79413282450cfa 0xd4031894503d6 0x1bd41aa89989453))) (q (q (w 0x17540f282651452 0xd412281eb0ba2 0x19c2d18063128a 0x266603386271152) (w 0x3840778e850fa1 0x29463c3879e9453 0x361634b84cb0d6d 0x38d275dc31f1f09)) (q (w 0x12742428e3581fa 0x3c9e08884a69da7 0x19c2d183a71871 0x26644ab8063128a) (w 0x3dd601a88a911e2 0x3e7631e864d0535 0x12bc13386430535 0xb9c461817f1f3a)))) (q (q (q (w 0x3854507836d0392 0x19c2d182451eea 0x23c44cc8957064e 0x251445481a7006a) (w 0x13f473c4a0f80c6 0x251445481a7141e 0x26644ab832700c6 0x283e088803511e2)) (q (w 0x2c8a4fcc68313f1 0x190c66484ab07a2 0x13f44b089530da6 0x221c2ea812313f2) (w 0x283c46d86830b9e 0xd9417380670c4e 0x255c01a88f1048a 0xbc45aa49f99332))) (q (q (w 0x2d562e785d505ce 0x3dd614880d31411 0x191413b88c316aa 0xc7c09182c504ce) (w 0x794132862713f2 0xd4478806703d6 0x27e650788db0d06 0xd447882451ec9)) (q (w 0xaec160831f0c7a 0x3544d94a0f821e 0x18f45aa8e869ecb 0x914313810f1f2e) (w 0x23c40338a0f1186 0x3e1c73c4a0f806a 0x3a1e0d383271872 0x22a27c3c5bf1275)))))) (q (q (q (q (q (w 0x168c50788db1d0e 0x23c4031894500ce 0x24844cc8957006a 0x61c7c34a0f93f2) (w 0x230c5aa8f9d851e 0x189c74388db04ee 0x251403385a31152 0x255c01a88f100c6)) (q (w 0x99c4fc89211332 0x3a92033ca0f0c8a 0x1640dd49998e16 0x283e3d2883693f3) (w 0x9925aac17f051d 0x7ac0f281bb1b1e 0xd601a806300ce 0x18aa031c6950d71))) (q (q (w 0x19e01a85cf0ba2 0x19a6c7c6750d19 0xc9c3774ea58e3e 0x3e8e38880669f3f) (w 0x236a7d2c70700cd 0x254c4788e9919da 0x24842828ea51f46 0x3e944ab86631b1e)) (q (w 0x3a6478389109d33 0x3e8c316844b12a6 0x14142e785d1006a 0x255c3318d8f1242) (w 0x270c46d4e999f4a 0x363c490850519da 0x3e8c4a98ea511e2 0x24426c7cfa512ae)))) (q (q (q (w 0xbc46c7866114ba 0x3a944788fa312a6 0x3a644618fa512ae 0xa3a033c0671f2a) (w 0x263c4884d8f830e 0x19e2e18066931f 0x14ea74cc03506f5 0x3b46a54ea58a0a)) (q (w 0x3e560bf85769e0f 0x1b9a7d1c26b051d 0x20827d2c5070bea 0x161c0e54fa78e66) (w 0x60c12681ce9f53 0x9fc08c8ac49f57 0xe2c2b44ac588ea 0xeac5c44fad8312))) (q (q (w 0x199c6304faf8352 0x19a418c8f0a98c3 0x2e8a785c5cf0baa 0x38a449d4fb1858e) (w 0x3ed623585469f67 0x3ede3cf81a50e5d 0x25127c2c3551f09 0x12cc35b4fb9834e)) (q (w 0x17547c24fbb8d2e 0x29927c2c67d0ba2 0x255c33e85d10baa 0x255c33e872094cb) (w 0x171477947218a0a 0x4de16781369f7b 0x3ef4167c42d093d 0xca419187a29f7b))))) (q (q (q (q (w 0x3a147be812a9f7f 0x3c2e78589529f83 0x127a7e1c6910441 0x43c7e04bfd97fa) (w 0x404011872e9f83 0xad477d81c9039a 0x20bc2fe8221044e 0x3f162e287ef0f6a)) (q (w 0x4a402a807b0139 0x291c1fc81eb01e6 0x7c7914fc783d6 0x1f44138819f034a) (w 0x41c08682b1056a 0x3bf44888fc701fa 0x13f436e8e871f8a 0x142434a86e90866))) (q (q (w 0x3f0446d832719da 0x3c8e4548f0b11e2 0x251409480751a31 0x17c61c8f7d013a) (w 0x291c25388a9074e 0xfe40f588870222 0x236c67684fd0dba 0x248478588f11f82)) (q (w 0x11a4317405f9e46 0x173c2e887231e17 0x1f4202fc05f006a 0x8f60978b37047a) (w 0x7340c281811779 0x3c2a791c5c5039e 0xd42e785d10e2e 0x54a785c92f12a6)))) (q (q (q (w 0x1a041624f7d811a 0x3c8c0ce89451f83 0xd9418f8323039a 0x3f1e50488549e47) (w 0x4a40348f2304a6 0x1f44059827f01be 0x17c461810f05e2 0x6044824f239152)) (q (w 0x3df27e4c5c5052a 0x3f24069812900de 0xfcc0f283650652 0x12327e5c047098a) (w 0x304c7e44fcd8072 0x3c8c06980471f96 0x1a544548b370256 0x230c178810f1416))) (q (q (w 0x7940f786af063a 0x24bc4788f0b00be 0x13c76584d49e47 0x1ba421984b31b2e) (w 0x4cc6768a070562 0x3c8c46d8269064e 0xbc435c8a0b081e 0x17144788f0b0d2a)) (q (w 0x1356497805f1186 0x380a785c42f07d5 0x173c791c71b09e2 0x2afe07b8abe9f93) (w 0x3a661a087231d31 0x15e43fa832b06d9 0x35431d8b670e6a 0x61c01582690b8a))))))) (q (q (q (q (q (q (w 0x3f2c72589109f97 0x131434a81871276 0xa3c0ff88a901a6 0x1a5435d8a070d72) (w 0x230c7e4895304d2 0x3f2e74c88db00be 0x1f4471fc06f1c7d 0x54c09c803d12ca)) (q (w 0x13ac076848d029e 0x89c78b496583ca 0xc7c4b08a430dd2 0x25944888efd06e6) (w 0x3f2c17382f505da 0x254c34a80350b8a 0x236c02f88c31f92 0x37c11e405f9d32))) (q (q (w 0x248428d81110256 0x17e49784d500be 0x2c2211ec19d0b1d 0x94c42a870b08de) (w 0x1a402c81cd0376 0x67401a85cf03d6 0x11a44fe44d59152 0xf442cc49658e06)) (q (w 0x94c06489451602 0x17440f2807b10aa 0x1a42e981ef110e 0x3a6606489449613) (w 0x2c2442a867904a6 0x23c403484d500f6 0x3ac09488a911b6 0x16847dc44d59342)))) (q (q (q (w 0x1bf418f82b7056a 0x22a42e985d10baa 0x132c7de42b781fa 0xc9431b8cb51dfa) (w 0x3bec15a82b30642 0x19e44a281a70756 0x127c27e83a7056e 0x17c4ab85c5093a)) (q (w 0x166215bc0fd1152 0x174c2e88b098b72 0x69c75d82b4996b 0x17442ea8cb5128a) (w 0x13ac2474cb581fa 0x19bc7c58cb50c96 0x22a426a82b71222 0x25944a980eb03d6))) (q (q (w 0x255c4d088db11e2 0x275215bc92f00be 0xd415b84d58e1e 0xade02f8957125e) (w 0xf4e387834907a5 0x2154385846f0c5d 0xd42e785d104a6 0x1a47818e98996b)) (q (w 0x22a465a813106ca 0x236c50380d311e2 0x254c17885211186 0x3e1446188f112ca) (w 0x24bc02f8957056e 0x17c4ab892f07a6 0xadc4cc8920856f 0x17e497805f12ae))))) (q (q (q (q (w 0xd42e785d10db5 0x17e02f85a3125e 0x9dc2df8a291d45 0x59442a42b7821e) (w 0x17c225846d0a82 0xf4c15b862c87a7 0x141401a85cf0ba2 0x14cc392866900be)) (q (w 0xd6c033805f12ae 0x1b6e1e9862e856f 0xd42e785d1056e 0xade02f89570a0a) (w 0x7c04881390fa1 0x1cac523815f10aa 0x17f478d882f02ca 0x67c50f842f1f8a))) (q (q (w 0x3fc73c86ef13ee 0x289c19380fd0202 0xadc46d83591d0e 0x14c40f781eb06b6) (w 0x125c1fe83f90a66 0x22a402f89570a0a 0x2584185825c856f 0x1c647bb4359806a)) (q (w 0xadc478835912a6 0xade02f89570a0a 0x73c136802d1549 0xd7c1b0828f052a) (w 0x30721acc05f02ca 0x3dcc177891117ae 0x934632492f80be 0xd64627892f06d6)))) (q (q (q (w 0x3ebc2a98c6b0652 0x377c0c38db50816 0x16e44a285bf1276 0xd428283d30c5a) (w 0x253c02f85cf0ba2 0xbbc60e435980ce 0x27dc4af828f125f 0x36d420583591542)) (q (w 0x251449d81871bbe 0xf4c31685b90b7e 0x253c01a85cf0ba2 0x1abc02f850500ce) (w 0x22a415b88c312ae 0xd6439286da86b3 0x14cc01a85cf0ba2 0x19c02f89570a0a))) (q (q (w 0x36f44ee435986b6 0x3b5402e81bb0d02 0xd0408781630576 0x2d1a36dc3f903d6) (w 0x60449d80051c52 0x281c147802b030e 0x3bea4b2c2690b8a 0x25140028999834e)) (q (w 0xac0c3818113bb 0x1714503828f12ca 0xcb4195896584d2 0x2b447bf859a944f) (w 0x16e4316846d013a 0x173c1fc81eb0ba2 0x39b44884a29806a 0x6142df8f6f137a)))))) (q (q (q (q (q (w 0x398477d87351276 0x58a523c1a71c16 0x17f4514842f1546 0x14cc2988a47128a) (w 0x141424b83fd07f2 0x20dc3d1805f1122 0xbd439987b90f4a 0xb9c1bc871912a6)) (q (w 0xd64478831f006a 0x171415b88c3144e 0x289e4ab832b065a 0x25141d385b90b35) (w 0x290c1b6819d143e 0x174436d88db144e 0xff41fc85330a62 0x230c02f8957092e))) (q (q (w 0x22a41ac88f1056e 0xd6638c8952856f 0x26ca513c6651ef5 0xa54136849d005a) (w 0x3ebc0c38ddf051e 0x16e42df89451276 0x173c2e883d30c5a 0x17c39082a5006a)) (q (w 0x254c1788067129e 0x1b7453288a90e02 0x23c415b89a11186 0xadc36e8a650e1a) (w 0xa8468a89449453 0x353a523c64d0cf2 0x230c15b87010632 0xadc31e8a4694cb)))) (q (q (q (w 0x3112523ca2911b6 0xd42e785d107a6 0xab47748b009547 0x7bc44381e5033a) (w 0x16c42b841e58ba6 0x1cd43d181831276 0x734080817f0046 0x79477d849d0392)) (q (w 0xadc2e985cf0b8a 0x28a446d83250642 0x7240118aa483cb 0x69c70580c91df6) (w 0x244433781e5128a 0x17140b283611db2 0x79602f8a2911b6 0x12840f7c07b15a5))) (q (q (w 0x132442a87eb084e 0x14fc2a08f1b04a6 0x17140f2836b1e6e 0x17c0758a2911b6) (w 0x8c0ff8f2083cb 0x14dc06481c90d7e 0xc8402f85c506c2 0x3c0c4a281a7064a)) (q (w 0x101c35f4ad189fa 0x3cdc3f584d10a86 0x69c7058efb15a2 0x140c27f8f03128a) (w 0x236c2e281e509fa 0xad20f2c05f1452 0x2a8c4a281a703de 0xd94129885501d6))))) (q (q (q (q (w 0x22a451488db03ca 0x70c018873483df 0x3fc73d80dd037e 0x104c3ae82af16ce) (w 0x271c31b89730816 0x303c35d86bf1972 0x171428184ff0a6e 0x91c1268a6512a6)) (q (w 0x28a446d836706ca 0x254c0f281ef00be 0xc646188a914ca 0x55c42a807b015d) (w 0x13244e3814f089a 0x13f429f8f1b098a 0x291c7c786fd0896 0xc7c192835d06be))) (q (q (w 0xd42e285d10baa 0x3ac51488db056e 0xbcc17582e700be 0x7240118d0c81bb) (w 0x25140d380c91df6 0x236c0b283631546 0x22a406e805f1452 0x271c213849a8047)) (q (w 0x14fc78d82470992 0x171401183690a82 0x37417982eb00be 0x55405740239152) (w 0x13ec0a7807b08da 0xd41fe83f30cde 0x31ca0aac05f0a66 0x79601a85cf0ba2)))) (q (q (q (w 0x69c15782830391 0x1bf40aa81e5128a 0x5941b18855148e 0x236c15b85d10baa) (w 0xb9c02f80eb1452 0x8c27e88a901ba 0x3e1c316415592a6 0x13442a1844b0b3e)) (q (w 0x5541b48247138e 0x374011850309fe 0x174401882eb05e6 0x230c01a85cf0b8a) (w 0x22a4532895300be 0xc62688cfe8047 0x367a011c02311e1 0x8e15b8023006a))) (q (q (w 0xd94190832512c9 0x3760118a2911b6 0x12740aac1010e5d 0xc843cf41ef9df6) (w 0x91c0df81ef1486 0xa3c06e81850302 0x28a446d82690b8a 0x3d647ab40dd8046)) (q (w 0x3dcc4a989110e02 0x23c406e82e705e2 0xadc02f80231152 0x18ac1738f9c81bb) (w 0x173c2e8870d17f2 0x8c4548269006a 0x7be15b8a2911b6 0xc841928f0313b9)))))))))) (q (q (q (q (q (w 0x6fc52142838b8a 0x604141836507e7 0x9a41478185030e 0xff631e86d28507) (w 0xbc44a987010de6 0x37427e828305ce 0x175445481ef11e2 0x236c15b85cf0ba2)) (q (w 0x162a011c0231452 0x1f4206ec2230456 0x215402c8075179a 0x17c0b280eb024e) (w 0xa0e4f7895283df 0xb0418f81ef06cd 0x1a0c08b82770586 0x329a15bc0231242))) (q (q (w 0x104e14781c904ce 0x1c922cfc0f10259 0x173c2e8862b144e 0x17c2998067006a) (w 0x230c0c3893b0b7e 0x259647888a9056e 0x3c6c3fdc7fb08a5 0x94c65c8c7b0a82)) (q (w 0xa3c209863706c2 0x17144ab8c6b12ca 0x8c4908683022e 0xadc461805f063e) (w 0x175469488a911e2 0x8c49086830ba2 0x17546944965863e 0x2a847ba49dd8ba2)))) (q (q (q (w 0x45c4ee8a2792ae 0x215401189210d06 0x259402f836702ca 0x277647882b71186) (w 0x21544ee8355144d 0x45c02f836702ca 0xadc46180231242 0x282215bc96511e2)) (q (w 0x3ac42a89658222 0x3de402f836702ca 0xadc46d80231242 0x6fc14749dd91e2) (w 0x9a41b28a279486 0x3de44ee88c31453 0xadc46d80231242 0x2c3b242b791e2))) (q (q (w 0xadc4544105820a 0x15c41e484aa856f 0x5fc0c3893b0aee 0x24842e985cf051e) (w 0x230c13386450046 0x1a0c79f8c91057e 0x22a40118921022e 0xd4185837293bb)) (q (w 0x27456d87d0948f 0x2824094807300f2 0x34c18f83f903d6 0x291c4618a070222) (w 0xadc18f89dd11b6 0x398a0f5c0231242 0xfe601189210222 0x25140c3867f1ec5))))) (q (q (q (q (w 0x290c1b6828f033a 0x24842e985d104d2 0x38ec1484a478046 0x27741a189571542) (w 0x7ac15b8a4711b6 0xade1fc88c31152 0xadc08b8a4711b5 0x7ac01189211152)) (q (w 0xa0a0f5c3f91186 0x7bc29f84cf01d6 0x276c13b89110582 0x7be02f81170d06) (w 0x69c4a2867f179d 0xa0e2e985d1033a 0x7dc12384cf17c1 0x17c2e283690a7e))) (q (q (w 0x5947e342b79152 0x13144c745c580be 0x3ad42e2853f056e 0x3de4454805f0506) (w 0x230c07581ef11b6 0x4440f580231242 0x2fda0f7c0231242 0xade2e785d50c86)) (q (w 0x236c4a28f7906d9 0x1f4415b8cc9134a 0x244406980e901be 0x313c60e42b79152) (w 0x25140c385531b6a 0x190c33289a51276 0x3c6c26284c70db2 0x173c2ea85c50a7e)))) (q (q (w 0xbbc17380231242 0x3dcc48882f112a6 0x253c0f7805f03d6 0x8c49082b700ce) (w 0x3dcc178895305ce 0x44445481ef03d6 0x7be47880231242 0xd0c4ab896106b1)) (q (w 0xd41b9837d063e 0xade0f781eb05ce 0x7ac173803504b9 0x24841418a4303de) (w 0x236c1fc88c30046 0x1eb856e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689138473143709463432919091658756),(4,2515266401832800720248480370884612),(5,220453289377796),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(17,15771435095),(24,563003284902903825),(25,120958896750725),(26,1925297),(47,1925216),(49,69827377856572),(51,2040043),(59,387322213545590788),(91,155035032051733),(93,155037179535383),(99,1204360),(100,3837386668332997222408),(102,5152356035465265054677792212811931),(110,468430992672546863),(122,125906229543045),(130,25994192765705135744663556),(153,571992890495377446),(155,155037179830299),(159,1126021967399051411),(170,14647106637931078631428),(182,12147933320),(183,9445872513900345041084),(184,9335178509518388756565),(185,120960573808661),(186,134153372098741),(199,10773348923201055662084),(200,10773348927599370608644),(204,98967590576260),(205,125355869642884),(215,10847144907794660253702),(216,10847144912193109417990),(217,140203236565207),(220,100067236438150),(221,126455515504774),(222,126456052375686),(233,9039706321523815121043),(235,127008962699430),(239,1806001728584532012),(241,1099003666021966005),(242,15772475537),(245,129199596355625),(246,633902378359536635932738773170),(265,1071984268623061157),(266,70730351792705522560581780),(272,1648378493358686257),(274,30239925592079),(286,752161617890566214),(288,1076482369484349590),(299,8633945523490613641361),(302,106115489988671),(314,15089697890763104739346),(321,1058464113623375911),(332,103366241058964),(337,9445872482560035274900),(348,76473782561670214143615044),(349,104465886920854),(353,1107989974220185750),(359,52232641437718),(366,77379886400860857574842516),(368,1053947328648847525),(369,140204712976574),(383,1053948428361777314),(385,1053946228801650850),(387,1139539361270186146),(394,864795044452089920),(395,1153060607593193645),(408,1432213955031851062),(410,106115690905654),(413,1053948428495978658),(414,9408893426020367302818),(422,9408893424920318804130),(425,9445881510650816422063),(438,463904850171043881),(440,1368199),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(460,3837161484502867968005),(466,1026937276964839556),(479,122060220784775),(482,1035945575865442438),(489,129206642786369),(501,1837526928123871308),(503,923326993851793540),(505,2287643992259836583973),(506,932334193106534532),(509,986377388634980484),(510,9445872513900546457788),(511,119860593524899),(521,40877614981342249843050358738004549668),(525,1153060606586691772),(526,454892702778335252),(542,1108003719927685270),(543,1144045712428294318),(573,1148541612990840974),(574,981902380739747986),(582,120960574849172),(586,34088551882774),(595,122060220711062),(598,123709488226454),(618,140202833617072),(682,213861857525859),(686,4612176966318350024741),(697,1062977070777794724),(700,172881056695165467609009314812748277792772),(712,38387490413869084560539692),(713,1121523314164293729),(714,16040648871),(717,1071984270166769830),(719,117108055801989),(750,1639370194458083372),(751,1639378441399271468),(757,77380034150470326601253037),(760,1135037413527748780),(765,1648386740300070990),(766,1648378493358686254),(767,1648386740299874350),(777,1144045712428351662),(836,17114800359),(837,17114833145),(839,17181909224),(840,1652879343401680972),(847,14905536733288342437946),(853,74357940935341591244529842),(854,99515802632276),(875,1153060608667254972),(877,129207516012727),(886,572017632124321851),(892,1153061708313116862),(893,15302172813),(906,139104933036225),(912,1058446524256346199),(915,213856219611140),(916,1121531005711491109),(917,216055242866692),(918,28110661563314022130049030),(919,218254266122244),(920,616564265711283714835000279132),(921,1751958533056086060),(922,222652312633348),(923,3318039),(924,224851335888900),(925,81919790981188),(928,3252489),(929,3318025),(930,3350793),(933,3285261),(934,3350797),(935,3186959),(938,3350799),(940,3252501),(942,3318037),(943,3350805),(945,3252503),(947,139104663568468),(948,3350807),(949,3186971),(950,3219739),(953,3318043),(954,3350811),(959,3318049),(960,3350817),(962,3219749),(963,3252517),(964,3285285),(966,3350821),(967,3186983),(969,3252519),(970,3285287),(972,3350823),(973,1769972931565568044),(974,14646976032994075500562),(975,1783483730447679532),(976,14757656497436332810258),(977,1819512527466643500),(978,1842030525603495980),(981,3285297),(983,14351828127814722674706),(984,14905230450026009223186),(985,1751958535203831884),(986,1769972933713313868),(987,1806001730732277836),(989,3219773),(993,3350845),(994,3187007),(999,3350847),(1000,129202415255684),(1002,3219781),(1003,3252549),(1004,3285317),(1005,3318085),(1007,3187015),(1009,3252551),(1010,3285319),(1011,3318087),(1013,1824016129241759820),(1014,218259904036963),(1015,1783483732595425356),(1016,224307217989731),(1017,216060880781411),(1018,222108194734179),(1021,1824002384541089808),(1026,3318109),(1031,3318111),(1032,70126220951342272520568966),(1034,66463915080413077356760863464797716530),(1035,15053110685878018850874),(1036,14499708363666732302394),(1037,8781695141208258961583),(1038,3219821),(1041,80273342496875),(1043,3285357),(1046,80273342496808),(1049,1026900988382969956),(1052,954843394345042004),(1053,864771401797632064),(1054,1134987379439861884),(1055,1143994578694602878),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1059,127005875388591),(1060,77380587561805234298069154),(1063,1008886589873487968),(1070,140754602959068),(1072,631425893670486598187381924002),(1074,140752589652175),(1076,69825565777970),(1078,810728206269186100),(1079,8634116662475879710870),(1080,1098994319703179412),(1082,9335097462319832539309),(1085,125908511531156),(1087,16980222145),(1089,1841981044291584004),(1092,1108016365720871127),(1094,631423777755100336306609701014),(1096,572025879535558743),(1101,77078356106902126760206498),(1114,1035946125889560754),(1126,5192928284428129180262052457103510),(1137,3984965149811403989012),(1148,864791743903596608),(1149,8449568142649491169340),(1150,3984965149812410720297),(1151,3837377668281373466665),(1152,15503990919),(1153,262461424171356899302904479748),(1154,262461424171356899304313880582),(1155,1116972980930379896),(1156,125908377272456),(1157,9003038028203050565769),(1161,1143996227424780340),(1175,307042076292124062644452171829),(1199,56631359103055),(1200,69827377741886),(1201,95118830026900),(1202,14429618321),(1203,3837386676579804168214),(1204,563003286044123168),(1205,1117012568181407864),(1206,131401304367238),(1207,1071984270166614182),(1208,77380661402830224169296070),(1209,67624126308374),(1210,1013432525396541492),(1211,1148557009912430812),(1212,9445881522748330311893),(1213,1148539965200285846),(1214,17114521810),(1215,10134519894),(1216,135802303979668),(1217,117112082702469),(1218,1067452076055625780),(1219,134702322122872),(1220,9445872512251077689564),(1221,495453140528439366),(1222,9408979022452780179644),(1224,32039854985043496312889349),(1225,140752589668572),(1226,1148524018187550862),(1227,1148557007965921461),(1228,463918594066292755),(1229,1148541614937571521),(1230,140202833838273),(1231,77380661348783180349800610),(1232,17114259637),(1233,9335151507164830122180),(1234,127008023134358),(1235,135255031472338),(1236,139102516822221),(1237,9445881522748867313852),(1238,120960574963893),(1239,15101255815),(1240,572024229194113079),(1241,243207025469734916),(1242,2097401),(1243,9076622340864583655447),(1244,14295867540),(1245,17181712604),(1246,30240126828564),(1247,136905774579798),(1248,136902151225532),(1249,136905574121655),(1250,1153060608197492924),(1251,32039854985043497118449708),(1252,9408915966558156980386),(1253,9408979019702189138082),(1254,139104663568436),(1255,140754200461495),(1256,9335178524913699397813),(1257,9445872513898734166197),(1258,140754602696880),(1259,1108020212937572502),(1260,1148522370866495638),(1263,15369773189),(1264,1153060609606779061),(1265,9999908916),(1266,1108020210789826710),(1267,1098981675453816980),(1268,9187532518028922773686),(1269,2040033),(1270,140754468577468),(1271,139100503318676),(1272,1153060607592603709),(1273,1053968221987332231),(1274,123709488152726),(1275,69825498669118),(1276,126455515504777),(1277,1148518522240155798),(1278,140754602959056),(1279,1153060609606820021),(1280,1153060608667254963),(1281,118209782243382),(1282,140754468479152),(1283,32989040254996),(1284,10067542161),(1285,69827377725500),(1286,1157562007659987028),(1287,1652879341253935148),(1288,90713736257556),(1289,572025878327337013),(1290,133),(1291,1044961022799683748),(1292,127557107253381),(1293,68725651243059),(1294,105007051849766),(1295,69825498636358),(1296,16980582631),(1297,33551602663466231273193518),(1298,140204444647656),(1299,18740564061042717273497641),(1300,2398355985748178935849),(1301,9445881522749001547998),(1302,3800484172986658922532),(1303,9335106447525834768546),(1304,3837233538248413872133),(1305,77078097870495644843958422),(1306,32989040255012),(1307,32040223973969267557703684),(1308,563007134804353069),(1309,436899746759057425),(1310,16980336855),(1311,76473561146694288360972484),(1312,1098977826827305021),(1313,34088551882790),(1314,3837386693623106936873),(1316,1153027620096827559),(1317,609140252437304072374580330644),(1318,75566866777478066511241399),(1319,73753182904656193364131925),(1320,1319612968828518444),(1321,3837377660034230853670),(1322,1116993323036344440),(1323,68725986992148),(1324,109409930584151),(1325,69822679752751),(1326,572025878663045180),(1327,292766963879641105),(1328,1153050160420806818),(1329,1153052362061512877),(1331,633901471222454571343560704204),(1332,1148555905367113890),(1333,562985691106377760),(1334,135254628819094),(1335,1153050160420749474),(1336,114905475416096),(1337,69827377856604),(1338,4686035998007666155573),(1339,118210453495989),(1340,134152566751396),(1341,122058542899350),(1342,314473646127153998484904353836),(1343,563017029805252677),(1344,1098981675453816996),(1345,131404458352762),(1346,563017030140862524),(1347,9003042535651304448173),(1348,67623992074260),(1349,8633945525140149616802),(1350,3837386668333064380454),(1351,68726725247027),(1352,4612172464368527114300),(1353,123709823836368),(1354,141303955308668),(1355,140202498285778),(1356,9335151507164830122148),(1357,5172618634399259994716884228554900),(1358,110016861820443817507520556),(1359,13221142548),(1360,69825297104947),(1362,81073589989720068),(1363,1026937825311236228),(1364,122602056810528),(1365,13221199957),(1366,9445881522749001547966),(1367,30240126844950),(1368,3210048750487399874564),(1369,8560320698775009263749),(1370,572010485164728352),(1371,1121531010141839510),(1372,120958896734355),(1373,936845491127328910),(1374,563000534983155732),(1375,125908847075461),(1376,1144031959606616104),(1377,945853788350218387),(1378,14295687315),(1379,117110270509203),(1380,77380587570812985120686244),(1381,114358941237381),(1382,572010484829134927),(1383,623988277804311466755734274188),(1386,136905708339413),(1387,16980287698),(1388,120960977436820),(1390,616568497283720817802066059390),(1391,136905708339381),(1392,140204444541154),(1393,136901949841586),(1394,127557309071493),(1395,1098996520874180756),(1396,486445941139071012),(1397,8560329705973257527462),(1398,1153052362061488304),(1399,16712122612),(1400,140754200477925),(1401,9445804950009323200717),(1402,9408893443614701092999),(1403,70730609925541309285965986),(1404,140750441865391),(1405,936845491261546632),(1406,136905574113505),(1407,990895283725566097),(1408,631419243840446821342454792354),(1409,77077655090075137270366358),(1410,118210789040275),(1411,631420150497895528918162882708),(1412,1108016365720846502),(1413,869298644079460476),(1414,9445786914167585169570),(1415,1148546560793419938),(1416,136905708437733),(1417,1107994922022486151),(1418,990895283725705364),(1419,117107988676648),(1420,127558449922184),(1421,17181909223),(1422,9408979015306088816830),(1423,136905708437735),(1424,2109620692289712716710386317246500),(1425,896305396356022406),(1426,134152566751365),(1427,140752589652173),(1428,140754468741325),(1429,9445872513900344090685),(1430,1153050160420847778),(1431,17181712591),(1432,140752589553869),(1433,9076834016645281628337),(1434,105011884302430),(1435,1228933),(1436,1098999269653364869),(1437,16711983287),(1438,16711999717),(1439,16711999713),(1440,12148047933),(1441,9408893443612687655074),(1442,15503909074),(1444,140754468642997),(1445,1482775),(1446,1126004373065261234),(1447,1148524020133937318),(1448,9076843046387409870919),(1449,1153060609606852796),(1450,90713736257586),(1451,9076843046387410083975),(1452,999903582626168967),(1453,117112082825397),(1454,9445881518900173889726),(1455,1153061707910340784),(1456,1153061709118496990),(1457,8781690634858913120422),(1458,118211795779765),(1459,47832447205383),(1460,9408911461862038323366),(1461,1212439),(1462,9076838516396282527879),(1463,999903582626168977),(1464,9150521906049252991096),(1465,563000535318634528),(1466,633902378470221580884208165026),(1467,16711999701),(1468,626473528607483721824894992534),(1469,495453140528439334),(1470,1040435979809628310),(1471,1044962121102721159),(1472,9335151505515361108132),(1473,122058073038998),(1474,1153027619761283222),(1475,134705611202743),(1476,544992186539229222),(1477,1148524020133961878),(1478,77078097870502242115002530),(1479,9445881513402213130416),(1480,9445786914166779773090),(1481,14429905059),(1482,9335106449725394895010),(1483,609136625549358389139277070407),(1484,68725181653069),(1485,9076870068535266418886),(1486,9002970490149545255045),(1487,106115154362518),(1488,1499284),(1489,69827377872958),(1490,77380661402821425928437922),(1491,134153372082354),(1492,1153045214564942031),(1493,140202833838287),(1494,8117526758669507674244),(1495,100615448461352),(1496,824257697989820468),(1497,9003002017000365129797),(1498,103908211294240),(1499,1153060600143388733),(1500,1026941673937477780),(1501,4612172464368527310884),(1502,262474420308376188456381071364),(1503,9445881522749001416894),(1504,9445872501804106219701),(1505,752191854459879465),(1506,1130538760830238870),(1507,495452590638030889),(1508,1148555356550946997),(1509,15503909011),(1510,14429888659),(1512,34088551628819),(1513,549499084701474866),(1514,53332421550148),(1515,572010485097603104),(1516,5963285945831363328468749115490310),(1517,1148557008100319422),(1518,544996034964398118),(1519,121502545199136),(1520,37480611392548597437677612),(1521,125356205187204),(1522,3837386691973973729321),(1523,3837386693623241170985),(1524,990909030104211589),(1525,981897982156210240),(1526,247725470047715335),(1527,1144034165945630846),(1528,11812348037),(1529,9408979023552426025150),(1530,14831755284),(1532,140200686092464),(1533,106115490046128),(1534,4464575992130506899463),(1535,14899929223),(1536,16912310332),(1537,14314961665113761153068),(1538,38085074315869460290191404),(1539,1098999269653364757),(1540,8389484636),(1541,67076786446391),(1542,118211393142934),(1543,68725651284027),(1544,9408965508355497582782),(1545,69827176046639),(1546,69825296998447),(1547,9408979022453853921468),(1548,8523702334),(1549,118211594469559),(1550,4575283472122610548780),(1551,4575283472122610548785),(1552,32038895664264827462058000),(1553,3984965149810598518789),(1554,3911115112128344326160),(1555,127008492937429),(1556,1639378441399271473),(1557,3099395315889445421062),(1558,1148557009711120606),(1559,1148557009711063262),(1560,1153061709319749815),(1561,140204712902839),(1562,58830852235300),(1563,262462330902642123870004674578),(1564,38387232159441056772317225),(1565,30239858483222),(1566,119990389043690583664001042),(1567,67077122334770),(1568,68725651152941),(1569,55531511914573),(1571,8560316187477793742984),(1572,468430992672219143),(1573,468430992873758767),(1574,486445941273698340),(1575,3837386691975785865248),(1576,1139516820879220884),(1577,9445881521099733917886),(1578,11732696752056584101934),(1579,486445941273698372),(1580,1139516820879220900),(1581,468429892825489444),(1582,9076766462650871070886),(1583,968378385771675814),(1584,1139531666433941652),(1585,77380587498732848476881044),(1587,8523702366),(1588,69825297104955),(1589,69825297129531),(1590,8117382613242311696448),(1591,141295700901952),(1592,3837377684776262672452),(1594,9187550532977523703905),(1595,1153060608197230779),(1596,139104932896988),(1598,9445872512250003554485),(1599,309516445619316224125420584997),(1600,108312969494662),(1601,3837107435808439205893),(1602,1026940575633997924),(1603,1148555359436914878),(1604,127008023158934),(1605,1040445876421034120),(1606,1040440378728259720),(1607,1148557007965880501),(1609,140203236507863),(1610,105011884277854),(1611,743153319124181060),(1612,58830852235332),(1613,69826370846779),(1614,9445881522749001441487),(1615,9445881522748866920621),(1616,77078356106898277798420642),(1617,113811265822860),(1618,698235057715145910666859528210),(1619,9076653868811560337447),(1620,70730204196258027511496836),(1621,1035953266741813289),(1622,9408947485158948700322),(1623,32947139744651717431099436),(1624,1837529677708247086),(1625,8412697195593711370340),(1627,68725651497020),(1628,14905446628855839596585),(1629,9076843046387410460847),(1630,140204712886453),(1631,140204712566957),(1632,981902380337037398),(1633,1153027620096893104),(1634,787367948547166693104191651872),(1635,563005484933161020),(1636,118211594346631),(1637,562985691509088288),(1638,609121814252370951897174278152),(1639,2576128491365168170659189591752748),(1640,262472608248019525746014027792),(1641,1139547059999326328),(1642,77078097852481246535712930),(1643,3837386668332527419400),(1644,1819515279198765102),(1645,563017029805285453),(1646,463926292258414633),(1647,1153061707843215536),(1648,3837377684773309620260),(1649,348491185552484632519179147932068046405794),(1650,127008023117960),(1651,136354073288824),(1652,113809185407112),(1653,140204712960181),(1654,572025878461554743),(1655,633901773896631307477961785506),(1656,8634058124478226407589),(1657,1148554809681100897),(1658,14942434715138039472204),(1659,131400163115070),(1660,1143981382944251966),(1661,563003286044188704),(1662,1004420928095387712),(1664,1053948428160475298),(1665,134153036538019),(1666,134153372082339),(1667,127008492937366),(1668,454893802491289620),(1669,74357498236005667501949062),(1671,127557309087877),(1672,8560316187478465282246),(1673,9445881521099197178046),(1675,122060220588167),(1676,8523395679379461947524),(1677,69827377872990),(1678,9408974512256620175567),(1679,1153061709319676109),(1680,114360954527884),(1681,1153061709118619823),(1682,9002857884217016221843),(1683,490950090522591317),(1685,1468220762757849127),(1686,4021840609817492029444),(1687,32946918347691286984171581),(1688,463906499438460975),(1689,468430992672694351),(1690,292766964148076561),(1691,140202431144134),(1692,1148553160413692102),(1693,120959232549018),(1694,563017030878896181),(1695,1747456585514975276),(1696,309521885969823306407869792293),(1697,16712007873),(1698,2040001),(1699,134152566751293),(1700,8191282194922742087814),(1701,1121513419298078868),(1702,80273543823400),(1704,1482885),(1705,9335065917328211591316),(1706,633902378470239620021729198242),(1707,10134519848),(1708,9335178535360133865692),(1709,14965989446),(1710,1153060609606852828),(1711,1139539361538695330),(1712,140202833854684),(1713,85221144821800),(1714,1040432131183132807),(1715,9408893446911222489250),(1716,1044961020786016365),(1717,9445777926760882086064),(1718,1107986125593673863),(1719,968356942006222888),(1720,16980582646),(1721,1108007568553951415),(1722,633902378470266635023094890684),(1723,631425893670531656723845333154),(1724,9408979023553499766974),(1725,12147892357),(1726,120958896668805),(1727,120958896939141),(1728,824241754668605480),(1729,118210789040294),(1730,68726725238869),(1731,950348591616041092),(1732,657605269384118312),(1733,83022859804712),(1734,135),(1735,454896551270432809),(1736,83022121566248),(1737,1787996129121304626),(1738,16980582615),(1739,1837528577726980174),(1740,141304223236136),(1741,1212551),(1742,1761428),(1744,3689691126247949647876),(1745,8412674663849934356612),(1746,9003038028203050565764),(1747,1112489724482805894),(1748,1468234508263809030),(1749,139101174481084),(1750,959370086871089300),(1751,9003056068993060610221),(1752,140754200461543),(1753,10000318504),(1754,544994935452770340),(1755,136901480038575),(1756,9003074085041173471396),(1757,17114800357),(1758,10067517573),(1759,68726255427661),(1760,139104933036261),(1761,9076834016645281652910),(1762,104465886789671),(1763,140204712829121),(1764,1121527164602982497),(1765,15053020599040051159118),(1766,1044962121573073092),(1767,125908847091925),(1768,9445881512302030102690),(1769,1099004217925476562),(1770,126455716831366),(1771,1153051262550024368),(1772,17181712606),(1773,52232909922324),(1774,1153060608197533877),(1775,4464575992129231691817),(1776,463901001544704022),(1777,14295728309),(1778,1153061707239112879),(1779,9445881505702812704918),(1780,14765695109),(1781,1148541614937571473),(1782,1139534415682830481),(1783,15101313244),(1784,9076870068535266394319),(1785,1148545463832297679),(1786,999912929481842838),(1787,53880163885111),(1788,17114521813),(1789,67076786413621),(1790,1071984270166999255),(1791,17114603728),(1792,8560320690527531335812),(1793,1153060608667254977),(1794,1212549),(1795,9408979025751919263937),(1796,125908377288852),(1797,56630687752199),(1798,140754602811582),(1799,1139548160517644476),(1800,31435871794148946349441060),(1801,140204713099439),(1802,571992890830938160),(1803,17114800372),(1804,571992890830938144),(1805,1098995421161300116),(1806,292768063391268881),(1807,1121499673456427156),(1808,1013427027905642644),(1809,1108007568553951367),(1810,1053966022494265479),(1811,122058542530695),(1813,38387195238940657437827113),(1814,4686035998007800373303),(1815,81917643235378),(1816,139102651064525),(1817,16980304085),(1818,9126993941),(1819,8633945524590058242210),(1820,10067542151),(1821,1228821),(1822,1139534415682830529),(1823,9933299847),(1824,123709958095053),(1825,15369674899),(1826,140754602959063),(1827,9335083949321524617397),(1828,9445795942808658780335),(1829,125908847075476),(1830,125908847075509),(1831,1098999269652856979),(1832,9445804952206936891567),(1833,123709823779023),(1834,2150192940648704088677855290245156),(1835,114362498449541),(1836,1071984270166909094),(1837,123709957996749),(1838,571992890495352854),(1839,1108007568822427783),(1840,463926290647785513),(1841,1482902),(1842,1837535725022380082),(1843,16711868597),(1844,936861434247258248),(1845,1153060608197492917),(1847,454892702778163205),(1848,1153051262549876912),(1849,125908511531215),(1850,125908377288885),(1851,9408979023553500029150),(1852,572008833883758630),(1853,68725986992196),(1854,9003002016998419103892),(1855,1108007568822427798),(1856,9003074085041039106244),(1857,1228935),(1858,1499271),(1859,38387232159450402621153321),(1860,436884902009765905),(1861,1139536614907412668),(1862,7932955736241568268438),(1863,140204712960220),(1864,1148555359906676919),(1865,1148524020133838998),(1866,1139534415213011140),(1867,117110136520868),(1869,1108010315185176726),(1870,109414628638868),(1871,2072825),(1872,1031424932129833108),(1873,9003038028203050582164),(1874,572010485164728400),(1875,553978492321488944),(1876,14647174191377277050886),(1877,98967120617604),(1878,562985691710398496),(1879,8744801651410431770822),(1880,981901280825409620),(1881,9408893419422357930129),(1882,33539064520742),(1883,116558232862804),(1884,17614360193288141120020833650325110788),(1886,1040435979809603750),(1887,9408911461862038323398),(1888,77078356151936474907336882),(1889,1148545463832068262),(1890,314468809833471633321831620652),(1891,73753182904656193364852908),(1892,139104060408001),(1893,1842018980395655174),(1894,69826371084375),(1895,5192923331761572821935160869372066),(1896,20771662150582959212592493219796893702),(1897,612541232543621205),(1898,927845989125062799),(1899,563017029805056045),(1901,122060220711095),(1902,136349442162808),(1903,563000534513369133),(1904,1468229559052197894),(1905,69825498636310),(1906,20937856214876187952746522438862782484),(1907,1148557009039884481),(1909,1134976383651856436),(1910,15101239489),(1911,121504558719036),(1912,1143983582705688677),(1913,38085074460002242498510924),(1914,76771438557433324471173196),(1915,123315045764138898188501060),(1916,2535563673971069091792498601279492),(1917,47832447107091),(1918,68727664713805),(1919,234198726703366148),(1920,10773348927599706152964),(1921,8671010168207565119543),(1922,77078245480481981489201327),(1923,136903493566660),(1924,3209981195393813356548),(1925,15053043121985788936263),(1926,140752589668557),(1927,563017029805154349),(1928,572017629976780822),(1929,1837524728295251974),(1930,1013431975908384788),(1931,314468810017979606455237853228),(1932,1148557008301703351),(1933,53332622811168),(1934,1571814550109012044),(1935,125909249728676),(1937,139104060448961),(1938,2150158271677774314968939657306158),(1939,14899929286),(1940,30224768984008543076139012),(1941,572017631654699070),(1942,572017632325853246),(1943,136905774579814),(1944,1008926177124515936),(1945,1153060608801571021),(1946,32039854985043494433767428),(1947,122105418783588137889505312),(1948,4058752127205888016406),(1949,122060220588179),(1950,130306893258900),(1951,118211661512887),(1952,247606143699950350403966746630),(1953,2576175536713549185944262174761013),(1954,454896551270432813),(1955,234199826416320516),(1956,14610298741271156154444),(1957,16980582583),(1958,51682885427219),(1959,572025878663061566),(1960,9076834016645281628334),(1961,188437),(1962,6308945941),(1965,1745046),(1966,1744919),(1967,81917307691044),(1968,9076870067985376362662),(1970,25691666153874256637771780),(1971,32040297760945562395926534),(1972,9408979019154983493822),(1973,2150158273491163044385383512162308),(1974,3763487110841554223108),(1976,33551602663459632861003820),(1980,1058464114294644791),(1982,66498447197157975984832644),(1984,1212563),(1985,1482899),(1988,14295416979),(1990,299612623073587295913683378214),(1992,468429893160902701),(1993,8671014666863148605543),(1994,9003074083391570214949),(1995,135252212596902),(1996,3173191300482848571396),(1997,127557309087889),(1999,572017632124346423),(2000,309517049676330112222369390638),(2001,32989308690468),(2002,572024229798355023),(2003,1643872141999194156),(2004,33551528880983088218537992),(2005,3837377666631099293704),(2006,3837377684775725506565),(2007,4464575992130506661895),(2008,572025879535263803),(2009,129208120156260),(2010,123709958094993),(2011,2150079035656061487387155575750660),(2013,68726725271643),(2015,14905541226988472623148),(2016,8523251546600273920150),(2017,33551602663466231273193521),(2022,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572454,get4 s2572454 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572454 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7be0c385531ca9 0x25120f5c1eb1151 0xe9c1db86390b1a 0x248414184a7055e) (w 0xa0e0f584fd0046 0xade01189211ef2 0x129c3e880791645 0x24844438f3b1a2e)) (q (w 0xd660f584fd0046 0x236a1fcc1651c39 0x22a44788359056e 0x17442ea8c10856f) (w 0x7ac27e80231242 0xa0e18f828286b3 0xdca2e2c4fd0db5 0x254a2eac2b7006a))) (q (q (w 0x255c173831314ba 0x22a414183590baa 0xadc2e288db00be 0x3a74248428383d6) (w 0x11c425384a90c7a 0x248427e82831222 0x244407681eb0046 0x8c49081110506)) (q (w 0x1c8478188da8047 0x94c1b483d309fa 0x37f442a892102ca 0x16a44a2862d03ca) (w 0x174c2e785d11152 0x253c01185a3006a 0x1cba0f2c05f00ce 0x133c75241eb81ae)))) (q (q (q (w 0x1c64386895312ae 0x1744316862b0896 0x8c2d180350b9e 0x5fc4de403580be) (w 0x23c401a892080bf 0x37f44a2403583ca 0x253c2e985d10b52 0x22a401185a300ce)) (q (w 0x16ac7d94035806a 0xd44888f93128a 0x8c2d18067129e 0x14c0e640239152) (w 0x3d1a01ac3af009a 0x127424d806780a2 0xd405a849e83cb 0x1fbc3af87e301b2))) (q (q (w 0x6240e7428387d6 0xd2c17242b78042 0xf4e2908f1886b3 0x73a2e2cf67093d) (w 0x368424145cf805e 0x174e1d5849e8ba3 0xfac1c784b30905 0x12424f45d58fba)) (q (w 0x6a41d586db839a 0x17411c81ba8353 0x1c864fd835502c6 0x28dc3ed8fbf1e55) (w 0xb241b247d1871e 0x120a42ac7b1059a 0x18ea443c38918e2 0x1e862e681dd0f42))))) (q (q (q (q (w 0x2dec5c4842f0bfd 0x20dc6148db5037e 0x3bda454cc4b1056 0x1642461c7dd071e) (w 0x236e5bd81c90306 0x346a390c5210e41 0x142c24d88f1885e 0x24861d58bfc9223)) (q (w 0x1ede3db880309ad 0x2bc22080910789 0x19e4515493b87b2 0xf9426b49458c02) (w 0x254e770849a929f 0x1be24abc5211bd5 0xd54171498f8e16 0x27761108c9a93b7))) (q (q (w 0x1e7a523cfbf0a16 0x1ba2418c83113ba 0xfac11088870c6a 0x221c3da49dd906e) (w 0x17f4169882f0c72 0x1e9409a8c9b0d3a 0x32da4eec9dd0eea 0x20342874a5d8996)) (q (w 0x27764ee8ef294cb 0x14fc21384c70fdd 0x2a8e2a0849b1e36 0xfaa568c5db0d71) (w 0x2b4e39c8dcb1886 0x2f1c77d85c91e69 0x1bac47b4adb834e 0x323c47b4b478e36)))) (q (q (q (w 0x252c5be88e0979f 0x23da5fbc335131a 0x2ff647488cb07a6 0x19a45fe830d17ed) (w 0xb3616687b097ef 0x304634083410585 0x4f42358e2512d9 0x11ec0af854b0df2)) (q (w 0x11ae01185210e1e 0x252446f8c1111e9 0x73c10e81b09823 0x1c3c1bb4c458396) (w 0x3196185895d1897 0x31c615e830b1301 0x1eca632cc651265 0x142c5fe4c73885a))) (q (q (w 0x127c07e8bf698f7 0x72a648c42d0a16 0x1c6c5e04cb580a6 0xd2458e4cb7861a) (w 0x1ffe3ff84d6963b 0x33fe0c881d50f61 0x343636c86930dcd 0x250449a87171bb9)) (q (w 0x235467588e09a2b 0x353e34c8a9c9a53 0x132c3d989c71042 0x377634c86b89b3f) (w 0x6440e681d10361 0x2fea70ecc451e02 0x191c2ce4e29861a 0x2e7e5cf88de9cab)))))) (q (q (q (q (q (w 0x234a736c7991889 0x367c3ff4e998e1e 0xbac6a747ff8f66 0x23dc13b87209a9f) (w 0x1ba2390c8cb11d2 0x1ba26cfc69d0b0e 0x1a7c31d4e9d864e 0xad40d28f6c9d77)) (q (w 0x127c21683271d0e 0x3ba668a895c9db3 0x3bde46f899711c1 0x250418583431895) (w 0x732625c8d51252 0x237a781c1cb1e02 0x1c146ba4f199a52 0x250449f83490cd2))) (q (q (w 0x8ac1994d758616 0x3d5e0128da09e43 0xc9c78885870569 0x1cac7b688090a1e) (w 0x161c5294f59885a 0x1a0433e894a9ec7 0xf4c4644f6f8582 0x3dce45888c71176)) (q (w 0x7dc17c81df0f7d 0x3dd62c386ee8f7f 0x177a7bbc01b10d9 0x3dee14a8f798406) (w 0x271a7bfc5871889 0x3e1668d8c67085e 0x1ec27c3c3a9138d 0xc3c5d24f8b8e6a)))) (q (q (q (w 0x3bf41f5430f995a 0x3e3e284850b0d2a 0x10cc3c885891889 0x73c10e89c70f36) (w 0x62c14a4f938396 0x12d4785418b85de 0x3c2e7df86eb0dde 0x8ac7c24f9d8e6a)) (q (w 0x20ea7c2cd1b12c2 0x54c03986fb1a4a 0x19a418c80330252 0x3362692c8f501d6) (w 0x154c66cc3af0fce 0xca44d980bd0c76 0x1443758ecd1362 0x22ca7d9c3e50936))) (q (q (w 0x12d42658fb31a4a 0x1564262849d01fa 0xbcc5684fb38716 0x3544742883a95a3) (w 0x3ee605980ff1196 0x1a04161831f1e55 0xea4476842f1196 0x33840e44fbd8936)) (q (w 0xab419687a30306 0x1b9c79586350d3a 0x1ce41f5842f1f7a 0x14407e8fb90e6a) (w 0x2112670c38b0936 0xafc3408b371d0a 0x60c0e44fb984ee 0x3c2c65c81b11f7b))))) (q (q (q (q (w 0x26ea785cc6b0f2e 0x3ee446f8fc58e2e 0x234c5be892a9f8f 0xc9c4d980b31f8e) (w 0x10bc1d48f2b063e 0x131407e8ce10f6e 0x127424d80510812 0x30fc1d74ce18716)) (q (w 0x1fbc39c87e3017a 0x346c34a842f07d6 0x3f144634c3f80a2 0x30fc6708fc79176) (w 0x121420484c51f66 0x121c1c5849d0936 0x1ce4454885499c3 0x154c31d80bd0e6a))) (q (q (w 0x22a617d836490ab 0x6c40ec81d10446 0x311403582530392 0x1eec3cc87450abe) (w 0x2f43f087e90c76 0x14442a8f6d075e 0x3ece204849b10ab 0x32e40e481831151)) (q (w 0x69c31d82a904de 0x1cd47b687c10aa6 0x3f46928fb301fe 0x156424d8051098a) (w 0x38940088f769153 0x1c0c432854f1652 0x22a445d88c71192 0xf9425884b50996)))) (q (q (q (w 0x8c1c584c5093a 0x183c1ab8aac90cb 0x6fc5bd48a98cf2 0x307e60f85ff1b6a) (w 0x349646989a11269 0x12147bbc4090f6d 0x11a41ea4fb3890e 0x21727e5c5b91f93)) (q (w 0x37ba42ec8f70e06 0x3f464ae8fcf8a42 0x338424284c51f8a 0x323c6918a2e9fa7) (w 0x24ac35086790e02 0x3f4c43c89351266 0x131424d8fb30752 0x12142438ce110ca))) (q (q (w 0x3f2c45f4fb38046 0x3dca7e9c3a70752 0x3f4c1f5873901fe 0x10241c38fb31176) (w 0xe2c24e849b00a2 0x12142438ce110ca 0x68c1158b7a9f67 0x1acc65c8365066e)) (q (w 0x2f431d87210d32 0xfac3f587cf0e72 0x3f42bd85530752 0x3f2c4a5472180a2) (w 0x3f567e783871fa7 0xe9c20484c50e42 0xea47ea4fd78716 0x3f5c07f873907d6))))))) (q (q (q (q (q (q (w 0x1441d38409098a 0x3f561c5849d0936 0x13147ea8fcf1191 0x2b6c3904fd590ca) (w 0xf62390c0510752 0x2a5c79884611216 0x165c32086570caa 0x109433c85b90c02)) (q (w 0x3ac3908f671256 0x3ecc7ea88bb126a 0xe1c2628ce110ca 0x1441d384850812) (w 0xe2c2ac849d0936 0x1cc41e4721890e 0x4ac09780e110cb 0x2f02485ccb71aa2))) (q (q (w 0x242c499830d0e32 0x3f1c2ac849d01fa 0x11ae1a4846a9783 0x3ac670c30b1771) (w 0x22ec4ce88c89f67 0x2f042658c3f1f66 0x131424d849d0e42 0xe2c2ac84850812)) (q (w 0x2b6c7b64721890e 0x18ec05e800b0f42 0x17341f383e90b96 0x121c204838b0e42) (w 0x127424d8051090a 0xebc2c0863a87cf 0x1c861f284b51d9a 0x1f5c3ef880109ae)))) (q (q (q (w 0x36841c780bd0fa6 0x1e8624d80510812 0x26762f085bf0c65 0x1c0c5e0c6a11ab9) (w 0xbc7d48f66987f 0x346c2178a37004a 0x3ac4f74fd58996 0x1e863d0849c93df)) (q (w 0xc7c3408f7511d9 0x67413b82bb0582 0x16d467b859a9eeb 0x232c15681a711da) (w 0x3f445988eb1eea 0x33de0ce849b074e 0x1e740d887211f0d 0x1c863cd87910f3e))) (q (q (w 0xc9c7438da90ddd 0x93465c87e70e42 0x72c10e8cf718d6 0xc012802f039e) (w 0x126c02884090f42 0x1442048fd5093a 0x4ba390c49d0936 0x161478187a180d2)) (q (w 0xea451b84b50c76 0x10241c787dd0f1a 0x3fc5a58f7299ef 0x36a620480511b42) (w 0x3c6242ec85d11e9 0x22f2774cee913f6 0x3c6646388c9187e 0x12d431d82671dd1))))) (q (q (q (q (w 0x1fbc3b181029dd3 0x3c6678c88ba8ec7 0x72c2c28e6d0fe1 0x3dd639b81029cdb) (w 0x1d8c1d48c450f2e 0x14407e8e6d1dd2 0x1fd23b1c1cb033a 0x12d41d7863b0fce)) (q (w 0x3f3c7e94e6d87ca 0x3e1e2da8ec29dd3 0x3ba449489351256 0x3c643b181a71dd3) (w 0x9401781cb033a 0x131424e8da90006 0x126c1d38409070e 0x9dc54d47638e42))) (q (q (w 0x23dc465866d01d6 0x8c459886b11d6 0x88c0c881c89537 0x32e41b2833703a2) (w 0x1e3431d86990d66 0x1f743ed87c50aaa 0xe3c1d480bd0fa6 0x1442048a371b42)) (q (w 0x271c17587fe8f8b 0x353c3cd47ff8996 0x31143c8881d903a 0x87412687ff0752) (w 0x9401781cf0396 0x2a6c3e28d4f8812 0x1f16265805101fa 0x3d5c0d38a311b41)))) (q (q (q (w 0x72c0ce8ee89463 0x3d5c5188da1005e 0x1c843b187c501fe 0x121c2048387098a) (w 0x126c02883a7090a 0x3c0a390c3e7093a 0x1f7431d878d0b0a 0x28dc1c780bd096a)) (q (w 0x1d8e02884091b42 0xc345858b8511bd 0x27123e2c72306fa 0x24a4499830d0e32) (w 0x73c1228fc70f8a 0x3f43b187c5805e 0x126c1d4849d098a 0x18ec2c08ecc8ec7))) (q (q (w 0x3d5c51b80bd096a 0x10241d48763004a 0x1d8e24e849b00a2 0x1f743c7878d1c39) (w 0x1f143c7c38f0fa6 0x14420484c501fa 0x126c07e87630f42 0x10bc7954763893a)) (q (w 0xab41558e6d1ece 0x3d5c6d0802f0396 0x102402880ff1462 0x1d8e24e849b0ec6) (w 0x24d44ae864713a1 0x3bdc13b8b8b0582 0x232474988b08f8b 0x1f6c1c747c58f8a)))))) (q (q (q (q (q (w 0x3c046d4c78b170b 0x38760e681cb005e 0x3bac7b98cf717ed 0x38740128f57017a) (w 0x131407e87c5033a 0x2fde1ad80510812 0x33de186871b06f9 0x135667b84d512b9)) (q (w 0x135449989971269 0x23242908e3c89ab 0x91426a88bb118e 0x3d5c6d0802f039e) (w 0x13143b18bf701fe 0x127424d80510812 0xbc7d483ae89ab 0x10bc3f78a370fc6))) (q (q (w 0x127424d80511a36 0x279c74c88e08ec7 0x34ec185866d05ba 0xb760118c4b01d6) (w 0xd0c4ec817b1605 0xb7445d88c91162 0x11ac46442dd8046 0x1d8c235ce631176)) (q (w 0x127420484c501fa 0xb723b1c4d50996 0x28dc07f842f1a36 0x132c3b180251eae) (w 0x131407e872109aa 0x14424284870812 0xb761f3849d0936 0x2f044a88d470d71)))) (q (q (q (w 0x131463389550e16 0x99c33685c7090a 0x13562e685cb0c76 0xa6c1bb86a505c1) (w 0x230426a89388537 0xb761f382dd125a 0x232a170c7391f39 0x3caa1f3c8f513de)) (q (w 0x109c217854106c2 0x13566358247138e 0x1c861d481a3138d 0xca43b1cea90f3d) (w 0x1c847b3842f1e56 0x31ac7d584d5039a 0x60c0e549d987ce 0xcb419582ad0f46))) (q (q (w 0x1cd46e5842f1e56 0x1444ec80ff0e72 0x133c263849d0936 0x135612684d493b3) (w 0x1d147c88e8900d5 0xea446d8dcb0e42 0x3c2a581c4c70aa6 0xca403587450e86)) (q (w 0x10bc2a08f2b02ca 0x13545818f67084e 0x126c02883e718d6 0x276426784c7093a) (w 0xab47de879e97ef 0x3cac050832d0656 0x372c213842f0a82 0x3fc55287390e5e))))) (q (q (q (q (w 0x126c02889d917ee 0x195c16240a1893a 0x16e4795859d063e 0x22fc458842f0d02) (w 0x67439080ff1ece 0x3f47d581cd05c2 0x126c02883a70812 0x323442649d998d6)) (q (w 0x22fc213854102ca 0x27640348b031ece 0x2844598c6b09aa 0x1441d38409070e) (w 0xe2c263849d0936 0x3d9c41a8c1e8143 0x23824ecc2470fd6 0x1c044f04b0393de))) (q (q (w 0x278658186a11606 0xb2c7534bf79dd6 0x1fac42a8c1f8d3e 0x23d418c8bce90ab) (w 0x18d40df8566979f 0xd8c13782d3055e 0x18ea625ccb906c2 0x157c3d183650596)) (q (w 0x73c0cf82ad0556 0x3eac2ef8c4b039a 0x2a8c0b28aa51897 0x20ac3b780bb179e) (w 0x3fc39c872f0e6a 0x14420484c517ee 0x133c263849d0936 0x22fa5fbc0a10716)))) (q (q (q (w 0x257c03d846d1916 0xe9c12989d9109a 0x257c4ed88be9917 0x232446388b110aa) (w 0x5940358c4a90ab 0x1dbc551873f0176 0x1cbc39587351056 0x322c42a80ff0e72)) (q (w 0xe2c0508bf71166 0x126c0288409070e 0x28626784c7093a 0x28dc3b480030205) (w 0xab479547699b96 0x3d9c017842f0396 0x3fc5188f571b42 0x10243b4476f80a2))) (q (q (w 0x220c3ee4769898e 0x173a3c7c38f0f1e 0x15040b2878f004a 0x13543b4895f084e) (w 0x1024263876f00a2 0x22ca26ac49d0936 0x1dbc26a85cf87ce 0x126c26784c70812)) (q (w 0x33ac47b44d5893a 0x1e3e45988eb11ea 0x3bac69489a11605 0x16d41ec4855899e) (w 0x216c4a5807b08da 0x3e1c4a448839282 0x220c65e89db927e 0x73c0e58253033a)))))))) (q (q (q (q (q (q (q (w 0x28c47ab8da1005e 0xe1c262885501fe 0x133c02883a70812 0x16d44c2856e90ab) (w 0x19944af88bf0aae 0x28c25fbc8c7117a 0x28dc7b387690006 0x13543c7885517ee)) (q (w 0x14420483870142 0x133c263849d0936 0x13562178f668143 0x164446d81831641) (w 0x1e3e2a985870bee 0x2dec37781a3065d 0x2f431d869d0f1e 0x3d9c3e787390aa6))) (q (q (w 0x1e3e26380511b96 0x21562ac84c51f65 0x21bc322820d1a19 0x1a0418f82bf06e6) (w 0x257c21788bf1e56 0x126c07e88b10f1e 0x231c189835b098a 0x722106c023099e)) (q (w 0xab43cf8183049e 0x3cac0b3832b065a 0x1dec213842f0a82 0x3fc39c872f1b96) (w 0x126c0288855041a 0xafa106c35b093a 0x18646bc478f8686 0x18f41a48bf90c33)))) (q (q (q (w 0x1c1477383130daa 0x3ecc46388c90d42 0x13142ac838b041a 0x83605084cf0812) (w 0x3044795831f1b55 0x3f451b895f085e 0x215624d876f06b6 0x1bbc21785871ecd)) (q (w 0x72c1228373063e 0x2154012802f039e 0x215624d80510616 0x34341a085ef10dd) (w 0x28dc4af842f117e 0x22f4332849b01fa 0x1c6450248db8046 0x9401781cf048a))) (q (q (w 0x231c458831311b6 0x1dbe24d876f10aa 0xdf20bac1751ded 0xbc0e7824518de) (w 0x5d407f8f571b42 0x13141858fb30cda 0x127424d80510812 0x381a0bac35b099e)) (q (w 0x232445e88558d42 0x8343b78175118e 0x1024262849d0142 0x72a050c4cf098e) (w 0xaac0bf8c351eae 0x99c05e88d90542 0x19a44f780eb0632 0x172c46089510c76))))) (q (q (q (q (w 0xb7426780a10b9a 0x121c24d840900a2 0x3432050c49d090a 0x1ce46e54175885e) (w 0xb767d983e6841b 0x16723b7c02316f1 0x325415f48db836e 0x325a502c6470d26)) (q (w 0x1c5c36b8c630bae 0x2fde2628fc496f3 0x846414c4b91d2 0x8401581ce9907) (w 0x93450782209917 0x10bc11381e51916 0x3a1c19386ef1cf2 0x32366358c670936))) (q (q (w 0x72c3cb82ad1efd 0x10bc010802b0fd6 0x132c68d896103ca 0x23bc62588f509a6) (w 0x127424d80510142 0x32567ba8cb89897 0x26cc02880b51916 0x319c6358c8d192f)) (q (w 0x14405080b51896 0x23a2625c49d0936 0x23dc290870b0a92 0x27fa694c4c511d2) (w 0x27fe35088d30e06 0x27fc6bcc27713f5 0x35e44ae49ff9606 0x3eb43ff4d7991be)))) (q (q (q (w 0x27ec1d4858512aa 0x134c0ce82771ede 0x23847e788d29b57 0x6744ff8d791b56) (w 0x322c0e58247049a 0x13140f280210056 0x27fe24d849d01fa 0x2de26d5c0a700d5)) (q (w 0x32f449a8d150632 0x3456504885a96f3 0x381e2e685cb0c75 0x24ac70ec5b91d85) (w 0x6740d38d151f9e 0xac64581cb04a6 0x131406981e50042 0x126c1d3849d01fa))) (q (q (w 0x312c69489ff93fe 0x155c5804c4b8142 0x53c79e88eb0276 0x1b6447685d71846) (w 0x1a843348319034e 0x21ac47b88f507ce 0x67424d83a701a6 0x3f44f08d7887cf)) (q (w 0xdcc0bb8af69603 0x91418582991f66 0x131406981e51916 0x8c1428c4b0142) (w 0x312e02889b295ef 0x69c7b64d158936 0x345668a849c9af3 0x234c38d8d030545)))))) (q (q (q (q (q (w 0x3a26628830d0cd2 0x213a124c2490f3d 0x38dc093819300e6 0x9ec14c8d0319ee) (w 0x8c334830d053a 0x19e01680669d27 0x3a6624e84830936 0x2bdc1428ea78142)) (q (w 0x604177829495ef 0x73c1ae8aa09d53 0x940178293052a 0x3bde06b8f649dd3) (w 0x3aa42048ee905c1 0x14464b42e1890e 0x3db264bcc6b016a 0x3c2e2178ee9805a))) (q (q (w 0x23044598c8d192d 0x127424d8af70142 0x6040fb829495ef 0x10bc34d83ea991b) (w 0x23aa64bc6ef0dd6 0x10bc3db4f2b9d16 0x3d9637586ef0d36 0x3d967b28b851f7d)) (q (w 0x61c0c082e71e56 0x345413682930522 0x131463386af0936 0x3cae24284870812) (w 0x26f47b7c1871b41 0x127424d805101fe 0x3dd624284870812 0x9b414981871ec9)))) (q (q (q (w 0x3cac4748ea905c2 0x127424d80511eea 0x121c2048c670d5e 0xb9c7454f2b890a) (w 0xb8414a88e911d6 0x3cac00181850716 0x1442428487098a 0x3d54633849d0936)) (q (w 0x10bc2fe4af795ee 0xabc37881a71e57 0x764195826f0d3a 0x11a42df83d48de3) (w 0x3e1e7aa80a09eff 0x3dee0c38f7b11c5 0x3dd64de81851ee9 0x8c46a887d1619))) (q (q (w 0xb9c586c71b1d16 0xa4c14881871f3b 0x12142628d1504da 0xe2c7ce82949f53) (w 0x13142438fa9030a 0x36d27cecf75090a 0x1a462281cf1852 0x3ea64158389024e)) (q (w 0x120c47e8bb711fd 0x1abc0c38fa9176f 0x21f46af4fa98e36 0x3dfc7dec02311aa) (w 0x2c327e3c3a7070e 0x120c2628b0d8626 0x1cac3c88fa91f8e 0x34c76580d501ae))))) (q (q (q (q (w 0x127407e849b00a2 0x29c5524fa99f3a 0x8047e9c1cf1f8f 0xcac376420183ee) (w 0x10bc218820105f2 0x1cbc3de8ee11eda 0x61c516828f0ddb 0xa3a7eac2690d5e)) (q (w 0x1e7c04781810402 0x3db41b6832d0656 0x1f741c783e10806 0x35c39787531d96) (w 0x3f5e1348e0701aa 0x3f6613481810af1 0x7dc0e481a70dd9 0x3f64376c28f05f2))) (q (q (w 0x5ac7038fd50de2 0x1dec3de8fa904d2 0x3b2c39787e9106e 0x1447ce80d701aa) (w 0xd6c357849d0936 0x34527cecf8715ee 0x61c1c5829304da 0x21e46af4fa9890e)) (q (w 0x3dd47eac02311a6 0x3f660c38fd89fb7 0x9a4378816b0dda 0x20dc3bd87bd1faa) (w 0x354765872f0fd2 0x3e744968fdb01ae 0x1abc57b835b1f0e 0x1bb624e849b00a2)))) (q (q (q (w 0x102424d8f6511e9 0x2bde6338485090e 0x3d9626582ed1f09 0x3454136829115ee) (w 0x126c0c281870302 0x2bde24284870812 0x23d426582f51f09 0xa54136826b05c2)) (q (w 0x1446338af70526 0x121c204849d0936 0x1e840e64af7890a 0xdcc15d8245033a) (w 0x3d943d0c8df0682 0x3f4136829105ce 0x121c204849b093a 0x25427b2caf7090a))) (q (q (w 0xbe27c2c5c91a36 0x1ee462285871a36 0x32343cf87330f26 0x72c0e7826b043a) (w 0x6140128293052a 0x121c24e849b00a2 0xa4c0c08f649f3b 0xd6c7ce8d1504da)) (q (w 0x14477b8f8515ee 0x3dd257bc49d0936 0x3e1c3768af71eaa 0xbd4196879e8ddb) (w 0x257c6224af792c2 0x1d843b287b50f2a 0x3d963c98c449eab 0x3e160e5879f0e42))))))) (q (q (q (q (q (q (w 0x2f542668f550205 0x84016802b0906 0x126c0288c6703ca 0x3f0a7aac49d016a) (w 0x69c26686ef085e 0x72c2418bd5055a 0x84016802b1916 0x12740508f5503ca)) (q (w 0x3d563768c670936 0x1baa7e1c95f146d 0x3d9a7eac69d058e 0x3f6e26684c718ce) (w 0x3f6c21787d10011 0x9b41488fc31faa 0x1440c281811a2a 0x131c243849d0936))) (q (q (w 0x12142678fa9099a 0x3e7468a47d198ce 0x1f44149826d05c2 0x126c0288c67090a) (w 0x126c0288ef7093a 0x7dc0e442e1893a 0x1f4619382ad05f2 0x290c377819f1e55)) (q (w 0xa3c57b87d106da 0x20dc3de86f11fb2 0x3dd406b8ecb0e5e 0x3d54170826901fe) (w 0x127424d805118ce 0x155c75f42e18dda 0x1bc62d886010ddb 0x235449483d31281)))) (q (q (q (w 0x1440c289b28fa3 0x9464a81ce9a2b 0x3454149826b1896 0x19f43c74c9580a2) (w 0x10240c28f6e9a2b 0x3e4435a85de9e57 0x1ce44158da111c6 0x14424284870812)) (q (w 0x18e414a849d0936 0x132c17c4f558526 0x8743998f850f72 0x940e581cf191a) (w 0xa4c14a826b1eaa 0x121c2048c951e56 0x127424d8051090a 0x2e063328b809e57))) (q (q (w 0x18ec2a883870fa2 0x3dfc49f4f55896a 0xe9c1c38f551266 0x3d56178818702fe) (w 0x135c40187d9071d 0xbc47aa8f6f8812 0x132c0044f55830e 0xea42aa40098812)) (q (w 0x18ec1c78a370fa6 0x3dd62048f6f0d66 0x7340358451014d 0x224c5a38b90814f) (w 0x15dc4c685ef126a 0x8c5fe87d10cca 0x2d1c3d088f4968f 0x1f40b580a7048a))))) (q (q (q (q (w 0x1d343c087f9011e 0x1f743eb874f0e8a 0x39b41c785850fa6 0x18ec0ec82c70aa2) (w 0xf9425a84cb0012 0x10241c384c51eea 0x61c0c08f5505ce 0x9b4149829102fe)) (q (w 0x121c07e8f2b0006 0x127424d8051090a 0x300417889508013 0x1e3c477870b1782) (w 0x238c33e82671272 0x24b446c89551c0e 0x121426280090b8e 0xb84050849d01fa))) (q (q (w 0x1d367e289288013 0xb123a7cf7911fd 0x132c3f7478f8cfa 0x93c12447a189a6) (w 0x25545a188ee8493 0x8c442892d11b2 0x1f5e2788928849f 0x1fe62f085bf0ae5)) (q (w 0x24a443e8b4311d5 0x72a5a3c02311aa 0x1e7c124821d154a 0xbb47d14b918e5e) (w 0x23a47bf88ea9cdb 0x253e1f0894e9e57 0x11447aac0a304a9 0x3e767e381cc9ef3)))) (q (q (q (w 0x3e8e5de8b910391 0x7dc31d85850391 0x3e8c17a82f9102e 0x253a7d4c72f0f7a) (w 0x291447f8f6d0d6a 0x201c06b848111fa 0x2d44d94fc79d96 0x3f760e28f549fb7)) (q (w 0x127407e8e3b0011 0x3f7e0cf879e8013 0x10246d04fe18392 0x3ae27f1c485090e) (w 0x253c2e84fe5834e 0xb2c40b45d187c2 0x217447444b5896a 0x217647488f509e2))) (q (q (w 0x26f27f3c19f0391 0x3f8a7f4c0d7030a 0x3f827f5cfe91a12 0xa3c17782e91972) (w 0x201c2e84fed84d2 0x1f405345d18e72 0x10442028f9c814f 0x1ff411280a7814e)) (q (w 0x1cfc39787490e72 0x23c0534fef8e56 0x1d2439c87fd1fde 0x1cac39f872f0ea6) (w 0x3de2053cf6d034e 0x10147aa4f7980fa 0x7140478f790822 0x1ce43fe80a7151a)))))) (q (q (q (q (q (w 0x69c3d487530e92 0x1cbc3bd816b1eda 0x716114808e814f 0x10347ce8a8d1fb9) (w 0x29c2418da10806 0x381c0c08fe502d6 0x69c3d4877b04d2 0x17447b6836d038a)) (q (w 0x2e42053c72f0ea6 0xa3c0e2c1f71d6a 0x3db40d380a70392 0x29e1348e070ba2) (w 0x8a67e981c31ea9 0xbe4206c1d91d6a 0xe24218820100fa 0x120c7b68ee102d6))) (q (q (w 0x3f1c516828f1fda 0x9a470380a7030e 0x1d2439c87e90e6a 0x1cbc3de87a90ef6) (w 0xb44192879e814f 0x1fd4129863b06ca 0x60479b8fe502d2 0x9a47038fed05e2)) (q (w 0x3f7c7ce47538ef6 0x10c431d807d0d32 0x3db477087f507c2 0x1ce43f487351c0e) (w 0x1afa7efc72f0e92 0x3be42418fef8816 0x1e7a7f8c72f0f42 0x1a645218ff3843e)))) (q (q (q (w 0x1fd47ef863b037e 0x6041468ff10752 0x1cd439782691c0e 0x2e447d18fde9feb) (w 0x3fd414782ed05ea 0x9a4703875302d6 0x3f7e397877b0e6a 0x5ac2188b911fa5)) (q (w 0x3db4770807d05da 0x36fc1478fed1dbe 0x3f7c0c38fc7145a 0x1d243bd8feb014e) (w 0x1ce439787350fd2 0x3fc1348e071fd2 0x14844cf40a78202 0x8c4a0887d126e))) (q (q (w 0xaac116879e9f8f 0x90a7efc26f0552 0xb4431d424384b6 0x3a4c4994ff5855e) (w 0x2302749c8e91176 0x7940504c6d98da 0x2424e849b014e 0x11ae2358d289fef)) (q (w 0x213446489571175 0x11ac262825313fe 0xb46458483098a 0x126c05380a11fee) (w 0xb84004849d01fa 0x24e474789508013 0x2f0447540a792aa 0x21544a8446b91ea))))) (q (q (q (q (w 0x21564aa88ef1272 0xba41af85551029 0xa442a087d30fb2 0x257c213842f071e) (w 0x32543b4800304da 0x131c24e849b00a2 0x3faa3b4c481099a 0x1da23ecc05101fe)) (q (w 0x126c24e87d9014e 0xe623b4c481098a 0x1fd21cccda11eae 0xb2c703863b1f86) (w 0x1f6c0c087c305f2 0xe3c14882930fba 0x1e3a3ecc00304da 0x255447788d90686))) (q (q (w 0x9ac0ce821d1f0a 0x323414981cb04ce 0x3d5c1cc81851fd2 0x12043b487d91b42) (w 0x127424d805101fa 0xd923b4c4cd098e 0x3fb40e6828d055a 0x2a8c0b289b3154a)) (q (w 0x2d406b87350e5e 0x1f6624e849b00a2 0x1f6470382691365 0x127405a849b00a2) (w 0xfcc4d947d981ae 0x9ac1748361051e 0x1cd43978cb91546 0x126c02880b501ae)))) (q (q (q (w 0x131424e87d9014e 0x1502053c769090e 0x1f40e080a502ce 0xb440ea828f1486) (w 0x9a431d8817096a 0x109c21887f51fb6 0x1dec3a4873512be 0x126c02880b50e5e)) (q (w 0x12d41688a268383 0x3f6c134863b102e 0x372c4af81c10fea 0x3b2c39a80a710aa) (w 0x1da424380b501ae 0x14426284c7099a 0x23aa053c49d0936 0x14bc65941c19f7a))) (q (q (w 0x53c0af828109ca 0xde4680813b05ca 0x21f447586a10626 0x14ea140c0231282) (w 0x2d406b8da10806 0x14405384850906 0xb84004849d0936 0x109c20188c2814f)) (q (w 0x302429d80d71d96 0x29c26784850906 0x2424e849b00a2 0x22f474788c6814f) (w 0x39540b843f39192 0x220c18c85b50aae 0x1da665e89411296 0x69c3b489db12b9))))))))) (q (q (q (q (q (q (q (q (w 0x6741d383f31602 0x73c0e5849b04a6 0x12740f280210056 0x133c26280d305c2) (w 0x1da605380a10012 0xfcc1f3830b06f9 0x73c12281cb18de 0x2840f280210056)) (q (w 0x133c2628769014e 0x23da050c2e10012 0x31bc1f989d308d6 0x2840538ea683cb) (w 0x232462888e08143 0x1ce44158f7a814f 0x133c1f3c38b04da 0x12142438293099a))) (q (q (w 0x3fb44d9446b830e 0x126c02887350e5e 0x1d3c47e4769893a 0x3b2c41584cd0902) (w 0x126c24e805108d6 0x224c53088e08e9f 0x348c0dc47d98046 0x19e42dc8ec300e6)) (q (w 0x23d447686a1024e 0x23240acc6f11ee 0x56c0a5809d001a 0x96444081f10276) (w 0xd245fc887f04be 0x92242ac0231c3a 0x2b62441c1c91d6a 0x215443f8bef09ca)))) (q (q (q (w 0x257470e894890ab 0x2054441819d10aa 0x109429e8167013e 0xa3c7b68ee105ce) (w 0x312c1528269145a 0x34c1d380fd05c2 0x1cbc3bd8ecb0fd2 0x11ac06b80d50ed2)) (q (w 0x30d424d849d00a2 0x284004874f030e 0xfac1768a5c813f 0x176c2138ee11f46) (w 0x133c6df8bbb0a76 0x3b2c06a87e9013e 0x126c028846b01ae 0x240c3849d186a))) (q (q (w 0x2572004cf870142 0x3a3c3e8409f814e 0x3f3c49940a1898a 0x32e2050c4c50142) (w 0x28424240a784d6 0xb8661988d48143 0x1740dd446b9d1e 0x194c30486010f1e)) (q (w 0x14f633e86f70df2 0x6141cc80a70525 0x1fac51b80030002 0x140c2358951014f) (w 0x13146ed84fd0142 0x28624384850812 0xe661738a111591 0x1d3e2f08e8b0e2e))))) (q (q (q (q (w 0xe662f083991389 0x1d3c49a8503014d 0x2844aa895d1282 0x376c2628409070e) (w 0x11aa050c485090e 0x24b2053c4fd098a 0xb544e4476989e2 0x83c3248ba51456)) (q (w 0x16fc3fc856f02ee 0x1a845a985e10cca 0x13f43c7c7010046 0x29c24182e1070e) (w 0x14f40b140a789fa 0x1c2c29ec10f06aa 0x20f242ac4fd102b 0x216404a80910022))) (q (q (w 0x1004201854302ca 0x24cc4a88481146e 0x187437648838046 0xe9c1d583d91292) (w 0x2fc442c46ed8b7e 0x1240e6824504a6 0x1e4376849f009e 0x3b2c023883d0736)) (q (w 0x4e444184831b96 0x57c0b1853d027a 0x140c27f810f06aa 0x24fc46f88551266) (w 0x35c27e80a712a2 0x2fba376c0090142 0x152c6ac845b0d46 0x216627887171e1a)))) (q (q (q (w 0x91424f81a91365 0x11b41ec893b074e 0x5944a5885b00f6 0x100c2b785430aae) (w 0xe1c2408a370b7e 0x13fc281894112aa 0x31242e9485b892e 0x15bc2a885571296)) (q (w 0x11c41f85bf0736 0x372c10a8ecb0272 0x43c42d8483098a 0x178442c89350a06) (w 0x257447089410cca 0x35437689551126 0x13f405080d301ae 0x253a050c0230012))) (q (q (w 0x30744148503100a 0x376c7548c5b0bbe 0x174e0c3848511c6 0x234a2efc4f11375) (w 0x21666ec86ed9862 0x216242dc04d1969 0x235a42cc70109fa 0x1cbc7d78c31128a)) (q (w 0x1c045db83891e92 0x21640c38c3509fa 0x72a42cc0d501ae 0x67424f88838092) (w 0x193c75f8599074e 0x25243008c870b72 0xe247a4872f1f5e 0x230e4998c3509fa)))))) (q (q (q (q (q (w 0x23f447f8c5b125d 0x13fc1aa88c30906 0x19f442a89330a06 0x35c0c3885911be) (w 0x215600485d301aa 0x220a461c7170bbd 0x216e42d849f009e 0x24d428184ff15a6)) (q (w 0x35442a895d1186 0x61c61a85d301ae 0x2542050c0090142 0x1edc49689390e9e) (w 0x121c26283870812 0x35c51b474f890a 0xd9c129816890ab 0x6041468fbf06ca))) (q (q (w 0x24be38b8dd89107 0xc1c79883511be9 0x21e410a86d9027a 0x33324a2c023021e) (w 0x3cc422b83d900d2 0x127c1d3894509ca 0x193c32b885b1366 0x1fe42b7817f0c92)) (q (w 0x43c33285e10b7e 0x255e49788d31252 0x104a4e4c3870802 0xc7c429864704a6) (w 0xa240878ded1aba 0x1da437487170516 0x24b4703893911b2 0x2152209c5cd0b92)))) (q (q (q (w 0x35406b80d31392 0x2427e892e90a7 0x66418d8b1490ab 0x255c2df839b0ae2) (w 0x19942f089450c9e 0x13f442a88d31252 0x120c26282850012 0x214c24187b70802)) (q (w 0x35c06984fd0826 0x1424285874f01aa 0x104e05080090a0a 0x237c429c10f1c75) (w 0x1424282874f0826 0x104e05080090a16 0x1d3e1f58c5b1885 0x216c06b80d50e72))) (q (q (w 0x104c0c385d3186a 0x2405085090a16 0xe661cc81c08143 0x23da209c53d11bd) (w 0x29c20945d38fb2 0x29e27e8c6f0ba6 0x1f6638b871911d1 0x3b540b143998732)) (q (w 0xd04087846f08b6 0x237c49987230a96 0x13141c3839911ea 0x2faa1ccc485090e) (w 0x119422d86a3161a 0x7060e0854b1aba 0x24a447485e11d91 0x1da451b41c18382))))) (q (q (q (q (w 0x120c4e480d70382 0x34c3ec81c1098a 0xaea0e0c0d501ae 0x43c1a08a6102f2) (w 0x23d446f89330e46 0x142428583990382 0x8c27e80a70a0a 0xa4c62d83e6814f)) (q (w 0x7060c38485090e 0x31bc2e988590825 0x61c42d81c109fa 0xe6600480a1014e) (w 0xe64284850b0e9d 0x30d442d81c11d96 0x2405080a7030e 0x29e37689348143))) (q (q (w 0x24d20e0c03b1d55 0x13c42a443998e36 0x5ec0bc82bc87cf 0xd0c33e8b430827) (w 0x257447a88df1266 0x2d1c4a0446f8046 0x1c1438188e88ba7 0x1bb41cc88f68ddb)) (q (w 0x1bb603481cc8733 0xe2c6cb826d0e71 0x121424388e30526 0x10b4558474f830e) (w 0x1d3c1c5826d0ed3 0x1d3e0c384870526 0x2fa42cc26b1f45 0x140c51b40bf81fe)))) (q (q (q (w 0x376c2048f6f128b 0x381c7f48485090e 0x1744287495784d2 0x220c25b85d19026) (w 0x6047f287f10c76 0x1cd47658e071fda 0x35439387770e5e 0x3fa41348b6712ae)) (q (w 0x27266bc82b29107 0xdb42c7822b0bfd 0xf8c2ea49db834e 0x27fe1348e0707ca) (w 0x1fc431d82d1102d 0xb461348a430b1e 0x35476589ff0ba1 0xcac34e82d29423))) (q (q (w 0x9a40c0828d0af2 0xdb4372858e944f 0x23c1004a2d834e 0x18ec16582f903a2) (w 0xa3c17cca2d0fe2 0x4d41f58403144e 0x28447eb85090a16 0x3b2c1348e0702d6)) (q (w 0x1dc439387b90eee 0x35439587510016 0x35476585d09423 0x69c3718e648ba3) (w 0xbe2516c2b30562 0x289c1478a2d0932 0x10142e8816b026a 0x120c25984d7129e))))))) (q (q (q (q (q (q (w 0x201c70388831422 0x1c9c3dc87771d96 0x1cac3a8800b0ee2 0x3fa4004895701aa) (w 0x4d6050826916ce 0xb4415681bf06c9 0x3f941d785fb093e 0x1cd47f68181051a)) (q (w 0x13fc28288370fd2 0x1cbc7038ecb0a06 0x2d9c7f4895701aa 0x12644e441bf84d2) (w 0xbe63fc88ea85a3 0x1fe44a083490501 0x344a140c0fd05f2 0x23d44a483490c02))) (q (q (w 0x5fc637828112ba 0x1a4c40b82cb051e 0x276c13487f10c76 0xe1c0df82d1093e) (w 0x3d246e584010906 0x4d4281850509fe 0x354765872f106e 0x3fa4004895701a6)) (q (w 0x2841348b671c0e 0x3f4c0e18f78826b 0x1d1c228820100fa 0x24aa0dfc7270f4e) (w 0x18f433c86d509e2 0x6fa0e1c6a10dee 0x1d440c3819f011e 0x1ddc0b583890e56)))) (q (q (q (w 0x71452941bf8e4e 0x1ff40df41c5830e 0x6fe1348e07038a 0x10d4100807d0451) (w 0x7140cf81bf0852 0x9a4703838902d6 0x1ddc3a38ecb030e 0x6fe06a87270f4e)) (q (w 0x71662d84b309ad 0x61c0e281bf0905 0x310a0dfcecb100e 0x6fc2818f491b96) (w 0x3b2c39a872f1fda 0x61c4de828f01aa 0x3fa47038b67026a 0x28600480a104d2))) (q (q (w 0x61475487271a7d 0x4d6148826d052a 0x73441082470e65 0x127c024804f0bba) (w 0x1ae409a8a37085a 0x30040c2863704d6 0xbc475482950522 0x9b46d041358d5e)) (q (w 0x143c2c8858e837f 0x271c3f688090346 0xe3a0e2c7ef0f6a 0x68c2c742298fba) (w 0x1e941c787d30aaa 0x18ec0e284330452 0x60417686b31eea 0x6fc70382930522))))) (q (q (q (q (w 0x376c24284d3099e 0x20a454e41bf890e 0xa1c0e2c38f0fb6 0xa0642d81810c6e) (w 0xa1e1c787db0fe9 0x127c219804f0b1e 0x1acc7ba8a370c76 0x6fc1408e070522)) (q (w 0x376c24284d3099e 0x9745d141bf890e 0x93e2e488ef049e 0x8741278f851f25) (w 0x9ac17382f5048a 0xa540e581cf0c72 0x40c280250526 0x133c2698135037e))) (q (q (w 0x4d624284871bb6 0x120435e840b1b41 0xa2c42d82890c6e 0x1e820dfc0d501ae) (w 0x35c42d872f0ed2 0x120c600824f81aa 0x1abc1458289037e 0x102c2ee41bf826a)) (q (w 0x20ac1788edf0d7e 0xb2e25b863a8503 0x19e42ab86011ec1 0x19f41a186f685a3) (w 0xbb47d48f6c85f3 0x26cc7f8849f051a 0xa041c783e107c6 0x35c76587dd1f1e)))) (q (q (q (w 0x12040df8e0701aa 0x177435f44d7826a 0xe3c3ed88290ba3 0xa340c0848101ae) (w 0x216c1468fef10b6 0x28409a848109ae 0x40c24f44d78012 0xfac3b285fb885a)) (q (w 0x35406b8ecb0016 0x1f2c0b48cc48ea3 0x1da63d181df0efe 0x1e9e2ee87ed1049) (w 0x202428786951539 0x381c3f587b51052 0x1f2e26984b3099e 0x1e9e31d87a70d71))) (q (q (w 0x127a198c3311949 0x1f2c216881796d6 0x120c1278181051a 0x34c0df8e0709ae) (w 0x4d60508009026a 0x36d431d85db10b1 0x12dc24f8f6d0aa6 0x3543a889b307ca)) (q (w 0x30d442d874f01ae 0x2409a81871b7e 0x3fc6d041358142 0x133c2698f75093e) (w 0x12142438ddb0522 0x9a45b38e071fd2 0x93e0d3858e837f 0x67c521821f1f39)))))) (q (q (q (q (q (w 0x9a40c0807d000a 0xa3a002c7270e8e 0x18ec34c80050d66 0x1d4c0b5824f0fe2) (w 0x10b421484350866 0x381c26784d30f42 0x1ddc39787351d96 0x2d9c0df80d50e4e)) (q (w 0x27fa002cfe904d2 0x2d9c0df8ecb1fd2 0x3f9c3d144d784d2 0x59c14682ed0492) (w 0x102c2a18edf0d7e 0x9a41f5850f0806 0x6042e847479026 0x17461f08269051e))) (q (q (w 0x67c521821f0391 0x174414682f50f46 0x93c3f8863b0d32 0x135c3a3842d0866) (w 0x1ddc00284830502 0x1cd4397882b1f1e 0x6fc06a8ecb0e4e 0x381c7f480a10012)) (q (w 0x1609a826916ce 0x67c529821f1485 0xbb417a87350f46 0x61c4de828f01aa) (w 0x3fa47038b67000a 0x16050813504d2 0x40c2878d9f093d 0x31143da88090ec2)))) (q (q (q (w 0x2860e587eb0f2e 0x14dc4c883671ea9 0x76416480a10a6a 0x1ec416681cf03aa) (w 0xc01780250052 0x1ecc3d687d3071e 0x121c2048ddb0fd6 0x1e546224029890a)) (q (w 0x1d9401780250143 0x162405e81031366 0xa42168433093e 0x33fa014c4870c72) (w 0x216c5c281358f16 0x102401480070002 0x22ea014c485090e 0x24cc46988e918b2))) (q (q (w 0x140148008837f 0xa06087876e8053 0xa364a889ef11b1 0x2302166cca112a9) (w 0xa60148005051a 0x2382146c4091de5 0xc5c6ae88930ede 0x1c5c49a44d79782)) (q (w 0x3f43e884d70e02 0x10b424f8f731dd6 0x22ea146c4c5051a 0x3efc64d44d78e2e) (w 0x127c1268cb90b0e 0x40c62281cf0396 0x1e5c001802f004a 0x1fac3da8761146e))))) (q (q (q (q (w 0xa3420480090a16 0x376c0148e07000a 0xa3624284870012 0x1240278da91e05) (w 0x14d6000842d093e 0xafa2e8c001146e 0xd040878a010c8e 0x22cc26b86651ab2)) (q (w 0x22ec45e88b1130a 0x234c72388ca8e8f 0x102451b474f91aa 0x121c6ed84851c0e) (w 0x1d1c714874e8ea7 0x127c12283a71e56 0xbc0128103039e 0x1d841c387530006))) (q (q (w 0x381c20485d10f6a 0x121c6ed8485098a 0x1d3e02e8da68e8f 0x43c0b18b9f0586) (w 0x231c46f88f50682 0x174414684fd0e8e 0x121c6ed84850812 0x2400280291c0e)) (q (w 0x163c0ce87c48e8f 0x3bac07e8c9118f6 0x10cc285849f1ee6 0x17441468747085a) (w 0x121c6ed84c50812 0x140048e07090a 0x11ac58140298052 0x13f424284c507e6)))) (q (q (q (w 0x2401485051dd6 0xb3446c4029800a 0xbe2146c023110a 0x232445888b30d42) (w 0x13f426b8dd8859b 0xb451b43f39176 0x3a840bf885a8e8f 0x381c49c80b91f16)) (q (w 0x15ba0eec0d303ba 0x13f46ec47538c9e 0x292c324856e8edf 0x21e42f0810f0b7e) (w 0x34c3b787959252 0x1dbe01183870cd2 0x1dbc3d6cdd911a5 0x1c5c3ca476f89fa))) (q (q (w 0x8c1c3866901a6 0x1ec638b88d28f2b 0xa023b7c76f0f2a 0x24a443c8d5d062e) (w 0x120c26284fd1bb2 0x1ec2140c4fd0f5a 0xfcc3b7828113de 0xc5e5d088b08503)) (q (w 0xa041f9cba111bd 0xa4002800901a6 0x232461988b08053 0x1dbe28284fd0503) (w 0x13f45818ceb05c1 0x23da170c76f0a0a 0x1c14166476f9342 0x3baa166c8c91166)))))))) (q (q (q (q (q (w 0x24014850505c2 0x142c3db4029800a 0x23042628f1905c3 0x121424384091bb6) (w 0x1eb6371863a8f2b 0x3f1a3d8ce3d1165 0x1b5436882171aba 0x24a23e2c6690d42)) (q (w 0x1a8438087c51aba 0x1f2e2d8856e8f8b 0x25044a585570bc2 0x10cc12786690f8a) (w 0x30fc49647c5885a 0x1f1477a8ef31272 0x208607f8bd08fa3 0x73c1268a471971))) (q (q (w 0x20d439c802f004a 0x142c2e887eb07d6 0xc9c74388211832 0x3bca3e8c3870fa2) (w 0x20823e2cc6d0f8a 0x23aa3d6c2710f5a 0x19a44e986d10bc2 0xebc155849e90b3)) (q (w 0x1ce401780250396 0x142c3fa87ad0c76 0xbc01281ca9107 0x21624abcefb0e72) (w 0x220c34988598fb2 0xfac3f08957034e 0x142c2e887eb0f6a 0x274414d8cf69323)))) (q (q (q (w 0x23bc133871b061a 0x1f144c88e07125a 0x376c3ca86690fa2 0x121c2048387098a) (w 0x24ca14dc023090a 0x254417087959fa2 0x376c26284090536 0x22fa14dc485090e)) (q (w 0xb8645e88c905a2 0xe6444982a311ed 0x8c58383768547 0x69c16889488f8b) (w 0x13478147d1833a 0x127a4e4c1a51323 0x1cac08081a51322 0x13c478c49918f0a))) (q (q (w 0x17bc0cc49d19176 0x4c42b7857500f2 0x3a1c45f85570b6a 0xa6c069838713a2) (w 0x2401488bd0cca 0x16c42cd45ef800a 0xad4788819d0be6 0x205c19383a70932)) (q (w 0x131478c8e87117e 0x34c45e85ef0906 0x2400280290536 0x205e0d383ae8bdf) (w 0x1f4c4e489570fbe 0xfa42ea838f0f1a 0x274e01689d187c6 0x17cc31c8a1d0df1))))) (q (q (q (q (w 0x276e0d3824f0b1a 0x127c05a81011b41 0x1400483e313a6 0x205c24f49d3805a) (w 0x1f9400380ff1df6 0x143c404880d1322 0xb4002800913a6 0x127c05a8da0902f)) (q (w 0x274e1f0842d0a6a 0xa414d802d102e 0x2de240bc009000a 0xa6c24184c501a6) (w 0x240028029102e 0x208476c45ef8bde 0xb47848817864e 0x322c126879a93ff))) (q (q (w 0x17242fe8eff105e 0x3c4413781a5033e 0x280619382b1056a 0x2f843be816906cd) (w 0x1fb431d869d03be 0x94c1558e071062 0x322c0e58247049a 0x280478480210056)) (q (w 0x142c19388211d0e 0x674168477d8536 0x20244e8850e9063 0x20c477d4a119322) (w 0x20c64ae893f1422 0xeac77d89d11eb1 0x12644188949034e 0x5fc2d885749063)))) (q (q (q (w 0x9bc1558cb90392 0x25243f885570c76 0x231c49f866d12a2 0x287438589da943b) (w 0x1cd4404850f096e 0x2d408089910e72 0x24cc27e8831093e 0xe1c3be85ef12ba)) (q (w 0x14014829b005a 0x1a4c37948318012 0x19e43858601143a 0x2d44a487390e6a) (w 0x10cc29a849f049e 0xb441883e1085a 0x24cc14d84fd070e 0xa43be85ef12ba))) (w 0x379c009000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,4464580488033418518569),(4,4464580491881843695657),(5,220453289377796),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(17,235),(20,307045703586190825836301959209),(24,563003284902903825),(25,120958896750725),(26,98531291680769657035685929),(47,90713400713236),(49,69827377856572),(51,319793510184312853),(59,387322213545590788),(79,76773910655343426886090804),(80,992859347341563968786670878726),(83,77380587516765934992490550),(91,155035032051733),(93,155037179535383),(95,3209981194294503047187),(99,1204360),(100,3837386668332997222408),(102,5152356035465265054677792212811931),(110,468430992672546863),(122,125906229543045),(130,25994192765705135744663556),(153,571992890495377446),(154,1000285776880560203029144551428),(155,155037179830299),(159,1126021967399051411),(170,14647106637931078631428),(182,12147933320),(183,9445872513900345041084),(184,9335178509518388756565),(185,120960573808661),(186,5132053815797784654234914101256263),(197,454899300049461268),(199,10773348923201055662084),(200,10773348927599370608644),(204,98967590576260),(205,125355869642884),(212,3837386685925183266823),(215,10847144907794660253702),(216,10847144912193109417990),(217,140203236565207),(220,100067236438150),(221,126455515504774),(222,126456052375686),(223,67705896988974545163960372),(224,12080947341),(225,633902378470167538238770430048),(226,309521885748534441165378125828),(233,9039706321523815121043),(235,127008962699430),(238,249116768540006938322070222791852840624132),(239,1806001728584532012),(241,1099003666021966005),(242,626473225859263247584059719732),(245,14647097629632178044934),(246,633902378359536635932738773170),(247,262474724200294771623815618598),(256,141570758156406662778598415596082377572356),(262,262472608211103519596565544964),(265,1071984268623061157),(266,70730351792705522560581780),(272,1648378493358686257),(274,30239925592079),(276,1837523628649390084),(286,752161617890566214),(288,1076482369484349590),(289,8781505959233355653262),(292,14610298719827592028177),(295,4058752127206894788649),(299,8633945523490613641361),(302,106115489988671),(314,15089697890763104739346),(320,9335052399378812026932),(321,1182081069936244715449343555426715923443261444),(323,3763586205430411993092),(326,9335052399928568274998),(332,103366241058964),(333,168797335985209355352089722337923185319956),(337,76776124413263154497978432),(347,3837377657284981858309),(348,76473782561670214143615044),(349,104465886920854),(353,1107989974220185750),(357,53882445848626),(358,76472749255711228795732020),(359,52232641437718),(360,140203236565158),(366,8412706189043701383222),(368,6641575533349660557364),(369,140204712976574),(380,9445881521098123124919),(383,1053948428361777314),(385,1053946228801650850),(387,1139539361270186146),(391,77380661402821426129911970),(394,864795044452089920),(395,98965979054132),(408,432886028566170838442820860875521208500242),(410,106115690905654),(413,1053948428495978658),(414,9408893426020367302818),(422,9408893424920318804130),(425,9445881510650816422063),(428,9224218816401341038746),(438,463904850171043881),(440,1368199),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(460,1157564200911634496),(466,1026937276964839556),(479,122060220784775),(482,1035945575865442438),(489,140204712927415),(499,140754468741342),(501,1837526928123871308),(503,923326993851793540),(505,138548398227510),(506,932334193106534532),(508,436884902143926289),(509,986377388634980484),(510,9445872513900546457788),(511,119860593524899),(518,15266548998474361579289868424012430600009929339460535109861380),(521,135252682399907),(525,1153060606586691772),(526,454892702778335252),(542,1108003719927685270),(543,1144045712428294318),(565,9408979010358151512118),(567,9297726534878826594358),(573,1148541612990840974),(574,981902380739747986),(582,120960574849172),(586,34088551882774),(595,122060220711062),(598,123709488226454),(602,15053110685878018875453),(618,33551602663466231138934790),(619,1157564204535513140),(666,17281992421399176030518632078587011079),(670,140754602934455),(682,213861857525859),(686,4612176966318350024741),(697,1062977070777794724),(700,172881056695165467609009314812748277792772),(712,38387490413869084560539692),(713,1121523314164293729),(714,16040648871),(717,1071984270166769830),(719,117108055801989),(738,262474119257706580643923804166),(743,864759302471467060),(744,144297005566899308591490864799299542523911),(745,8412282806146628583478),(746,1010191112280866795431804895236),(750,1639370194458083372),(751,17181941985),(757,77380034150470326601253037),(759,344386693180241741228008623466632733794345),(760,1135037413527748780),(765,84023849736447334371442694),(766,1648378493358686254),(767,1648386740299874350),(777,1144045712428351662),(780,77078356160949720335237297),(836,17114800359),(837,17114833145),(839,17181909224),(840,1652879343401680972),(847,14905536733288342437946),(853,74357940935341591244529842),(854,99515802632276),(875,1153060608667254972),(877,31435281358727548951117831),(886,617050326775963686),(888,140203236565190),(889,20605488363749992741146492013826809897),(892,1153061708313116862),(893,15302172813),(906,139104933036225),(912,17614360255194815450199064448174727207),(915,213856219611140),(916,1121531005711491109),(917,216055242866692),(918,28110661563314022130049030),(919,218254266122244),(920,616564265711283714835000279132),(921,1751958533056086060),(922,222652312633348),(923,3318039),(924,224851335888900),(925,81919790981188),(928,3252489),(929,3318025),(930,3350793),(931,32040223973969267557703701),(933,3285261),(934,1139536064815071328),(935,135801968320655),(936,17614197995917986568899581996653780998),(937,9261364533069216522436),(938,3350799),(940,3252501),(942,3318037),(943,3350805),(945,262474118076966323544475885574),(947,139104663568468),(948,20937491106734546876532177426207571984),(949,3186971),(950,3219739),(951,864791745916813376),(953,3318043),(954,3350811),(958,1416266117442679778842870200035514376574631977),(959,3318049),(960,3350817),(962,3219749),(963,3252517),(964,3285285),(966,3350821),(967,1148557008570138820),(969,3252519),(970,1135028060833153120),(972,3350823),(973,1769972931565568044),(974,14646976032994075500562),(975,1783483730447679532),(976,14610384314611744284750),(977,1819512527466643500),(978,1842030525603495980),(979,309521885822429507699563970604),(981,3285297),(982,4685914399718349660179),(983,14351828127814722674706),(984,76472860125378540233818164),(985,1751958535203831884),(986,1769972933713313868),(987,37480611550193828399530060),(989,3219773),(991,37480611406061045989908526),(993,3350845),(994,633902377437019264621860896916),(997,9003074084491283415236),(999,3350847),(1000,77078319190838247581622311),(1002,3219781),(1003,1139536064882180192),(1004,141304223498304),(1005,3318085),(1007,3187015),(1009,3252551),(1010,3285319),(1011,3318087),(1013,1824016129241759820),(1014,218259904036963),(1015,1783483732595425356),(1016,224307217989731),(1017,216060880781411),(1018,222108194734179),(1020,139103590449316),(1021,1824002384541089808),(1023,170158797759892054830374718422154255646764),(1026,3318109),(1031,3318111),(1032,70126220951342272520568966),(1034,140202833854647),(1035,2576123539907131745018963392905220),(1036,14499708363666732302394),(1037,8781695141208258961583),(1038,973058653721331998607387508780),(1040,47832917008403),(1041,80273342496875),(1043,3285357),(1046,80273342496808),(1049,1026900988382969956),(1052,954843394345042004),(1053,864771401797632064),(1054,1134987379439861884),(1055,1143994578694602878),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1059,127005875388591),(1060,77380587561805234298069154),(1063,1008886589873487968),(1065,1499157),(1066,76472859670451199954034729),(1068,76473782453553580611469376),(1069,468422192754098183),(1070,864760406009970752),(1072,631425893670486598187381924002),(1074,1134987379641188476),(1076,69825565777970),(1078,810728206269186100),(1079,8634116662475879710870),(1080,1098994319703179412),(1082,9335097462319832539309),(1085,125908511531156),(1087,16980222145),(1089,306087041421726674669605844189980453956929199418974214),(1091,468429893161099341),(1092,1108016365720871127),(1094,631423777755100336306609701014),(1096,572025879535558743),(1101,77078356106902126760206498),(1108,1153061709319823535),(1114,1035946125889560754),(1121,2072801),(1126,5192928284428129180262052457103510),(1133,74357498236005667501957255),(1137,3984965149811403989012),(1144,572025878461669447),(1148,864791743903596608),(1149,8449568142649491169340),(1150,3984965149812410720297),(1151,3837377668281373466665),(1152,15503990919),(1153,262461424171356899302904479748),(1154,262461424171356899304313880582),(1155,1116972980930379896),(1156,125908377272456),(1157,68917073743765065298002044),(1160,69827377684559),(1161,1143996227424780340),(1168,544992186539368455),(1175,16980386014),(1181,574473699359187608764872269960),(1186,2150183035314890553393951082586116),(1191,1567320846489067599),(1193,12027736554903505084422),(1195,1012666387416795292665098059782),(1199,56631359103055),(1200,69827377741886),(1201,95118830026900),(1202,14429618321),(1203,3837386676579804168214),(1204,563003286044123168),(1205,1117012568181407864),(1206,131401304367238),(1207,1071984270166614182),(1208,77380661402830224169296070),(1209,67624126308374),(1210,1013432525396541492),(1211,1148557009912430812),(1212,9445881522748330311893),(1213,1148539965200285846),(1214,17114521810),(1215,10134519894),(1216,135802303979668),(1217,117112082702469),(1218,1067452076055625780),(1219,134702322122872),(1220,9445872512251077689564),(1221,495453140528439366),(1222,9408979022452780179644),(1223,1148548761964495038),(1224,7971244495989633307269573162188804),(1225,140752589668572),(1226,1148524018187550862),(1227,1148557007965921461),(1228,463918594066292755),(1229,1148541614937571521),(1230,1153060608197394608),(1231,77380661348783180349800610),(1232,17114259637),(1233,9335151507164830122180),(1234,127008023134358),(1235,135255031472338),(1236,139102516822221),(1237,9445881522748867313852),(1238,120960574963893),(1239,15101255815),(1240,572024229194113079),(1241,243207025469734916),(1242,2097401),(1243,9076622340864583655447),(1244,14295867540),(1245,17181712604),(1246,30240126828564),(1247,136905774579798),(1248,136902151225532),(1249,136905574121655),(1250,1153060608197492924),(1251,32039854985043497118449708),(1252,5922721126020224298640542076559364),(1253,9408979019702189138082),(1254,139104663568436),(1255,140754200461495),(1256,9500875809233216662669806633753176127715194249220),(1257,17281992421399176030487097534608220164),(1258,140754602696880),(1259,1108020212937572502),(1260,94295721614519905073462063883724923224358516108369926),(1262,5323619866087593805117643612622811061819397117772594896273426),(1263,15369773189),(1264,1139531664151527478),(1265,9999908916),(1266,1108020210789826710),(1267,1098981675453816980),(1268,9187532518028922773686),(1269,2040033),(1270,140754468577468),(1271,16980041909),(1272,1153060607592603709),(1273,1053968221987332231),(1274,123709488152726),(1275,69825498669118),(1276,126455515504777),(1277,1148518522240155798),(1278,140754602959056),(1279,21103604038919223402814344399224643605),(1280,172880724428780861211414897428180018307090),(1281,118209782243382),(1282,9261089781600605954142),(1283,32989040254996),(1284,10067542161),(1285,69827377725500),(1286,1157562007659987028),(1287,1652879341253935148),(1288,772455583771048378940624628786285717835812803540869595140),(1289,572025878327337013),(1290,133),(1291,1044961022799683748),(1292,127557107253381),(1293,68725651243059),(1295,69825498636358),(1296,16980582631),(1297,33551602663466231273193518),(1298,140204444647656),(1300,2398355985748178935849),(1301,9445881522749001547998),(1302,1010197459141419755740418351126),(1303,9335106447525834768546),(1304,2109625644653816218670690182774790),(1305,77078097870495644843958422),(1306,32989040255012),(1307,32040223973969267557703684),(1308,563007134804353069),(1309,436899746759057425),(1310,16980336855),(1311,76473561146694288360972484),(1312,1098977826827305021),(1313,34088551882790),(1314,3837386693623106936873),(1316,1153027620096827559),(1317,609140252437304072374580330644),(1318,75566866777478066511241399),(1319,73753182904656193364131925),(1320,1319612968828518444),(1321,3837377660034230853670),(1322,1116993323036344440),(1323,68725986992148),(1324,109409930584151),(1325,69822679752751),(1326,68725584339004),(1327,292766963879641105),(1328,1153050160420806818),(1329,1153052362061512877),(1330,14757962765303624187982),(1331,633901471222454571343560704204),(1332,1148555905367113890),(1333,562985691106377760),(1334,135254628819094),(1335,1153050160420749474),(1336,114905475416096),(1337,69827377856604),(1338,4686035998007666155573),(1339,118210453495989),(1340,134152566751396),(1341,122058542899350),(1342,314473646127153998484904353836),(1343,563017029805252677),(1344,1098981675453816996),(1345,131404458352762),(1346,563017030140862524),(1347,9003042535651304448173),(1348,67623992074260),(1349,8633945525140149616802),(1350,3837386668333064380454),(1351,68726725247027),(1352,4612172464368527114300),(1353,123709823836368),(1354,141303955308668),(1355,140202498285778),(1356,9335151507164830122148),(1357,58033973932232846176862260),(1359,13221142548),(1360,69825297104947),(1361,119687567288492761461465120),(1363,1026937825311236228),(1364,122602056810528),(1365,13221199957),(1366,9445881522749001547966),(1367,30240126844950),(1369,8560320698775009263749),(1370,572010485164728352),(1371,1121531010141839510),(1372,120958896734355),(1373,936845491127328910),(1374,563000534983155732),(1375,125908847075461),(1376,1144031959606616104),(1377,945853788350218387),(1378,14295687315),(1379,117110270509203),(1381,114358941237381),(1382,572010484829134927),(1383,623988277804311466755734274188),(1384,563017030409134125),(1386,136905708339413),(1387,16980287698),(1388,120960977436820),(1389,17115859191956264768328781549573029892),(1390,616568497283720817802066059390),(1391,136905708339381),(1392,140204444541154),(1393,136901949841586),(1394,127557309071493),(1395,1098996520874180756),(1396,486445941139071012),(1397,8560329705973257527462),(1398,1153052362061488304),(1399,16712122612),(1400,140754200477925),(1401,9445804950009323200717),(1402,9408893443614701092999),(1403,8032148677598882970545627991564341),(1404,140750441865391),(1405,936845491261546632),(1406,136905574113505),(1407,990895283725566097),(1410,118210789040275),(1411,631420150497895528918162882708),(1412,1108016365720846502),(1413,869298644079460476),(1415,1148546560793419938),(1416,136905708437733),(1417,1107994922022486151),(1419,117107988676648),(1420,127558449922184),(1421,17181909223),(1422,1148557008704356545),(1423,136905708437735),(1424,2109620692289712716710386317246500),(1425,896305396356022406),(1426,134152566751365),(1427,140752589652173),(1428,140754468741325),(1429,9445872513900344090685),(1430,1153050160420847778),(1431,17181712591),(1432,140752589553869),(1433,9076834016645281628337),(1434,105011884302430),(1435,1228933),(1436,1098999269653364869),(1437,16711983287),(1438,16711999717),(1439,16711999713),(1440,12148047933),(1441,9408893443612687655074),(1442,15503909074),(1444,140754468642997),(1445,1482775),(1446,1126004373065261234),(1447,1148524020133937318),(1448,9076843046387409870919),(1449,1153060609606852796),(1450,90713736257586),(1451,9076843046387410083975),(1452,999903582626168967),(1453,117112082825397),(1454,9445881518900173889726),(1455,1153061707910340784),(1456,1153061709118496990),(1457,8781690634858913120422),(1458,118211795779765),(1459,47832447205383),(1460,9408911461862038323366),(1462,9076838516396282527879),(1463,999903582626168977),(1464,9150521906049252991096),(1465,563000535318634528),(1466,633902378470221580884208165026),(1467,16711999701),(1469,495453140528439334),(1470,1040435979809628310),(1471,1044962121102721159),(1472,1139536614974324900),(1473,122058073038998),(1475,134705611202743),(1476,544992186539229222),(1477,1148524020133961878),(1478,77078097870502242115002530),(1479,9445881513402213130416),(1480,17614380458364770611592071022116913156),(1481,14429905059),(1482,9335106449725394895010),(1483,609136625549358389139277070407),(1484,68725181653069),(1485,9076870068535266418886),(1486,9002970490149545255045),(1488,1499284),(1489,69827377872958),(1491,134153372082354),(1492,1153045214564942031),(1493,140202833838287),(1494,8117526758669507674244),(1495,100615448461352),(1496,824257697989820468),(1497,9003002017000365129797),(1498,103908211294240),(1500,1026941673937477780),(1502,262474420308376188456381071364),(1503,9445881522749001416894),(1504,1153061709319807196),(1505,752191854459879465),(1506,1130538760830238870),(1507,495452590638030889),(1508,1148555356550946997),(1509,15503909011),(1510,14429888659),(1511,8117432183074916892736),(1513,549499084701474866),(1514,53332421550148),(1515,572010485097603104),(1516,5963285945831363328468749115490310),(1517,1148557008100319422),(1518,544996034964398118),(1519,121502545199136),(1520,37480611392548597437677612),(1521,125356205187204),(1522,3837386691973973729321),(1523,3837386693623241170985),(1524,990909030104211589),(1525,981897982156210240),(1526,247725470047715335),(1527,1144034165945630846),(1528,11812348037),(1529,9408979023552426025150),(1530,14831755284),(1531,16980385885),(1532,140200686092464),(1533,106115490046128),(1534,9334917261701163778102),(1535,14899929223),(1536,16912310332),(1537,14314961665113761153068),(1538,38085074315869460290191404),(1539,1098999269653364757),(1540,8389484636),(1541,67076786446391),(1542,118211393142934),(1543,68725651284027),(1544,76169005032684441536299062),(1545,69827176046639),(1546,69825296998447),(1547,9408979022453853921468),(1549,118211594469559),(1551,122106156919098101251711024),(1552,32038895664264827462058000),(1553,3984965149810598518789),(1554,3911115112128344326160),(1555,127008492937429),(1556,1639378441399271473),(1557,3099395315889445421062),(1558,1148557009711120606),(1559,1148557009711063262),(1560,1153061709319749815),(1561,140204712902839),(1562,58830852235300),(1563,262462330902642123870004674578),(1564,38387232159441056772317225),(1565,30239858483222),(1566,119990389043690583664001042),(1568,68725651152941),(1570,727940178934492589958258294790),(1571,8560316187477793742984),(1572,468430992672219143),(1574,486445941273698340),(1575,3837386691975785865248),(1577,9445881521099733917886),(1578,11732696752056584101934),(1579,486445941273698372),(1581,468429892825489444),(1582,9076766462650871070886),(1583,968378385771675814),(1584,1139531666433941652),(1585,77380587498732848476881044),(1586,76169447934717533352853600),(1587,8523702366),(1588,69825297104955),(1589,69825297129531),(1590,8117134914162153488436),(1591,141295700901952),(1592,58337681383412116867039380),(1593,14352044323139375169607),(1594,9187550532977523703905),(1595,1153060608197230779),(1596,139104932896988),(1598,9445872512250003554485),(1599,309516445619316224125420584997),(1600,108312969494662),(1601,468396903785209861),(1602,1026940575633997924),(1604,127008023158934),(1605,468400752277233669),(1607,1148557007965880501),(1609,140203236507863),(1611,123315119551120140694773822),(1612,58830852235332),(1614,9445881522749001441487),(1615,9445881522748866920621),(1617,113811265822860),(1618,698235057715145910666859528210),(1619,9076653868811560337447),(1620,70730204196258027511496836),(1621,1035953266741813289),(1622,9408947485158948700322),(1623,32947139744651717431099436),(1624,1837529677708247086),(1627,9335079445721897246901),(1628,14905446628855839596585),(1629,9076843046387410460847),(1630,140204712886453),(1631,140204712566957),(1632,981902380337037398),(1633,1153027620096893104),(1635,563005484933161020),(1636,118211594346631),(1637,562985691509088288),(1639,2576128491365168170659189591752748),(1640,262472608248019525746014027792),(1641,1139547059999326328),(1642,77078097852481246535712930),(1643,3837386668332527419400),(1644,4095636594411230838790),(1645,563017029805285453),(1646,463926292258414633),(1647,1153061707843215536),(1648,1026941674273022100),(1649,348491185552484632519179147932068046405794),(1650,127008023117960),(1651,136354073288824),(1652,113809185407112),(1653,140204712960181),(1654,572025878461554743),(1655,633901773896631307477961785506),(1656,8634058124478226407589),(1657,1148554809681100897),(1658,14942434715138039472204),(1660,1143981382944251966),(1661,563003286044188704),(1662,1004420928095387712),(1664,1053948428160475298),(1665,134153036538019),(1666,134153372082339),(1667,127008492937366),(1668,454893802491289620),(1669,74357498236005667501949062),(1670,626471413061253009550160543838),(1671,127557309087877),(1672,8560316187478465282246),(1673,9445881521099197178046),(1674,1148524020133937302),(1675,122060220588167),(1676,8523395679379461947524),(1677,69827377872990),(1678,9408974512256620175567),(1679,1153061709319676109),(1680,114360954527884),(1681,1153061709118619823),(1682,1008905830789808182),(1683,490950090522591317),(1685,1468220762757849127),(1686,4021840609817492029444),(1687,32946918347691286984171581),(1688,463906499438460975),(1689,468430992672694351),(1690,292766964148076561),(1691,140202431144134),(1692,1148553160413692102),(1693,120959232549018),(1694,563017030878896181),(1696,309521885969823306407869792293),(1697,16712007873),(1698,2040001),(1699,134152566751293),(1700,8191282194922742087814),(1701,1121513419298078868),(1702,80273543823400),(1703,766327098550681462537028701310900370802323520225212940293),(1704,1482885),(1705,9335065917328211591316),(1706,633902378470239620021729198242),(1707,10134519848),(1708,9335178535360133865692),(1709,14965989446),(1710,1153060609606852828),(1711,1139539361538695330),(1712,140202833854684),(1713,85221144821800),(1714,1040432131183132807),(1715,9408893446911222489250),(1716,1044961020786016365),(1717,9445777926760882086064),(1718,1107986125593673863),(1719,968356942006222888),(1720,16980582646),(1721,1108007568553951415),(1722,68916962941696832340721764),(1723,631425893670531656723845333154),(1725,12147892357),(1726,120958896668805),(1727,120958896939141),(1728,824241754668605480),(1729,118210789040294),(1730,68726725238869),(1731,950348591616041092),(1732,657605269384118312),(1733,83022859804712),(1734,135),(1735,454896551270432809),(1736,83022121566248),(1737,1787996129121304626),(1738,16980582615),(1740,141304223236136),(1741,1212551),(1742,1761428),(1744,3689691126247949647876),(1745,8412674663849934356612),(1746,9003038028203050565764),(1748,1319609671501783044),(1749,5354754220278617142819318164144132),(1750,959370086871089300),(1751,9003056068993060610221),(1752,140754200461543),(1753,10000318504),(1754,544994935452770340),(1755,136901480038575),(1756,9003074085041173471396),(1757,17114800357),(1758,10067517573),(1759,68726255427661),(1760,139104933036261),(1761,9076834016645281652910),(1762,104465886789671),(1763,140204712829121),(1764,1121527164602982497),(1765,15053020599040051159118),(1766,1044962121573073092),(1767,125908847091925),(1768,9445881512302030102690),(1769,1099004217925476562),(1770,126455716831366),(1771,1153051262550024368),(1772,17181712606),(1773,52232909922324),(1774,68726724984891),(1775,4464575992129231691817),(1776,463901001544704022),(1777,14295728309),(1778,1153061707239112879),(1779,9445881505702812704918),(1780,14765695109),(1781,1148541614937571473),(1783,15101313244),(1784,9076870068535266394319),(1785,1148545463832297679),(1787,53880163885111),(1788,17114521813),(1789,67076786413621),(1790,1071984270166999255),(1791,17114603728),(1792,8560320690527531335812),(1793,1153060608667254977),(1794,1212549),(1795,876594),(1796,125908377288852),(1797,56630687752199),(1798,140754602811582),(1799,1139548160517644476),(1800,31435871794148946349441060),(1801,140204713099439),(1802,571992890830938160),(1803,17114800372),(1804,571992890830938144),(1805,1098995421161300116),(1806,140203236311206),(1807,1121499673456427156),(1808,1013427027905642644),(1809,1108007568553951367),(1810,1053966022494265479),(1811,122058542530695),(1812,1139516820879220912),(1813,38387195238940657437827113),(1814,4686035998007800373303),(1815,81917643235378),(1816,139102651064525),(1817,16980304085),(1818,9126993941),(1819,8633945524590058242210),(1820,10067542151),(1821,1228821),(1822,1139534415682830529),(1823,9933299847),(1824,123709958095053),(1825,15369674899),(1826,140754602959063),(1828,9445795942808658780335),(1829,125908847075476),(1830,125908847075509),(1831,1098999269652856979),(1832,9445804952206936891567),(1833,123709823779023),(1835,114362498449541),(1836,1071984270166909094),(1837,123709957996749),(1838,571992890495352854),(1839,1108007568822427783),(1840,463926290647785513),(1841,1482902),(1843,16711868597),(1844,936861434247258248),(1845,1153060608197492917),(1846,68723436593188),(1847,454892702778163205),(1848,1153051262549876912),(1849,125908511531215),(1850,125908377288885),(1851,9408979023553500029150),(1852,572008833883758630),(1853,68725986992196),(1854,9003002016998419103892),(1855,1108007568822427798),(1856,9003074085041039106244),(1857,1228935),(1858,1499271),(1859,38387232159450402621153321),(1860,9334921795540850835510),(1861,1139536614907412668),(1862,7932955736241568268438),(1863,140204712960220),(1864,1148555359906676919),(1865,554650335870603229872374939700),(1866,1139534415213011140),(1867,117110136520868),(1868,3468402264857574277141),(1869,1108010315185176726),(1870,572024230267854903),(1871,2072825),(1872,1031424932129833108),(1873,9003038028203050582164),(1874,572010485164728400),(1876,292763115857453076),(1878,562985691710398496),(1879,8744801651410431770822),(1880,981901280825409620),(1881,9408893419422357930129),(1882,33539064520742),(1883,116558232862804),(1884,17614360193288141120020833650325110788),(1885,122106156919084357356306482),(1886,1040435979809603750),(1887,9408911461862038323398),(1888,77078356151936474907336882),(1889,1148545463832068262),(1890,314468809833471633321831620652),(1891,73753182904656193364852908),(1893,1842018980395655174),(1894,69826371084375),(1895,5192923331761572821935160869372066),(1896,20771662150582959212592493219796893702),(1897,612541232543621205),(1899,563017029805056045),(1901,122060220711095),(1902,136349442162808),(1903,563000534513369133),(1904,1468229559052197894),(1905,69825498636310),(1906,20937856214876187952746522438862782484),(1907,1148557009039884481),(1908,30830486412042050748956678),(1909,1134976383651856436),(1910,15101239489),(1911,121504558719036),(1912,1143983582705688677),(1913,38085074460002242498510924),(1915,3136189716049103593478),(1916,2535563673971069091792498601279492),(1917,47832447107091),(1918,68727664713805),(1919,234198726703366148),(1920,10773348927599706152964),(1921,722988418703555085364703068164),(1922,77078245480481981489201327),(1923,136903493566660),(1924,3209981195393813356548),(1925,33551454949890504450523142),(1926,140752589668557),(1927,563017029805154349),(1928,572017629976780822),(1929,1837524728295251974),(1930,1013431975908384788),(1931,314468810017979606455237853228),(1933,53332622811168),(1934,1571814550109012044),(1935,125909249728676),(1936,11732696745459514335290),(1937,139104060448961),(1938,2150158271677774314968939657306158),(1939,14899929286),(1940,30224768984008543076139012),(1942,572017632325853246),(1943,136905774579814),(1944,1008926177124515936),(1945,1153060608801571021),(1946,32039854985043494433767428),(1947,122105418783588137889505312),(1948,4058752127205888016406),(1949,122060220588179),(1950,130306893258900),(1951,118211661512887),(1952,247606143699950350403966746630),(1953,2576175536713549185944262174761013),(1954,454896551270432813),(1955,234199826416320516),(1956,14610298741271156154444),(1957,16980582583),(1958,51682885427219),(1959,572025878663061566),(1960,9076834016645281628334),(1961,188437),(1962,50512286591066231371096169223242743816),(1965,1745046),(1966,1744919),(1967,81917307691044),(1969,274854124593148583168899940393),(1970,982955827027280926587477884934),(1971,32040297760945562395926534),(1972,9408979019154983493822),(1973,2150158273491163044385383512162308),(1974,3763487110841554223108),(1976,33551602663459632861003820),(1977,6641395388264651079732),(1978,144296340871766825958790567160883267911684),(1979,37480611550193828399530053),(1981,901257829137542566309928443924),(1982,66498447197157975984832644),(1983,125909182496964),(1984,1212563),(1985,1482899),(1988,14295416979),(1989,17531416866987303042596868),(1990,299612623073587295913683378214),(1991,123315119636695131959779413),(1992,468429893160902701),(1994,9003074083391570214949),(1995,135252212596902),(1996,3173191300482848571396),(1997,127557309087889),(1998,141570757892725433503970415326413419757572),(1999,572017632124346423),(2000,309517049676330112222369390638),(2001,17614380569782094230370428678681182212),(2002,572024229798355023),(2003,1643872141999194156),(2005,3837377666631099293704),(2006,3837377684775725506565),(2007,4464575992130506661895),(2008,572025879535263803),(2009,125359091097781),(2010,123709958094993),(2011,2150079035656061487387155575750660),(2012,7010587006257308254310),(2013,68726725271643),(2015,14905541226988472623148),(2016,8523251546600273920150),(2018,16980386012),(2020,127558449938628),(2021,127008694124740),(2022,990909025943101573),(2026,69825297096763),(2028,21103644512121195802076228270145191940),(2029,243207025671061508),(2030,413796651754014567392019858821846929621004),(2031,8032106581893267862889342724923406),(2032,8032096677768601368518669711515684),(2033,3689731631706561101828),(2041,14610298722576975142956),(2042,441385202766725158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572454 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c3cac4c50f29 0xa43be85ef0de6 0x22fa2f7c009000a 0x2efc0e186790632) (w 0xa8e15188c88387 0x2844410831f0385 0xa8c1cc802d09fa 0x274453241c381a6)) (q (w 0x69c1d58efb0016 0x3682005c02d0386 0x2644404850f07c6 0x2c24f80b50202) (w 0x2e01689d3005a 0x19940e1c5570f95 0x1bce45e88bf130a 0x7c219ec0230679))) (q (q (w 0x8c46641f18046 0xcee011833a8efb 0x292a3e5c02310dd 0x8c53748318046) (w 0xc1e011830690df 0x2a2a181c0230605 0x8c17f48cd8046 0x226e011889a85ff)) (q (w 0x2cb24c2c02314cd 0x8c4cf49d38046 0xd36011834c933f 0x28ba4edc0231729) (w 0x8c5ba4a118046 0x460118010943b 0x95a424c0231091 0x8c00b42578046)))) (q (q (q (w 0x6e011801a802f 0x338a513c02315e9 0x8c5c64a2f8046 0x292e0118cee948f) (w 0x2c1a532c02319a9 0x8c6bb4a678046 0x2a2e0118d0094df 0x359a54ec023161d)) (q (w 0x8c6af4aa58046 0x29860118a609563 0x27ca564c0231951 0x8c6e849f38046) (w 0x2bd60118b4295a7 0x27a2580c0231d9d 0x8c6aa49e98046 0x2c1e0118eb29607))) (q (q (w 0x852586c0231c49 0x8c71b42158046 0x2c560118cf0961f 0x23ba011c02310c1) (w 0x2186442892d1aa6 0x30ec12481f51841 0x272401a826f0f0e 0x1f847748b6710b6)) (q (w 0xeba124c02d1322 0x1c3d687f50fce 0x1bcc4308249165b 0x1264285838701a6) (w 0x7925a1c29b0016 0x2c3508483098a 0xa6c06985ef0546 0x2400286af0052))))) (q (q (q (q (w 0x7963d888ba8017 0x3a2c3a642a3898a 0xc6464582451d26 0x127c07e82a31e12) (w 0xa6c06985ef09fa 0x120c2628009000a 0x3c42151c6af0052 0x1a4c2fe863b054e)) (q (w 0x1f9c42c87f3106a 0xebc0e58c3b0fc2 0x4010802b1916 0x30ec0fa879e8e9b) (w 0x272401a826f0f0e 0x3db43f08b6710b6 0x2c285874d1322 0xa8c24c8483098a))) (q (q (w 0xa6c06985ef10c2 0x2400286af0052 0xa4005850b165a 0x79400482a30d5e) (w 0x1427e8483098a 0x2e00486af0bde 0x2d0c0f2cf09093d 0xa414d800b005a)) (q (w 0x2435785ef000a 0xa8e6418efe8017 0x2c0d38efb1c16 0xa400280090536) (w 0x9bc7fa400b8d5e 0x1ec60168efe8e9b 0x92424f4859800a 0xa400288590202)))) (q (q (q (w 0x2400585030d5e 0x255444d88ee8493 0x141412488851272 0x22fa124c0090016) (w 0x216645988c9163a 0x1f3c44dcc550c75 0xebc3f087e90fe6 0x3bec410849f033e)) (q (w 0x92400380ff0172 0xa427e800510b2 0x2c28285030d5e 0x382c77f42498012) (w 0xb40d380051df6 0x92612486af0052 0x2f3c6ba8c6f1cd5 0x320c06c49c98d5e))) (q (q (w 0x272442c4b1d9df6 0x1d5c58e89c9834e 0x13142668c6d0f66 0x13f400282490906) (w 0x141428186af0052 0x926004800b09fe 0x17446e589c912ad 0x121c26284cd18da)) (q (w 0x13f40028249090a 0x141428186af0052 0x926004800b09fe 0x100c2a183610069) (w 0x6942e8849f056a 0x26443f087b10202 0x140c3578029000a 0x2c124800909fe)))))) (q (q (q (q (q (w 0x18ea4c8c02d0902 0xeba40cc7f31032 0x127c19088190fc2 0x1c07f80b91042) (w 0x140c35780291322 0x2400584ff0a0a 0x19e461748198492 0x18ea4c8c9551286)) (q (w 0x32e434f8369054e 0x3cdc58e869f9bee 0x372c3f5875f0fea 0x20642418537099a) (w 0x264427f8503000a 0xa400585050492 0x206600484fd0d5e 0x1fd479b869f12ad))) (q (q (w 0x13346e587eb0ba2 0x206424284870a6e 0xa427e80051322 0x13fc28285030d5e) (w 0x92600582490012 0x121424384cd1461 0x69c77d8e0b0546 0x1abc014800b0492)) (q (w 0x5dc54e400b800a 0xe1c2da85750493 0x208229bc5570cda 0x1ce40cf80b91136) (w 0x1a7e3e7802d12ae 0xfac7a487ed0ba2 0x1fd627f85050a06 0x23d44a4853712b9)))) (q (q (q (w 0x127a29bc8c7127e 0x2d9c784869f1e26 0x14dc77e86370c6a 0x1414281800b000a) (w 0x254229bc02d0012 0x14dc3fa48199812 0x120440c80050012 0x7ec5ec45378016)) (q (w 0x1e6417b81d11882 0xebc3f087e90f76 0x6423ddcf47093e 0x7ec3fac75b0f12) (w 0x1eec003885b01b2 0x102c77e86bf0d32 0x206429b80290e8e 0x13fc281800b000a))) (q (q (w 0x14de01684810012 0x642124c2490531 0x341465647bb83fe 0x257433686790616) (w 0x231c49f88f51292 0x1428285371cf6 0x14de005800909fa 0x1f6c2aa81350c75)) (q (w 0x1c016838f0fa6 0x12dc3a3413590b6 0x2429a81350b9a 0x155431d4135800a) (w 0x3be41c780b90fa6 0xa40048747096e 0x23622aac135005a 0xb3a0eec8c103ba))))) (q (q (q (q (w 0x2409a85551fb6 0x4d6002802d03ba 0x127c02780491e05 0x216c7808035059f) (w 0x1f4e1d7849e8aab 0x1e143f285551fb6 0x29cc2878809101a 0x4d41f083e30816)) (q (w 0x120401480050012 0xb444404135805a 0x226e0bc887d1126 0xb3a4e4c5370269) (w 0x1d6c3d98789085a 0x406c81dd0eae 0x10b47b342cf800e 0x2cb67ed849f1463))) (q (q (w 0x1e5c3da87370bf5 0x840158c450f22 0x17ee1678b2d0006 0x1cde08786811061) (w 0x24e446c89430cda 0x34c2fd88851182 0x2a6c07a88f8965b 0x2cb254dc8cb04ee)) (q (w 0x272424184b309a6 0x272600480050052 0x4042e889d1093d 0x1af24e8c0050012) (w 0xccc0ea82c70bba 0x1fc43f687cf104a 0x2cb677984b70c76 0x282c53982031d89)))) (q (q (q (w 0x20840cf8b2d0a12 0x274477f80b91df6 0x24784849f085a 0x12044e48537000a) (w 0x27462408c09005a 0x1be41bb860f1615 0x1eb2596c70f0692 0xfac3f787390fda)) (q (w 0x2574284850b0ba2 0x23d44a48933165a 0x144e88951118e 0x14dc005800909fa) (w 0x1a7a4e8c02d1392 0x1e143f987e50aaa 0x143c404880d1026 0x41c41e4555805a))) (q (q (w 0x35446cd812b0fcb 0x102c2aa8a73118e 0x244e883e107c6 0x14dc069800b000a) (w 0x23322aac4811392 0x1c3c3e2837b046a 0x99c3368a408f8b 0x381c49c86bd0fe7)) (q (w 0x27462e385cd1182 0x25244998b2d12b9 0x134c46388f51483 0x2cb625984fd1de6) (w 0xa9c64582210dd1 0x20d43d6863b1dfe 0x2c743f587ed034a 0x1a5426987a10ebe))))))) (q (q (q (q (q (q (w 0x2425980051f1e 0x120c25987b68f5b 0x95c5874b438012 0x4ec01d8211011a) (w 0x341469d81530532 0x1004463866d0616 0x1eb449f88f51686 0x2c0028009165a)) (q (w 0x120c262853701a6 0xb8201dc9c90aaa 0x3c24641819d1cc6 0x127c07e850b000a) (w 0x2724004803b085a 0x84634c8c0a8077 0x99c29bc66d174d 0x2304703893911de))) (q (q (w 0xee002803b0aab 0x23244e4c70d0a79 0x23aa5a1c8b3165b 0x1e247804a9b9536) (w 0x3bfc3ad885b0352 0x7220d4c00501b2 0xa641b9817f048a 0x67413b8c708f13)) (q (w 0xcd4124878911c2 0x2d0c45842499536 0xb9c0d489990492 0xb43a3840b0d7e) (w 0x142678e7b13a2 0x140c01d80d309fa 0x92600484ff0a0a 0x1e2458581e71539)))) (q (q (q (w 0x23d44ae81a70692 0x14141248029118e 0x34c00580050012 0x1dbc46542498076) (w 0x14d47ed849e8edf 0x376229ac3e1085a 0xc2c4f347898e16 0x234a585c8e113a3)) (q (w 0x1f1437c49d193a2 0x2c2c4e8870f14ce 0x174c54d866d1a0a 0xdec3298b328ba7) (w 0x1c3c33e834305f2 0x22ec45888b31192 0x43c73142f98ba6 0xc2c4e945d39196))) (q (q (w 0x19b44e88d050e46 0xc5c2e987c59f66 0x3bf43a38483098a 0xbe4284850b0d2a) (w 0x34c00484fd000a 0x926124803b0af6 0x3bec70580050545 0x1554124803b034e)) (q (w 0x1a40984249800a 0x382c39387831e06 0xa40d38efb1906 0x14069803b0492) (w 0xd446e281ca8077 0x49c0bf831500d2 0x23e40758ea1053a 0x19b4465827701ea))))) (q (q (q (q (w 0x1a600288b311d6 0x4f45f5845f1e29 0x10b424f80fd042a 0x21ac27e8ef3084a) (w 0x13140048ddb11de 0x22cc07588e909a6 0xec24284cf000a 0x220a124c00b11ea)) (q (w 0xa8e4ab87e3034e 0x1a547c787a10fd6 0x134c2e882490a16 0x1a424284871bb6) (w 0x1400488ef11ea 0x22ea034c03b0016 0x2d2c24f42499a4a 0x246ed8ef3085a))) (q (q (w 0xec2428a5709a6 0x25543878ad285f3 0x2427e82f9125a 0x3ecc3368d0514ae) (w 0xec0348485098a 0xc56008886c85f3 0xbe445d899b1191 0x1452b8485098a)) (q (w 0x1a401d800909fa 0xc2c637837685f3 0xbe4463895d0692 0xbe6034800b000a) (w 0xaec15f874f02c5 0x155613b810f0682 0x1d3e26280eb0f89 0x21b41b9820b1af9)))) (q (q (q (w 0x4e402e82ff03e2 0x58c0bc82390276 0x43c1a082bb02be 0x1d3e262874f1162) (w 0x1e843f585d10545 0x142c28480051f1e 0xa8e26986950012 0x24e413385371181)) (q (w 0x121c3a782a31c0e 0xec27e8005090a 0x2417c850500d2 0x1a414d802880d3) (w 0x2401d82f90a0a 0x68c01a403b800a 0x1cf43cd87df00d3 0x3f6c035849f0e7e))) (q (q (w 0xa6e42d81c9039e 0x1ac24f80690399 0x1d7406c8007016a 0x1e2c3ef87330e86) (w 0xd8c14d81910f06 0x150c35f816505e6 0x143a384030816 0x206400484ff0a06)) (q (w 0xec2678c0f0016 0x6a2034ce7b005a 0x6943d8429b9332 0x251217cc821056a) (w 0xd7c35f474f89fe 0x1d3c201840b0a86 0xb40348f0905f2 0x242678e7b1032)))))) (q (q (q (q (q (w 0x1a601d800b000a 0x1e6c0c881a30391 0x1e1465c86bf05e6 0x3bcc404880f0816) (w 0x1400481350a1e 0x120c0168c0f00d2 0x1fd406c42f98076 0x7223a7c00710b6)) (q (w 0x1e343d287bb048e 0x127c31d85d50b0a 0x3eec05a80b91e1e 0xbe40d483e3096e) (w 0x1a40028009026a 0xec241802d181e 0x24241802d0a6a 0x10b47794135800a))) (q (q (w 0x147a382f9893e 0x134c00484b300d2 0x40c40e87608a6b 0x1ffc216849f0bab) (w 0xc6458247049a 0x12cc26982cf0a6a 0xec0028009026a 0x1fcc600413580d2)) (q (w 0x4d44608e071272 0x4d6069800b000a 0x20343f682cb0a1d 0x3bec0cf81df0f3e) (w 0x10b43a78eff0172 0x3bca0efcf09093e 0xbcc52e86bf0816 0xa6c607806903be)))) (q (q (q (w 0xb4784849f085a 0xec09a80050906 0x3c2417c41df8012 0x12cc09a8069000a) (w 0xb2e0ef84d30012 0xbac3598d930f3d 0x5a43bf8cb88a6b 0x14d43d383670d32)) (q (w 0x127c155c2ab055a 0x94c0d387ff085a 0x322c6418247049a 0x240ef84d30596) (w 0x4d609a80690076 0x65c7868deb1ef9 0xb9c150870b032a 0x3004133866d098a))) (q (q (w 0x24e449689551812 0x1409a88c11c0e 0x34c005800909fa 0x35040e4413580d2) (w 0xc8c7df825305e6 0x3c0c5d1806b0652 0x127c31d85850b02 0xb3c0d48f470172)) (q (w 0x3bf42fd850b0fd6 0x1e3400285090d2a 0x2409a8f8f0e8a 0x9343ff41a98076) (w 0x120c0d48c8b048e 0x142c28480690e8e 0x4d434a8efd0012 0xd7464540698076))))) (q (q (q (q (w 0x17240ee8c011746 0xec005800500d2 0x17243d64069826a 0x27fc74386e90906) (w 0x142c34a8069064e 0xec0028009026a 0x1acc143863a80d3 0x68c3d28228826b)) (q (w 0x26cc05e81350b1e 0x3bcc2168433093e 0x4d617982eb0ba2 0x6a612382530ed1) (w 0x6460e48da90321 0xd940c882230ec5 0x6463d386990352 0x7120eec16906d5))) (q (q (w 0x6460c885890c6a 0xcdc3e387d5071d 0x7540e8824d06ca 0x127c4d980bd0322) (w 0x1744779842d0866 0x376c2438005026a 0x12142698a570012 0x175209ac03b00d2)) (q (w 0x73c24f8247049a 0xc01780251a9e 0x134c24385d114ae 0xec0348ddb090a) (w 0x28da0c8c009000a 0x121c0c881350a16 0x121426980091bb6 0x19b46a3413580d2)))) (q (q (q (w 0x381c49c8c0104ce 0x2c00281351182 0x64619287a2826b 0x3fc00285d11fc5) (w 0xa8c779842d093e 0x134c52b8ddb090e 0x4d40048069090a 0x93412982aa838b)) (q (w 0x940e781cb048e 0x127c12781c5005e 0xa8c779842d0866 0x134c52b8ddb090e) (w 0x1a401d8135090a 0xd5c67c41358012 0x208c04b8e27063e 0xa840ca819703e2))) (q (q (w 0x3ac0a7813b0272 0x3004133866d05ce 0x17244608e071272 0x131409a88850b9a) (w 0x13f40028069090a 0x1bc2034c00b0012 0xa6c24f8949074e 0x1214241802d1e12)) (q (w 0x257449f8029000a 0x2401d85ef0a0a 0x24fa04bc0690016 0x255a09ac95d0fa2) (w 0x4d458e84870ba2 0x25c2668dcb0ebe 0x17bc281850509fe 0xec034802912a2)))))))) (q (q (q (q (q (q (q (w 0x2e00280090016 0x271a014cf9105ed 0x176c01dc7211c22 0x1a6401486bf0ac6) (w 0x127c7b385530c76 0x36400380b50172 0x3d241f587590f86 0x13fc73d838b0712)) (q (w 0x2c00480050a06 0x25e3908e1080d3 0x127c216803b1ecd 0x158c2ed885b1e8e) (w 0x297435d86bf0d32 0xe2c6df80050012 0xa201dc00b0906 0x2e477f41358d32))) (q (q (w 0x158c2ad885b0c76 0x1ada0e2c4b71f76 0x157c2b187c1026a 0x3f6c06c885b0eba) (w 0x3bcc216849f016a 0x24002803b038a 0x120c1c58dbf00d2 0x2e431d40698016)) (q (w 0x1d7c2ad80d9026b 0x1a434a8f8f14e6 0x1400484830716 0x23a2034c4850016) (w 0x3bca0e8c8bb1f66 0x7647aa41d58966 0x1dec3d7807d02d6 0x1d642ae874b0f56)))) (q (q (q (w 0x216c0e687570eb6 0x3f6c027804901b2 0x10a421a849f016a 0x77e2ed81d5085a) (w 0x1db43cd87c90661 0x87462287910f26 0x3eb464186390aa6 0x4010802b056e)) (q (w 0x1ac42ed81df0006 0x134c00484b31522 0x1204002800b099e 0x2d417c400380d2) (w 0x2410ec4b303bf 0x8a603484cf09a6 0x3f7402780490399 0xbdc0b5849f03b2))) (q (q (w 0x10b4214843500fa 0x1d2c3d587c10ef6 0x1d6c3ae87590f66 0x8a406c8eff0eae) (w 0x1ad4611856b0306 0x134c00484b30006 0x1204002800b099e 0x88c5d1400380d2)) (q (w 0x1a5460981c9044e 0x18ec2a98f668453 0x1c05a80b9093e 0x154c62242878d2a) (w 0x4010802b1f5a 0x1d7c143829b81b2 0xc2858f8f0f32 0x2c26980090966))))) (q (q (q (q (w 0x1e8a001c069000a 0x176c31d8273012e 0x25e2a985670d62 0x300a143c6b117a5) (w 0x1c8c6ec42a38e66 0xc2c1bb42ab9166 0xaac3b78723066a 0x133c0e8800909fa)) (q (w 0x142ac8069098a 0x158c04b42ab8016 0x2f4014849f0d72 0xb2e2a9863b04e6) (w 0x28e41108fb10f45 0x157c11481b10392 0x2f4143863b0d72 0x1c1658f67093e))) (q (q (w 0xb2e3f588350d2a 0x18ec35c82c904e9 0x1ce442d855f0ac6 0x3e3c3cc87c30596) (w 0xe2c155850b0d2a 0x12cc2698003090e 0x2c002800900d2 0xa640bf8c348007)) (q (w 0x230447780eb0616 0x2c002800300d3 0x8ac1fc806a8007 0x1c0d18b7b039a) (w 0xbcc06c82830f4a 0xec3a087591972 0xfac3f58c0f0716 0x133c73d8a571e92)))) (q (q (q (w 0x14004850309fe 0x1b6a13ac00b1b7e 0x1ccc65c842d0342 0x3bfc3ab875d0f66) (w 0x2f4c53941a181b2 0x68405c81df0d2a 0xec1c582f3038a 0x242428483181e)) (q (w 0x9d40058dbf000a 0x7160758bb88077 0x27ec30085b912dd 0x71445888c9117e) (w 0x32e40e2c1c9033a 0x1e7c0358f6483bf 0x1d0c0e2824704a6 0xb9c17582f303be))) (q (q (w 0x15642b386350d72 0x1e24470406b8716 0x3ee440a88c8838b 0x6a41b2831f038a) (w 0x157c31d86990d66 0xa1c4c5806b0306 0x127c12480fd017a 0x1c0ea842d0866)) (q (w 0x2427e80050166 0xec26282751b7e 0x6a2035c00b0006 0x30f43cf41a99bba) (w 0x91c0d482eb0d66 0x3eac0e6855f0ac6 0x26cc027804910b6 0x1ac779842d093e)))))) (q (q (q (q (q (w 0x2c6df80050716 0xc01d84b304ea 0x15742b2406b8012 0xa6a0d4c553012e) (w 0x1d920e2c7590f26 0x3bfc08180210142 0x30dc1b340a190b6 0x2a44129855d02d2)) (q (w 0x1240ec82eb039a 0x60c77f81a1009e 0x127c4c580a10056 0x1dec3d0842d0866) (w 0x1ac243821d038a 0x9d40058dbf000a 0x24001803b0966 0x1fac04b8f6680d7))) (q (q (w 0x3e8435c4097800e 0x25c24f80bd050e 0x171204bc6950452 0x1ba413980bd0b22) (w 0x60c2af8fbf0c76 0x142c3f58695012e 0x24259800b1b7e 0x6a47b34097800e)) (q (w 0x121c05a80b9093e 0x142c3f58007012e 0xec259800b1b7e 0x25e001800900d6) (w 0x18ec35c82eb0f39 0x1cbc42d855f0ac6 0x25c0e284870716 0x1ac28586950fde)))) (q (q (q (w 0x14004803b0966 0xe001800b1b7e 0x30d4600817f1681 0x2c00280031182) (w 0xb1c35e40038d5e 0x1f3c34f83330ab6 0x3d9c78984b70a12 0x3bec410819f034e)) (q (w 0x120c2428dbf000e 0x24216800b0006 0x60c7f981cc80d7 0x216c026826f056a) (w 0x3bfc3ac8b67034a 0x3c2424f806b01b2 0x1424284830716 0x3bca035c00b0006))) (q (q (w 0x69c51840979d8a 0x1c07f8efb093e 0x12cc00580031b7e 0x2e447ef40a18012) (w 0x156c2ed82870422 0x1f420641038e5e 0x1d2435c820105ee 0x18d439787bd0f52)) (q (w 0x127c0b581030ace 0x10b421484350866 0x216c397877b0f42 0x133c0018dbf0012) (w 0xe2c03580a1000a 0x18dc35c41038016 0x5ac7ce821f055e 0xa42148435033e))))) (q (q (q (q (w 0x1ef43d0879f00fa 0x2439787490ef6 0x28400284cf1b7e 0x158c0c1838b00d6) (w 0x2c081855f0422 0x10b404b40298006 0x4040d2849f056a 0x36fc08181830052)) (q (w 0x12cc267800b0006 0x2772014c00900d6 0xc6df8009012e 0x5ac051407d8016) (w 0x1e8c610877f012f 0x1ddc04b82548147 0x2ec3b8876b0f56 0x127c15680a305a6))) (q (q (w 0x1f42168429086a 0x9c15b8c83033e 0x18e42a98eff0042 0x216c35885db0d6a) (w 0x133c002856b0ad2 0x1ac05080090966 0x2c0018029090e 0x127c6398756804f)) (q (w 0x9c0158f0901b2 0x12cc0508029090e 0x36fc002800900d6 0x3f82013c00b0006) (w 0x176c10880299722 0xa2035c72f0ab6 0x1a401340298e5e 0xec013c00b000a)))) (q (q (q (w 0x158c42d806a8077 0xbac179802880d3 0x216c2b386350d72 0x67c192822c8053) (w 0x1e7c65c84350866 0x1ae39787350f42 0x1ac080881705f1 0xa40c1855f0422)) (q (w 0xc6df838b00d2 0x12cc26780270016 0xa601d80a10012 0x1de43b68ca50f35) (w 0x127c156836702d2 0x91c129807d085a 0x154c77f82b71906 0x142b4885b0c72))) (q (q (w 0x2425984cf004e 0xc01484870142 0x1ad400585db0d62 0x9bc0d040698076) (w 0x176c034802b0aba 0x12cc0138dbf000a 0x121c01d80a10012 0xe00580030052)) (q (w 0x308c17582f30341 0xa424380031522 0x2401d84b30142 0x9c0058dbf000a) (w 0x24b42348f148007 0x32646048481099e 0x2c00484fd0006 0xc643828c7c8007))))))) (q (q (q (q (q (q (w 0xcd47758bf3059a 0x13f4282809f0b9e 0x3a2416640278b9e 0x73a014c5cf08de) (w 0x2c8410284511b56 0x1c8404781831b6a 0x1b7c34e8b7b0346 0x1fdc2a9816b0c76)) (q (w 0x3d9c3a087550f02 0x14243f783eb0f66 0x127c21680270052 0x121406980b9016a) (w 0x2427e8005000e 0xe241c580030ab2 0xc3414c40278016 0xb3442d876f02fe))) (q (q (w 0x14147a48eeb0e5e 0x3a245fe402989fa 0xee0148eeb1ee6 0x3a2446f810f1821) (w 0x19a439b4069862e 0x21ac47a88cb11da 0x1cbc7d780691166 0xec284850b0fde)) (q (w 0xe2c1c480270052 0xc00580050012 0x9e241848501a6 0x1c07f8adb0fa5) (w 0xd410f87a28053 0x127c13782b50306 0x2d9c0d2885b1f5e 0x1f8c014872f0202)))) (q (q (q (w 0x140c27f8f490fd6 0xddc1cc8c648053 0x2164463403b8616 0x142442e803b00d3) (w 0x69c18f842d1ece 0x3fc77d8821093e 0x3e3201dc4fd000e 0x2f1c0d3874d1e42)) (q (w 0x340c424406b8aa6 0xe6403ec30d0cd2 0x1ac42e80691482 0x1f24047c55909fa) (w 0x1e6c3e3808e812f 0x60c2168035043e 0x3ebc24f826f056a 0x4045b381a510b6))) (q (q (w 0xec04b87e30e5e 0x120c1c4838b0052 0x1400180270016 0xcb478b40358012) (w 0x216c13782b50306 0x1cbc0808b67034a 0xd4284850b0fde 0xe2c1c480290076)) (q (w 0x1400480270906 0xb32013c0030016 0x13f42828eeb05ba 0x354441e4035898a) (w 0x24cc087890a8077 0xfc5f1408f91be 0x32dc46981bf1c52 0x231a047c08f1d12))))) (q (q (q (q (w 0x23c04bc8bb1c7a 0x23c2e988b2811f 0x13f400280350ab2 0xc00585590012) (w 0x2f3a01ac027098a 0x1f3c03580691f66 0x1428185051b96 0x1314001855909fa)) (q (w 0x2c01a8009004e 0x221c7d68ada806b 0x2c2a98cdd1f5e 0x41c086803a80d3) (w 0xc2ac89331216 0xd40058027098a 0x156400281d08077 0xd40058027098a))) (q (q (w 0x2c2ac803b196e 0x1404b8027098a 0x9c262800309fa 0x9a01dc009006a) (w 0x23a400188f517ee 0x18ea013c0350076 0x27647b38553183e 0x3f6c3d8849f0172)) (q (w 0x1c06c40358fd6 0xe247a48759006a 0x1424284830716 0x141428180030016) (w 0xd6013800909fe 0xd426289e10501 0xc27e80051dd6 0xa201ac0090a0a)))) (q (q (q (w 0x24241838b0712 0xa201dc0350016 0xd400580090716 0x308a035c03b099a) (w 0x121c01482b71852 0x13343f5882900d6 0x140c27f80350076 0xa6001800b0012)) (q (w 0xd600180051dd5 0x3a8a01dc7031325 0x2384035c277021e 0x4400d8842811f) (w 0x27f45978b0d012f 0xa7c0bb8a1c813f 0x13b404f8277053a 0x23c381803b09ba))) (q (q (w 0x13f400286690492 0x34c01485590012 0x3dcc01a800b090a 0xd60148003000a) (w 0xfca047c9ef11a5 0xc24280d31186 0x121406983f3011e 0x71204fc0030052)) (q (w 0x1cc03c886d0166 0x27c458810f0252 0xd4284850b0fde 0x121424180d30712) (w 0xd600580050012 0x1446380eb07e5 0x3f14047409f8006 0x27c01a84c50052)))))) (q (q (q (q (q (w 0x22ec26b85de806b 0x1404f8035011f 0xa477940358052 0x10b400584830712) (w 0x6c41e409f8012 0x115458680110143 0x27c2588dff08be 0xa4001893312ba)) (q (w 0x1214241838b03ca 0x1e5401a800b000a 0x267a04fc0290006 0x24ac051c701197e) (w 0xd400484fd00d2 0x1445d8879013e 0x3bfa059c029126a 0x2ee0d38faf1df6))) (q (q (w 0x24ac33c860d1859 0x32f427c8f310176 0x24d405984b11176 0xa400484fd000a) (w 0xe2c242809f006a 0x2112059c00b0906 0x2ee008801b002e 0x2ce0598855013d)) (q (w 0x24d443c84fd0145 0xa47e288bb1256 0x13142598069000a 0x2401a809f0166) (w 0xe247b5881680d3 0x142c284800b0716 0x1a419388210012 0x316a04fc035004e)))) (q (q (q (w 0x28043db8f090056 0x208404f8483090e 0x142428583271d0e 0x9c014803500d2) (w 0xc00580050012 0x26445e3828c804f 0x1724005800909fa 0x9c4a880051182)) (q (w 0x3a7446c40298006 0x1214069886100d6 0x19a42e485cd0ab2 0xa4282892d17ee) (w 0xc01388c112a2 0xe00480050016 0xc42f870d15a5 0x261348b66800b))) (q (q (w 0x2262002c4fd0009 0x3b2a002c0050006 0xc457400b8012 0xc52002c005004f) (w 0x20b2014c01b002e 0x2c3401ac0110036 0xc4c1a4837680d3 0xd5c6f2406b8e0a)) (q (w 0x7c2051ca11013f 0x185c73b40b386ae 0x1a8436a86d70c7a 0x40461d41038a96) (w 0xc9441083690e5e 0x303c5b987a282d7 0x18dc5aa85728343 0x6820d1c6bb0bae))))) (q (q (q (q (w 0x22b444b816b82d6 0x3d243f589a1005a 0x140c00184030a72 0x686241848509fe) (w 0x41c0868bf11059 0x217c4258a09160e 0xc0d0854302ca 0x686002848501a6)) (q (w 0x1e1c0d2c563031d 0x18dc7a4828f1dbe 0xbc435f86bb0816 0x1afa0d4c8ad112a) (w 0x22c446f81bf85e2 0x1afc1af8972838b 0x6840d441cd9dfa 0x1214241802d0006))) (q (q (w 0x102c0e641a1800a 0x18dc14741a98906 0xc0d088ae839b 0x74600188968343) (w 0xa140eac42d03c9 0x7662428483005a 0x14c39983250569 0x77e06c8eff0eae)) (q (w 0x156c2c287a50fe1 0x208477d863b064a 0x3c2424f81df0172 0x3bcc25b8fbb1e1e) (w 0x303c0e881d903bf 0xb414281a1000a 0xc45684850906 0x202c407816a83b3)))) (q (q (q (w 0xb4784850f0352 0x5ae24183e307c2 0x76414288ad112e 0x12140d080050006) (w 0x4400b80a08353 0xa3c2b18f408143 0x9a40df82f11dbe 0x120c24280d50012)) (q (w 0x7640ea81de83b3 0xb40d0800303a2 0x1460784850906 0x7140df816a83ab) (w 0x12140d081d50816 0x5ae00281a90906 0xa3c7a081f506c9 0x7162c281ae8353))) (q (q (w 0x126415882b3064a 0xba417787a283ab 0xc0b588ac83bf 0xc4d088ae82d7) (w 0x73435d416b82d6 0xbc4102c5630403 0x229210ec895037e 0x5fc2c485730b6a)) (q (w 0x3bcc147842d0866 0x1aec52e86370c6a 0x6fc17885d70816 0x8741c388951146) (w 0x140d0848302d6 0x5ae00188ad0006 0x127c0ea83211d75 0x3c2400380b91042))))))))) (q (q (q (q (q (q (q (q (w 0x2cbc034400781b2 0xec26e84ed13fa 0xa7a01dc8a10e06 0x379a034c17b02ee) (w 0xd5c37c40b986ae 0x19e41ab8f0481b3 0x1e4c00580068343 0x3d243f583eb0eb2)) (q (w 0x228a003c4ff0a06 0x1abc00180070712 0x7442428483005a 0x13f43c7800502d6) (w 0x16241838702d6 0x5ac27e80030075 0x25b2002c027000a 0x10043a840079412))) (q (q (w 0x4f40038047002e 0x111c08780d3054a 0xd540af81630dfa 0x19f435084fd021e) (w 0x30cc002400789fe 0xc45784fd02d6 0x1c040518c8e800b 0x11e65e88ac8077)) (q (w 0x1426784c50006 0x7c41ab8b588147 0x3bcc269804682d7 0x1425984c50006) (w 0x1e441640478146 0x7462a38129161a 0x3c3400b80111059 0x85409c813d0e16)))) (q (q (q (w 0x131427e800310be 0x10b424f80fd084a 0x11c00180eb1142 0x2282023c0a3000a) (w 0xc44a40a38006 0xc1c0814047808e 0x3a442741038e06 0x133c45041d581be)) (q (w 0x2fa10ec0050006 0xbc3978821026e 0x9a40058293090e 0x29a05fc7750012) (w 0x29e49984fd0e02 0x24843808b6111ad 0x4de46f86a108d6 0x4dc00180071159))) (q (q (w 0x13343f780bf1d96 0x87425985031b96 0x13f400284c5008e 0x154c1748ee4800f) (w 0x2d8413688d70522 0x11ac1c587010e5e 0x8a646f86a1090e 0x53c041813b03e1)) (q (w 0x8a2116c30702a6 0x232c00384c509fa 0x2fc10e88df00d6 0x140c6e584cd0fde) (w 0x4dc02380050966 0x2fc10e84c509fa 0x140c6e584cd0fde 0x1e00284b3008e))))) (q (q (q (q (w 0x8740038c331159 0x29c003c00309fa 0x3b2c243406b843a 0x3bcc28784091026) (w 0x2fc40040a78966 0x12cc053894f100e 0x874003806b0012 0x63a003c047000a)) (q (w 0x2bd444c40478f06 0x13f46b0406b90be 0x160038005098a 0x7c2003c1c50c75) (w 0x9a053c3510696 0x19145a64005800a 0x4de74c8484817f 0x71638085e90ef9))) (q (q (w 0x27210ec0df0255 0x57c4ea84450466 0x20b409c870d132a 0x49c504807300f2) (w 0x121406988990692 0x263431e86188453 0x1c141898ee706f2 0x8a426284cf115a)) (q (w 0x226424e80fd0692 0x18ea114c0050006 0x8ce39c855f096a 0x281c243802f1fc6) (w 0x17cc4c54247937a 0x149c2978bea8493 0x91e134824684ab 0xa4c1488e6f0465)))) (q (q (q (w 0x1ff42294233890e 0x5947658403084e 0x121429d8483026e 0x127424d80510a7e) (w 0x22b465e8894826f 0x4dc2628003099e 0x1b62139c229000a 0xc45642759e7a)) (q (w 0x141148137099e 0x2dec13e8ca68503 0x17cc30488a503e2 0x228c1a68b0305c6) (w 0x217c3808bc1038a 0x127407e88970cfa 0x7160018137098a 0x1cbc42581651545))) (q (q (w 0x91c06980d71412 0x3f400181c501fe 0x126c24e8051099e 0x14114813704e6) (w 0x4e410a41378502 0x8a634b84b8838b 0x21b2123cb4b0939 0x91c44a42738272)) (q (w 0x3dd2123c0050006 0x1acc265863b0abe 0x1214243849b005e 0x3f8a140c9bd0522) (w 0x9b401786b90ac6 0xa4414a84870c6e 0x7d405281dc8507 0x10c47a0806d03fa)))))) (q (q (q (q (q (w 0x1cb43d08c7f084e 0x3bdc13481d9051e 0x1cac397873f0ef2 0xbc414180b501ae) (w 0x7761778f4483b3 0x7f67a082e90f45 0x40a051c1370145 0x5a081c4f10172)) (q (w 0x82c04e815309de 0x4f41bc81f104ae 0x1be422382ff0276 0xd2423d80b902be) (w 0x217c44c870f0a42 0x14001849d01fa 0x11ba12bc0a301a6 0x225a141c89707a6))) (q (q (w 0x1ae051800300d6 0x1403582690501 0x1ae12b8247026e 0x3ca2140c0030505) (w 0x121c01781fb0466 0x3fc4de8291090a 0xa041348009093a 0x14001825700d6)) (q (w 0x1ae0518247026e 0x762052c0a502d1 0x40a0b4c0510006 0x217c45687030a42) (w 0x126c0b480fd0006 0x28c0358005093a 0xd2002c137048e 0x5c04b4035802e)))) (q (q (q (w 0x25e19c81f080d7 0x3642002c005004d 0x9e0958d511b36 0x1a051c223035d) (w 0xac415986e3065a 0x40e08381c4800f 0x9a04bc33f012d 0x363441640278006)) (q (w 0xc01380e101de 0x6bc3cc8cb0804f 0x5a62788102826f 0x10bc2c38227026d) (w 0xc19386ef1cf2 0x1424e849b00a2 0x7160fa836a826f 0x17f20ecc0190205))) (q (q (w 0x154c44342338456 0xc0138894848f 0x13f42628dee804f 0xa0638b8ba884af) (w 0x74610a813d03a1 0x120c06984c50206 0x225c450810f090e 0x141427e800310be)) (q (w 0x1c8c5304103800a 0x29c53d81f0842b 0x142c2848f768507 0x692143c0050a0a) (w 0x1ae414a81ff005e 0xc1c13a41a585e2 0x195c1628351014e 0x7c20ffc64f0c82))))) (q (q (q (q (w 0x4ec09c882d1afe 0xaec0b1815f00ba 0x22645c1834105fe 0x217c2628481034a) (w 0x28da0d2c897021e 0xa2406b863b0ab6 0x6945058a73090a 0x1a5477e8f8f0f1a)) (q (w 0x142c28484fd004e 0x69600180050206 0x34c278816903a1 0x6944568287090a) (w 0x217c44b88a1021e 0xc27e85050206 0x1cbc3d04103800a 0x121c24180d501ae))) (q (q (w 0x2cdc06f882c82d3 0x3f444b8e850256 0x40e0818003093a 0x1f9c31d8585075d) (w 0xacc15887970dc6 0x1e2858499000e 0x296c11280a506d1 0xbbc0fe40a5864e)) (q (w 0x2940d782470352 0x1dec39e879100da 0x1cac39a84050822 0x35c3db872f0e4e) (w 0xc9c099848702d2 0x3d0c396406d84d2 0x142c284806d050e 0x24003849f01fe)))) (q (q (q (w 0x9c001800504d2 0x3d0c768406d8206 0x325a052c2690d2a 0x1ce4397879f065a) (w 0x6967ea802f03f6 0x5a668d842f02d1 0xa4c14884090349 0x2bda0d2c269090e)) (q (w 0x6a64b08a0b0656 0xe3c1f5855310d1 0x14ec21384031dc2 0x3fc05288ac835f) (w 0x1c44c849f1c7a 0x2413484c500da 0x142c27e80270206 0xc00285051142))) (q (q (w 0x3e3c49788ac800f 0x228400384850016 0x1400184fd0a0a 0x20b2003c103004e) (w 0x53c09c8e390066 0x12040b488ad0626 0x2426281a501a6 0x127407f80fd0936)) (q (w 0x1400381371132 0x1b60018103004e 0x2ca40198f3d1ef9 0x2824791871b09e2) (w 0x6bc45040338626 0x1fa40d488ad0066 0x35c005872f0fba 0x1b4241848501a6))))))) (q (q (q (q (q (q (w 0x127444c80fd01fe 0xc003849b026e 0x9c002800904d2 0x2a2c1bc40058206) (w 0xc4538004800f 0x117c1ca83d68007 0x2610182a2800b 0x133c55a400b8456)) (q (w 0xce389816e804f 0x1b6083810d120d 0x2f22052c6050b31 0xa72081c1f114d2) (w 0x9ec072813903a6 0x4de305862e81cb 0x1be20b4c52712d5 0x1c5c6ae416f8a4e))) (q (q (w 0x6a60838842834b 0x121a0d7c0531ed9 0x41c43641d18716 0x7f62ed8f1683a7) (w 0x89626f84ef0035 0x21b2123c3131165 0x2322063ca15018e 0x1c24343427599da)) (q (w 0xe4c2b942878ce2 0x14bc0b442898bc6 0x1374276802882d3 0xa6e1348e5c851b) (w 0x1f92155c50b19d9 0x17cc2cd42b7821a 0xb3601784868597 0xb3e31e86490ae9)))) (q (q (q (w 0x20fa0d4c10d0351 0x6ba169c10d020e 0x127c24e82b3085a 0xb765898380835f) (w 0x97217cc19d0565 0x3e9c2ee431785ce 0xcd61a78a7a8663 0xb1219bc9530a75)) (q (w 0xea479a433986a2 0xe9c165434d8756 0xa4c1668fe28597 0x63e528818e86a3) (w 0x25aa1bccb291261 0x7c21c7cb2f0a2a 0x3ccc0b443998bd2 0xea63508b610c02))) (q (q (w 0x24c20c8c3210321 0xde41c743ab87ce 0x7c21bcc9310756 0x195c13e838f814a) (w 0xeae34080a7058a 0x12121e9c13902a1 0x4040e887391b96 0x1aa0e8cee301fe)) (q (w 0x1b521f3c5270a5e 0x6147ec43f3860e 0x49c12286ec880b 0x1b5c2eb88fc881b) (w 0x10c617388fe8823 0x10ce2a981870acd 0x14bc51544358bae 0x114e26e803488a3))))) (q (q (q (q (w 0xaf615e8a491ea1 0x238a235c34314dd 0x166a237c29513e2 0x17a419e447b8c06) (w 0x12de5a681f0896b 0x22ea25cc1b50755 0x12d44d544d793d6 0x180c314450f85c6)) (q (w 0x1b2c29ac96b19ce 0x40424e455f89ca 0xc4c44589d28b0b 0x1716001858f9d3e) (w 0x6dc13f8b37120d 0x173e34082bb057e 0x3b2c7b683e1192d 0x8bc2cd45d181ae))) (q (q (w 0x171638c85c48ba7 0x18aa2c7c7190b1d 0x2a9430082e3096a 0x17560398906896b) (w 0x17be1cd81970ae9 0x1fa22fdc0610b39 0x183624283371d96 0x2a2c1c98e711629)) (q (w 0x18662b8856f0d46 0x1a7e45085ab1251 0x21f4358c6651531 0x5dc0be885f0b56) (w 0x163c4e986b38b46 0x18622c7c3130b8a 0x19945a98c770c9e 0x3bc44a045c58bc2)))) (q (q (q (w 0x139427c80348c33 0x1af63078f688d6b 0x1b2e45e85ab1129 0x1b6e04b81090f95) (w 0x293a2c7c7190b1d 0x27145a984c50c9e 0x12d2371c6650bc2 0xcf435e44b58b72)) (q (w 0x12da188c9db0622 0xcf634082c5036a 0x2144b5845916e1 0x53c0a9813d0272) (w 0x12de2df85c488b3 0x1a2e2c4691339 0x37ec46046bd8676 0x1c8663b8a8a8e27))) (q (q (w 0x18ac351860317d5 0x83c103841b16a6 0x155c2b88ec70ade 0x23ac47686650bc2) (w 0x106e2d185ab0b52 0x226223dc3b308f5 0x3a7c47980030836 0xe4c51f441b8b1e)) (q (w 0xc2d588988e57 0x1cb62c78e9f11e6 0x2fac30284570c51 0x2d4c63b86a303e2) (w 0x174a397c5e110d6 0x1814314862b078e 0x15bc1c9872f1422 0x16a4476855710ea)))))) (q (q (q (q (q (w 0x178433485a310d6 0xc39688eb1132 0x106c74f858f11e6 0x14426a8d0c8837) (w 0x287c24e84c5099a 0xe1c18d848317aa 0x23b42ab856f1d8e 0xc2d188ef0b52)) (q (w 0x17843328e9f11e6 0x14142c7872d11d6 0x1abc20d8c6f0fb2 0x2e5a26ac58f1132) (w 0x5c450f86470d26 0x1414243831901a6 0x1abc20d8c6f0fb2 0x155c2f0856f070e))) (q (q (w 0x16ac47585a911da 0x163c47980030b46 0x226426a86691d3e 0xecc517441b8b1e) (w 0x222c35186c312d6 0x1b5c272853489ab 0x1a9427286d48a6b 0x181430181f112d6)) (q (w 0x13522c7c9ed1116 0x25456544d58c8e 0x99403d83d9074a 0x18c423d83b3045e) (w 0x1b542728ce712d6 0x11fc2f4858f09aa 0x27b429a89ed06b6 0x2fba132cdb10836)))) (q (q (q (w 0xcf21d2c6010c06 0x174450f433d814e 0x14142c28327090a 0x9921eccee301fe) (w 0x43c25c42658b72 0x12e644583070636 0x237226ac25b15f5 0x61c25cc4b9146a)) (q (w 0xb9c2dc8db1118a 0x14d46d8893c8a6b 0x1454008426584ca 0x43c05385ce8a6b) (w 0x25aa2c7c7111116 0x53c0a9813d0116 0x2f7a2e7ccd30117 0x82c42b815302ca))) (q (q (w 0x115c301862d04c2 0x106c28285e90b9e 0x3a6c2ce420b8b72 0x3b7452a83bb036e) (w 0x1a042c7820b01d2 0x1c5c498870112b6 0x1752105c7110b72 0x53c093813900f2)) (q (w 0x13142c7c9bd01a6 0x237424e83d901fa 0x61c4a6857b0416 0x24c4380895b0a0a) (w 0x106c462893d0e2e 0x12e2105c2650e22 0x24f40c3820b05ce 0x16e41328711118a))))) (q (q (q (q (w 0x99638083a88417 0x190c31f81410985 0x12e63018df08753 0x17a40f8814106b1) (w 0x27b42af896b0dae 0x197444586450c7e 0x18f43208cbb0972 0x34c56c41418b72)) (q (w 0x13144f689bd12d6 0x50446e837907b2 0x61c20d894d0af6 0x197425c895b139a) (w 0x5062dc863d0c82 0x2941acc22f0c55 0x50436683070c0a 0x222c320863d0b72))) (q (q (w 0x2db476e41418cba 0x222c087833d0116 0x190425c86450c7e 0x3f42c7408b8c7a) (w 0x24c404588dd1dc6 0x50438b86c50d8e 0x24f40c3826512b6 0x16e4105865d139a)) (q (w 0x191c21a86d28117 0x25044a585a70d0e 0x169c21941418cba 0x197451281408417) (w 0x50604585c30e22 0x19740a08e171191 0x9962d38c4c8283 0x235a19ec32706d9)))) (q (q (q (w 0x61c132894307b2 0x24dc71588d487b3 0x1b542eb84c507b2 0x106c388865d0da6) (w 0xf64323868687b3 0x24aa1ecc7110cba 0x175c105865d0066 0x1f5c388865d0da6)) (q (w 0xf6434386470daa 0x19740458f4b0b86 0xa2019c1410e22 0x38ac20d43d988ae) (w 0x22fc26b8f4b1162 0xce04581410066 0xc1c18d86091605 0x10ce30586288283))) (q (q (w 0x8ec1ac443588ae 0x289451a88e086b3 0x157e17381870cba 0x19742af8a251281) (w 0x28d446b455f8b86 0x10d4035458f830e 0x175c36884f909ca 0x61c433830704ca)) (q (w 0x1a1c323858f067a 0x106c17387110cba 0xcf446a44358b86 0x157c20d8435126e) (w 0x10d6019808b1e96 0x213403d846d09a9 0x106c1838e1902ca 0x157e458886305ce)))))))) (q (q (q (q (q (q (w 0x22ec4dd8b2f0519 0x3d2c34588c90abe 0xce3888033086a 0x1c044f681691861) (w 0xcc44581410066 0x506019895b0e02 0xba47d1826d0525 0x61c2b4838b05de)) (q (w 0x3f6a21ac5a70aa6 0x14421a455f9892 0x61c14a841b143e 0x127221ac505093a) (w 0x141421a80d70abe 0x253438b8931086b 0x10d22afc5530b4e 0xde42a985a7129a))) (q (q (w 0x231415281410abe 0x22c0198947127a 0x35c0ee8eb88283 0x9a40d38e0b137a) (w 0x251c0c3814111ba 0xcc4a688c5127a 0x18ca019c41b0116 0x83c2b8408b840e)) (q (w 0x191c3248b531d8e 0x16f438885e10cca 0x7760198dc10283 0x339c763808b0ae1) (w 0x1b5c36984e50c9e 0x22e2df85e10cca 0x81e76382070ae1 0x1394673843312d5)))) (q (q (q (w 0x3b1c3278d5d09f2 0x1994045831b060e 0xcc2df888b0bc2 0x139436c408b83ba) (w 0x29c17244338d46 0x9840a3865703e2 0x2bc055820704b6 0x59442b809500f6)) (q (w 0x1b0427c853f12d6 0x24c42df888b098a 0x17842198ce70e2e 0x2a7c2b740af8cca) (w 0x2bc36c864f028f 0x2be2df85e10cca 0x56c316813d19cd 0xb1411782390476))) (q (q (w 0x192432b80a7021e 0x2bc18d83071d8e 0x16fc44585e10cca 0x106c380895b0a0a) (w 0x2be42987171262 0xd42165c19d0595 0x161407e80ff1c76 0x2bc46e82691dc6)) (q (w 0x1c04498895b0a0a 0x774462808b0e2e 0x212a019c0330ab2 0x34c504853f02ca) (w 0x139401a842503a2 0x228c4f686d5098a 0x106c77180fd114e 0x1cc561882c8117))))) (q (q (q (q (w 0x281c069812900f2 0x3b8c07e808b05ce 0x192c32688af1582 0x225c3438a250c8e) (w 0x197444a84971e96 0x114a045c5c30e22 0x1c444dd8b2f1652 0x22c0a08686815f)) (q (w 0x1c442e180af1142 0xce01988ab0cba 0x2ca045c31f15c5 0x32ec0f840af869e) (w 0x36e2059c64f0d4a 0x8640a541418b62 0x77605387ca83a3 0xa3a10cc5270069))) (q (q (w 0x9ac4e34351880a 0xce60da8338886b 0x29c0f8827d15c5 0x157e307881a88a7) (w 0x13e423180850845 0xa3a231c5ed0726 0xd7c29f458f8302 0xce634083388b9f)) (q (w 0x33e06784c108f9 0xb9223ec6530671 0xb9613e8a4d019e 0x3ada117c22f13f1) (w 0x19fc44444c181da 0x3d613b80f48ba3 0xa220d4c10f0351 0x16e423d42898b7e)))) (q (q (q (w 0x174e3818c9c88f7 0x37622eac5a71489 0x19b42f746058e3a 0x171638b85c48bdf) (w 0x12e2307c6811975 0x16a406444b98b72 0x1a1e35786f28193 0x1b6a081c3030205)) (q (w 0x1a4418468b8032 0x6ae0d58a8c8d83 0xc3a361c6531409 0x319c53e430f8692) (w 0x7fe32481fe8d8b 0xc3a0ecc0df03b1 0x5f40ff430f8e1a 0x1b1e1a78a4a83ff))) (q (q (w 0x1b5436b86a50731 0x18c236dc3070d9b 0xdb2305c4570c16 0x75409546f3863e) (w 0x9020eac10f1d0a 0x194c1624241847e 0xc1c64f42c58c8e 0x1c0419a80b903e2)) (q (w 0xe1c3a986d88e07 0x16fc4d1472d898a 0x23744f780328e5f 0x2dbc14147379d3e) (w 0x7c1064283814e 0x11644b5808d084a 0x1b6431285e90bce 0x4f41508c630ca6)))))) (q (w 0x13140a9814f0df6 0x23618c8669129a 0x3fc08080eb090a 0x15644ad80331dc6) (w 0x106c7371d3e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1013422629388877957),(3,9445602264933595562146),(4,32947139582506186584784942),(5,274855635860936928313903366196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,77078356160925530878091426),(19,4686035998007800537120),(20,981897982156111924),(24,563003284902903825),(25,1139509669825011797),(26,119860593524776),(29,9408979010358152175778),(35,14315123785353289572356),(47,90713400713236),(49,69827377856572),(51,319793510184312853),(52,134152566628500),(53,981897982156128310),(54,136349576364152),(59,387322213545590788),(62,1153060608130162869),(69,136901480038463),(70,344406966016696626078480266278571503403014),(71,139100301295668),(75,869299743725289634),(79,140754602934447),(80,1135026966690889852),(81,10847144917140509089798),(82,9076843046387410395302),(83,105015642783906),(87,140200551743650),(89,626473529050426283464194359458),(91,155035032051733),(92,1153061707238989974),(93,1035947774888738918),(95,1126034609769251003),(99,98965174403124),(100,4464575966839121977352),(102,5152356035465265054677792212811931),(103,117661972979867),(108,1153061708313116847),(110,468430992672546863),(114,103366240944275),(122,125906363785349),(129,1148517422460141730),(130,25994192765705135744663556),(153,571992890495377446),(154,67076786135059),(155,9445795929614452129967),(159,1126021967399051411),(160,1099008066954502308),(163,73753182904656193364074516),(170,14647106637931078631428),(180,1148554259388268664),(181,77077212192565436492202119),(182,12147933320),(183,1153061708313092286),(184,9335178509518388756565),(185,120960573808661),(186,5132053815797784654234914101256263),(197,454899300049461268),(199,262473513614020486333089488900),(200,14905446628856175190060),(204,98967590576260),(205,125355869642884),(208,1148555359436914863),(209,574473396463276071850569334837),(210,1139548160047980764),(212,10134519862),(213,468430989786751023),(215,30830818381367338189602820),(216,10847144912193109417990),(217,140203236565207),(220,100067236438150),(221,126455515504774),(222,126456052375686),(223,563009333223759925),(224,12080947341),(225,1099008066954502340),(226,292766964148117536),(230,67623992074276),(232,1067456477390913684),(233,810730955048255540),(234,15033884768),(235,127008962699430),(236,14899970195),(238,1040432130780577942),(239,14905446628856040955950),(241,1099003666021966005),(242,3210048751039437512708),(245,14647097629632178044934),(246,633902378359536635932738773170),(247,262474724200294771623815618598),(248,102266259734690),(254,21104030004188964766253810777286197294),(255,76472933903327293913350292),(256,563000534983155748),(258,37782953708079374922121269),(259,73753182904656193364852913),(261,486445391383273513),(262,628950008942737299528865194004),(264,68726053888055),(265,1071984268623061157),(266,123708011634850),(268,1148540514352070696),(270,1228947),(272,1648378493358686257),(274,123709890871443),(276,563001636642578458),(278,9335043388883439091857),(279,126455716831369),(281,1648378493358686271),(286,752161617890566214),(288,131406539120790),(289,8781505959233355653262),(291,1139514621653680180),(292,1076417492459233350),(295,4058752127206894788649),(298,1148540514217754688),(299,15100272733),(302,106115489988671),(306,486445391383175204),(313,810733154071511092),(314,76773430936397122862768180),(320,1139534415682830543),(321,8191178622027722571921),(323,1148554810553598177),(324,15369609380),(326,9335065932723052249140),(332,103366241058964),(333,571992890495377430),(337,32038895677780574549164076),(341,4686035992509705363511),(347,138548599619708),(348,76473782561670214143615044),(349,104465886920854),(350,633899657538392573543294886066),(353,1107989974220185750),(354,1130507972356915350),(357,1044962114592628775),(358,46731727372293),(359,1112516666678870180),(360,140203236565158),(361,139648111247486),(366,74356280534697629862477956),(368,6641575533349660557364),(369,140204712976574),(370,41543324348218522390642658449754120375),(380,91812912316438),(383,106115557081250),(385,103915996954786),(387,139100905914530),(391,1148553159809441954),(392,9408979015304142626978),(394,65894058146388948185825332),(395,106114683756605),(408,32947139744644019507281964),(410,140202632241302),(411,98531217871284161563254790),(412,1040432131183337622),(413,106115691282594),(414,4685936901221664596009),(422,262474421489161483201370275844),(424,21103644517073862727423486980358553606),(425,9445881510650816422063),(428,1153051262549614759),(438,463904850171043881),(440,1368199),(444,1153060609471742048),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(455,609136625549358421578226122914),(460,1139541010336301218),(466,1076487319165960318),(468,1103503969262198971),(469,70126220757663846895992982),(479,122060220784775),(482,1035945575865442438),(489,120958896726156),(492,981899631423553588),(499,1148540514217672758),(501,1837526928123871308),(503,923326993851793540),(505,77380587633871626240901282),(506,932334193106534532),(508,436884902143926289),(509,986377388634980484),(510,9445872513900546457788),(511,119860593524899),(514,2576128480483544409433133333757958),(518,6530823023408126959654),(520,5192923322692562553955805833895977),(521,135252682399907),(525,139094060081216),(526,454892702778335252),(536,6973337689753358082089),(537,1139544861982810300),(538,262470492037476325645896499244),(542,1108003719927685270),(543,1144045712428294318),(552,9445881522749001547983),(553,1121496924207546530),(561,139103590523025),(565,77078356160953568625877154),(567,5192923322689463487414233655967764),(573,15503843494),(574,1130530512345358486),(582,120960574849172),(586,34088551882774),(595,122060220711062),(598,123709488226454),(602,9445881522747994546338),(603,9445872502352050094242),(604,135255434215631),(608,10000318548),(618,114360954527880),(619,136901278040116),(647,633902378470266639970897199266),(666,1013432525530955909),(667,125907034874034),(670,140754602934455),(682,122058744193205),(686,4612176966318350024741),(687,9408884439714383716527),(697,1062977070777794724),(700,172881056695165467609009314812748277792772),(706,51682885427207),(711,270245118056177705),(712,38387490413869084560539692),(713,1121523314164293729),(714,16040648871),(717,1071984270166769830),(719,117108055801989),(738,139103590686896),(743,3579091739246523310141),(744,130857387729111),(745,1148557009711014095),(746,463926291520200745),(750,1639370194458083372),(751,17181941985),(757,77380034150470326601253037),(759,1044961022799421573),(760,1135037413527748780),(765,74357498236005667501695111),(766,1648378493358686254),(767,1648386740299874350),(770,16711950558),(773,1153049061848645807),(774,252569087933745495694482251782),(775,1044962122311065775),(777,1144045712428351662),(780,1144039658134380649),(835,9334935305786890158132),(836,17114800359),(837,1040437629076996243),(839,17181909224),(840,1652879343401680972),(847,1026943868463816800),(853,74357940935341591244529842),(854,99515802632276),(856,1139538264443338916),(857,139099160649833),(858,139103053660200),(862,9445602263833949601954),(864,9076897063191639670932),(865,1130504121851306078),(866,38387896237737305700835372),(867,633902378470293639577623445666),(869,1026919679208005684),(870,77380587606836832189661346),(875,1153060608667254972),(877,9445872510600199127202),(881,9445872504003733454933),(886,617050326775963686),(888,140203236565190),(889,860244157368016937),(892,1153061708313116862),(897,9408979022452914143382),(905,810715010317434935),(906,139104933036225),(912,77380587539267994372153506),(915,213856219611140),(916,1121531005711491109),(917,9335151507164830122189),(918,626471413061307075289770860613),(919,1139544861513105604),(920,616564265711283714835000279132),(921,1751958533056086060),(922,222652312633348),(923,1139476682261569590),(925,81919790981188),(931,32040223973969267557703701),(934,53880029634598),(943,3350805),(947,139104663568468),(953,3318043),(967,1148557008570138820),(972,3350823),(973,1769972931565568044),(975,1783483730447679532),(977,1819512527466643500),(978,1842030525603495980),(985,1751958535203831884),(986,1769972933713313868),(991,37480611406061045989908526),(1004,141304223498304),(1005,3318085),(1007,3187015),(1011,3318087),(1013,1824016129241759820),(1014,218259904036963),(1015,1783483732595425356),(1020,139103590449316),(1021,1824002384541089808),(1026,3318109),(1032,70126220951342272520568966),(1040,47832917008403),(1041,80273342496875),(1043,3285357),(1046,80273342496808),(1048,74357940741665912989597844),(1049,1026900988382969956),(1052,954843394345042004),(1053,864771401797632064),(1054,1134987379439861884),(1055,1143994578694602878),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1059,127005875388591),(1060,9445872501802294223010),(1063,1008886589873487968),(1065,1499157),(1069,468422192754098183),(1074,1134987379641188476),(1078,810728206269186100),(1079,140750441808034),(1080,1098994319703179412),(1082,9335097462319832539309),(1085,125908511531156),(1087,16980222145),(1094,631423777755100336306609701014),(1096,572025879535558743),(1101,89618654216292),(1108,1153061709319823535),(1114,1035946125889560754),(1121,2072801),(1126,869298644079460514),(1133,74357498236005667501957255),(1144,572025878461669447),(1149,8449568142649491169340),(1150,3984965149812410720297),(1151,3837377668281373466665),(1152,15503990919),(1153,262461424171356899302904479748),(1154,262461424171356899304313880582),(1155,1116972980930379896),(1156,125908377272456),(1160,69827377684559),(1161,1143996227424780340),(1181,574473699359187608764872269960),(1193,12027736554903505084422),(1199,56631359103055),(1200,69827377741886),(1201,95118830026900),(1202,14429618321),(1203,3837386676579804168214),(1204,563003286044123168),(1205,1117012568181407864),(1206,131401304367238),(1208,77380661402830224169296070),(1209,67624126308374),(1210,1013432525396541492),(1211,1148557009912430812),(1212,9445881522748330311893),(1213,1148539965200285846),(1214,17114521810),(1215,10134519894),(1216,135802303979668),(1217,117112082702469),(1218,77380550686333686760734924),(1219,134702322122872),(1220,9445872512251077689564),(1221,495453140528439366),(1222,9408979022452780179644),(1223,1148548761964495038),(1225,140752589668572),(1227,1148557007965921461),(1232,17114259637),(1234,127008023134358),(1235,135255031472338),(1236,139102516822221),(1238,120960574963893),(1239,15101255815),(1240,572024229194113079),(1241,243207025469734916),(1242,2097401),(1243,9076622340864583655447),(1244,14295867540),(1245,17181712604),(1246,30240126828564),(1247,136905774579798),(1248,136902151225532),(1249,136905574121655),(1251,32039854985043497118449708),(1252,140202632290487),(1253,9408979019702189138082),(1255,140754200461495),(1257,140750441906338),(1259,1108020212937572502),(1261,1139516821281816738),(1263,15369773189),(1265,9999908916),(1266,1108020210789826710),(1267,1098981675453816980),(1268,1121523315976626358),(1269,2040033),(1270,140754468577468),(1271,16980041909),(1273,125909182636167),(1274,123709488152726),(1275,69825498669118),(1277,1148518522240155798),(1281,118209782243382),(1283,32989040254996),(1284,10067542161),(1285,69827377725500),(1286,1157562007659987028),(1287,1652879341253935148),(1288,1139514621721690274),(1289,572025878327337013),(1290,133),(1291,1044961022799683748),(1292,127557107253381),(1293,68725651243059),(1295,69825498636358),(1296,16980582631),(1297,33551602663466231273193518),(1298,140204444647656),(1299,1148541615004549255),(1300,2398355985748178935849),(1301,9445881522749001547998),(1302,1010197459141419755740418351126),(1305,77078097870495644843958422),(1306,32989040255012),(1307,32040223973969267557703684),(1309,436899746759057425),(1310,16980336855),(1313,34088551882790),(1315,9408947493955041632418),(1317,77380587633839737786450082),(1318,75566866777478066511241399),(1319,73753182904656193364131925),(1321,3837377660034230853670),(1323,68725986992148),(1324,109409930584151),(1326,68725584339004),(1327,292766963879641105),(1328,140750441865378),(1329,1153052362061512877),(1330,9408947485158948569250),(1332,1148555905367113890),(1333,562985691106377760),(1334,135254628819094),(1336,114905475416096),(1337,69827377856604),(1338,4686035998007666155573),(1339,118210453495989),(1340,134152566751396),(1341,122058542899350),(1343,563017029805252677),(1344,1098981675453816996),(1345,131404458352762),(1346,563017030140862524),(1347,9003042535651304448173),(1348,67623992074260),(1349,106115355779234),(1351,68726725247027),(1352,4612172464368527114300),(1353,123709823836368),(1354,141303955308668),(1355,140202498285778),(1358,140200686035106),(1359,13221142548),(1360,69825297104947),(1362,1148544911525945506),(1363,1026937825311236228),(1364,122602056810528),(1365,13221199957),(1366,9445881522749001547966),(1367,30240126844950),(1368,139101174423714),(1369,8560320698775009263749),(1370,572010485164728352),(1371,1121531010141839510),(1372,120958896734355),(1373,936845491127328910),(1374,563000534983155732),(1375,125908847075461),(1376,1144031959606616104),(1378,14295687315),(1379,117110270509203),(1380,8043748802220791185540),(1381,114358941237381),(1382,572010484829134927),(1383,623988277804311466755734274188),(1384,563017030409134125),(1386,136905708339413),(1387,16980287698),(1388,120960977436820),(1390,616568497283720817802066059390),(1391,136905708339381),(1392,140204444541154),(1394,127557309071493),(1395,1098996520874180756),(1396,486445941139071012),(1397,8560329705973257527462),(1398,1153052362061488304),(1399,16712122612),(1400,140754200477925),(1401,9445804950009323200717),(1404,140750441865391),(1406,136905574113505),(1407,990895283725566097),(1408,633901773896676362166604251298),(1409,77380661434355418943291554),(1410,118210789040275),(1411,1148517422661386385),(1412,1108016365720846502),(1414,123709689569415),(1415,869298093988085922),(1416,136905708437733),(1417,1107994922022486151),(1419,117107988676648),(1420,127558449922184),(1421,17181909223),(1423,136905708437735),(1425,896305396356022406),(1426,134152566751365),(1427,140752589652173),(1429,9445872513900344090685),(1430,8191223664072517992500),(1431,17181712591),(1432,140752589553869),(1433,9076834016645281628337),(1434,105011884302430),(1435,1228933),(1436,1098999269653364869),(1437,16711983287),(1438,16711999717),(1439,16711999713),(1442,15503909074),(1444,140754468642997),(1446,1126004373065261234),(1447,1148524020133937318),(1448,9076843046387409870919),(1449,1153060609606852796),(1451,9076843046387410083975),(1453,117112082825397),(1454,9445881518900173889726),(1455,1153061707910340784),(1456,1153061709118496990),(1457,8781690634858913120422),(1458,118211795779765),(1460,9408911461862038323366),(1465,563000535318634528),(1467,16711999701),(1470,1040435979809628310),(1471,1044962121102721159),(1472,1139536614974324900),(1475,134705611202743),(1476,544992186539229222),(1477,1148524020133961878),(1479,9445881513402213130416),(1481,14429905059),(1484,68725181653069),(1485,9076870068535266418886),(1486,9002970490149545255045),(1488,1499284),(1489,69827377872958),(1491,134153372082354),(1493,140202833838287),(1494,8117526758669507674244),(1495,100615448461352),(1496,824257697989820468),(1497,9003002017000365129797),(1498,103908211294240),(1502,262474420308376188456381071364),(1505,752191854459879465),(1506,1130538760830238870),(1507,495452590638030889),(1509,15503909011),(1510,14429888659),(1514,53332421550148),(1515,572010485097603104),(1517,1148557008100319422),(1518,544996034964398118),(1520,37480611392548597437677612),(1521,125356205187204),(1522,3837386691973973729321),(1523,3837386693623241170985),(1524,990909030104211589),(1525,981897982156210240),(1526,247725470047715335),(1527,1144034165945630846),(1530,14831755284),(1532,140200686092464),(1533,106115490046128),(1535,14899929223),(1538,38085074315869460290191404),(1539,1098999269653364757),(1540,8389484636),(1542,118211393142934),(1543,68725651284027),(1546,69825296998447),(1547,9408979022453853921468),(1549,118211594469559),(1554,3911115112128344326160),(1555,127008492937429),(1557,3099395315889445421062),(1558,1148557009711120606),(1560,1153061709319749815),(1562,58830852235300),(1564,38387232159441056772317225),(1571,8560316187477793742984),(1572,468430992672219143),(1575,3837386691975785865248),(1577,9445881521099733917886),(1579,486445941273698372),(1581,468429892825489444),(1582,9076766462650871070886),(1583,968378385771675814),(1584,1139531666433941652),(1587,8523702366),(1588,69825297104955),(1589,69825297129531),(1594,9187550532977523703905),(1596,139104932896988),(1600,108312969494662),(1602,1026940575633997924),(1604,127008023158934),(1605,468400752277233669),(1607,1148557007965880501),(1609,140203236507863),(1617,113811265822860),(1621,1035953266741813289),(1623,32947139744651717431099436),(1628,14905446628855839596585),(1631,140204712566957),(1632,981902380337037398),(1633,1153027620096893104),(1635,563005484933161020),(1636,118211594346631),(1637,562985691509088288),(1639,2576128491365168170659189591752748),(1640,262472608248019525746014027792),(1641,1139547059999326328),(1643,3837386668332527419400),(1644,4095636594411230838790),(1645,563017029805285453),(1646,463926292258414633),(1647,1153061707843215536),(1648,1026941674273022100),(1650,127008023117960),(1652,113809185407112),(1653,140204712960181),(1654,572025878461554743),(1657,1148554809681100897),(1658,14942434715138039472204),(1661,563003286044188704),(1662,1004420928095387712),(1665,134153036538019),(1666,134153372082339),(1667,127008492937366),(1668,454893802491289620),(1669,74357498236005667501949062),(1670,626471413061253009550160543838),(1671,127557309087877),(1672,8560316187478465282246),(1673,9445881521099197178046),(1674,1148524020133937302),(1675,122060220588167),(1676,8523395679379461947524),(1677,69827377872990),(1678,9408974512256620175567),(1679,1153061709319676109),(1680,114360954527884),(1681,1153061709118619823),(1683,490950090522591317),(1685,1468220762757849127),(1686,4021840609817492029444),(1687,32946918347691286984171581),(1688,463906499438460975),(1689,468430992672694351),(1690,292766964148076561),(1691,140202431144134),(1692,1148553160413692102),(1694,563017030878896181),(1697,16712007873),(1698,2040001),(1700,8191282194922742087814),(1701,1121513419298078868),(1702,80273543823400),(1704,1482885),(1707,10134519848),(1708,9335178535360133865692),(1709,14965989446),(1710,1153060609606852828),(1712,140202833854684),(1713,85221144821800),(1714,1040432131183132807),(1716,1044961020786016365),(1717,9445777926760882086064),(1718,1107986125593673863),(1719,968356942006222888),(1720,16980582646),(1721,1108007568553951415),(1725,12147892357),(1728,824241754668605480),(1729,118210789040294),(1730,68726725238869),(1731,950348591616041092),(1732,657605269384118312),(1733,83022859804712),(1734,135),(1735,454896551270432809),(1738,16980582615),(1740,141304223236136),(1741,1212551),(1742,1761428),(1744,3689691126247949647876),(1745,8412674663849934356612),(1746,9003038028203050565764),(1750,959370086871089300),(1751,9003056068993060610221),(1752,140754200461543),(1753,10000318504),(1754,544994935452770340),(1755,136901480038575),(1757,17114800357),(1758,10067517573),(1759,68726255427661),(1761,9076834016645281652910),(1763,140204712829121),(1764,1121527164602982497),(1765,15053020599040051159118),(1766,1044962121573073092),(1767,125908847091925),(1769,1099004217925476562),(1770,126455716831366),(1771,1153051262550024368),(1772,17181712606),(1774,68726724984891),(1775,4464575992129231691817),(1776,463901001544704022),(1777,14295728309),(1780,14765695109),(1783,15101313244),(1785,1148545463832297679),(1788,17114521813),(1789,67076786413621),(1790,1071984270166999255),(1791,17114603728),(1792,8560320690527531335812),(1793,1153060608667254977),(1794,1212549),(1796,125908377288852),(1797,56630687752199),(1798,140754602811582),(1799,1139548160517644476),(1801,140204713099439),(1802,571992890830938160),(1803,17114800372),(1805,1098995421161300116),(1806,140203236311206),(1807,1121499673456427156),(1808,1013427027905642644),(1809,1108007568553951367),(1813,38387195238940657437827113),(1814,4686035998007800373303),(1815,81917643235378),(1816,139102651064525),(1817,16980304085),(1818,9126993941),(1820,10067542151),(1821,1228821),(1823,9933299847),(1824,123709958095053),(1825,15369674899),(1826,140754602959063),(1828,9445795942808658780335),(1829,125908847075476),(1830,125908847075509),(1831,1098999269652856979),(1832,9445804952206936891567),(1833,123709823779023),(1835,114362498449541),(1836,1071984270166909094),(1837,123709957996749),(1839,1108007568822427783),(1840,463926290647785513),(1841,1482902),(1843,16711868597),(1844,936861434247258248),(1846,68723436593188),(1849,125908511531215),(1850,125908377288885),(1852,572008833883758630),(1853,68725986992196),(1854,9003002016998419103892),(1855,1108007568822427798),(1856,9003074085041039106244),(1857,1228935),(1858,1499271),(1859,38387232159450402621153321),(1862,7932955736241568268438),(1863,140204712960220),(1864,1148555359906676919),(1866,1139534415213011140),(1867,117110136520868),(1870,572024230267854903),(1871,2072825),(1873,9003038028203050582164),(1874,572010485164728400),(1876,292763115857453076),(1878,562985691710398496),(1879,8744801651410431770822),(1880,981901280825409620),(1882,33539064520742),(1886,1040435979809603750),(1887,9408911461862038323398),(1888,77078356151936474907336882),(1889,1148545463832068262),(1890,314468809833471633321831620652),(1891,73753182904656193364852908),(1893,1842018980395655174),(1894,69826371084375),(1897,612541232543621205),(1899,563017029805056045),(1901,122060220711095),(1903,563000534513369133),(1904,1468229559052197894),(1905,69825498636310),(1910,15101239489),(1911,121504558719036),(1915,3136189716049103593478),(1916,2535563673971069091792498601279492),(1917,47832447107091),(1918,68727664713805),(1923,136903493566660),(1924,3209981195393813356548),(1925,33551454949890504450523142),(1927,563017029805154349),(1933,53332622811168),(1934,1571814550109012044),(1935,125909249728676),(1938,2150158271677774314968939657306158),(1939,14899929286),(1942,572017632325853246),(1943,136905774579814),(1944,1008926177124515936),(1945,1153060608801571021),(1948,4058752127205888016406),(1949,122060220588179),(1951,118211661512887),(1955,234199826416320516),(1956,14610298741271156154444),(1957,16980582583),(1958,51682885427219),(1959,572025878663061566),(1961,188437),(1965,1745046),(1966,1744919),(1967,81917307691044),(1969,274854124593148583168899940393),(1971,32040297760945562395926534),(1974,3763487110841554223108),(1976,33551602663459632861003820),(1981,901257829137542566309928443924),(1983,125909182496964),(1984,1212563),(1985,1482899),(1988,14295416979),(1989,17531416866987303042596868),(1992,468429893160902701),(1994,9003074083391570214949),(1995,135252212596902),(1996,3173191300482848571396),(1997,127557309087889),(1999,572017632124346423),(2001,17614380569782094230370428678681182212),(2002,572024229798355023),(2005,3837377666631099293704),(2006,3837377684775725506565),(2007,4464575992130506661895),(2009,125359091097781),(2010,123709958094993),(2011,2150079035656061487387155575750660),(2015,14905541226988472623148),(2016,8523251546600273920150),(2020,127558449938628),(2021,127008694124740),(2022,990909025943101573),(2026,69825297096763),(2029,243207025671061508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572454 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde6498871706f1 0x51a106ce9f041a 0x38ac4a341478aae 0x1cdc455814708b3) (w 0x19a420d895b0b7e 0xcc106893d0bc2 0x51e74f83791d3e 0xc644f681690e05)) (q (w 0x3f438086691116 0x127474f8033028e 0x222c5fa803a841b 0xcc0a3820d09fa) (w 0x1b1c17141479d3e 0x83638086a11152 0x120a1bcc13d02bd 0x34c7a3808d0716))) (q (q (w 0x51c05a8033050a 0x24f4282849d0202 0x256c01989ef11ba 0x287a046ce9f1262) (w 0x25ac3ef8425075e 0x155c2d6872b103e 0x11642df85590af6 0x2374282849d0202)) (q (w 0x11662f084330836 0x25ac25c864702e1 0x34c2ab872b0ade 0x178421985bf028e) (w 0x5c466b894682e3 0x3d1c015802108b2 0x19a414281470632 0x2374282849d0202)))) (q (q (q (w 0x256c019808d13de 0x8674f88ab1262 0x236334830503c5 0x19c43508e131495) (w 0x1bfc069866900d2 0xcc0a38dbb011a 0x5a406c41478042 0x334c303888b0206)) (q (w 0x1c0465f89ed191e 0x51c01080330632 0x8438b85df0043 0x289c00d83148043) (w 0x27b2019c51d0a26 0x169445240d9860e 0x12120a3ccab1146 0xc2d184870e5a))) (q (q (w 0x16a449541698042 0x16a44a541719142 0xd7c5444305915e 0x150437386ef1dee) (w 0x287c0288427085e 0x3d9a18ac505093a 0x14430684cd098e 0x287c18a8459893a)) (q (w 0xb2c37743158a0a 0xb2e2828a1f1cf2 0x12e4395843317dd 0xc2d18ec7041e) (w 0x17840a085570042 0x10bc36245ad8cca 0x106c2828a1f1a1a 0x3cc2312c6d90d26))))) (q (q (q (q (w 0x155c33284b90e56 0x1a8c25c8bee8df7 0x199415c47038c8e 0x3c2c0b442b98bc2) (w 0xc6437786930572 0x235c19389b101fe 0x287c02885e10cca 0x1cb620d8505093a)) (q (w 0x199426286c9149d 0x1cde22a8e528d93 0x1214306802d1e8d 0x190458084c50906) (w 0x14470e8ebf046e 0x168c24e849b074e 0x1804171857b0d66 0x1a843808b6109fa))) (q (q (w 0x18360108003028e 0x144c64285ab0069 0x3ccc306869f0ba6 0x1c043008b610cf2) (w 0xc0a385a30d42 0x16ac46a45d38042 0xc9c165460d912e 0x18344f786ca8e73)) (q (w 0x14146338739062a 0x51c2bd85a30d3e 0x230c010841b0006 0x8400185d30c32) (w 0x81c5c785ac862b 0x199401080030b46 0x1c0418a85570bc2 0x191c15c45ad8b5a)))) (q (q (q (w 0x50476385ad041e 0x19942ab856f070e 0xc2d183150bc2 0x191c05245ad8042) (w 0x284426283591aba 0x15bc1c386e30906 0x2962f086650aae 0xc6415c872b0e05)) (q (w 0xe1c2d680a50e02 0x1acc2d185570ade 0x178433280210006 0x100c6d040a5862a) (w 0x126c29d80b500a2 0xe1c3c784fd093a 0x13142428483005a 0x2940b883051d1e))) (q (q (w 0xc542ac80210006 0x191c35186fa814b 0x7cc10782b90c4a 0x120c26281410af6) (w 0x19942ab856f070e 0xc2d183150bc2 0x5d21acc021014a 0x12740288f670632)) (q (w 0x287c5ea84cd18ce 0x120c262857b0a0a 0x10cc4c086fa82eb 0x121c06981750632) (w 0x3b1c052856f070e 0x1784332855706b2 0x8400185a3062a 0x15f422c88be82eb)))))) (q (q (q (q (q (w 0xafa1acc003085e 0xae2219c6490cae 0x15c47638387041e 0x199436184330ade) (w 0x16a444b44338bc2 0xc7c219832711ae 0xc542d183590dde 0x127407e8c67143e)) (q (w 0xc0ba81710a0a 0xd66010841b014a 0x20c4069829702d1 0x168c3fc856f0c92) (w 0xc542f086650d66 0x5c4282849d01fa 0x84052800302ea 0xc6415c416986b2))) (q (q (w 0xc543618169070e 0x5c4282849d01fa 0x84052800302ea 0x3e7c44b416986b2) (w 0x5a439685a90afa 0x5c42828a1f06b2 0x106c00180a502ea 0xd2052c3150042)) (q (w 0x13b430380bb0b52 0x11a4747862909ba 0x1c5c2f085a3060a 0x356426e83a482d3) (w 0x11a467587030c52 0x155c2d6856f0726 0x8400185a302d2 0x1c5c18a85e10cca)))) (q (q (q (w 0x83c7634169814a 0x5820bac5570282 0x7c4221831f05b2 0x8d4309844706ca) (w 0x171431482450412 0x1acc2d1817508d2 0x1b7438b85e10cca 0x39242e2429785ce)) (q (w 0x1b8c14b8a1108d2 0x1784052871702d2 0x1acc20d85a3062a 0x18ca052c0210006) (w 0x5a61b5824514e2 0x220214bc57d0935 0x2da215cc87d0b4a 0x5e40be88930c02))) (q (q (w 0x74e08681d285b3 0x240a18ac18708dd 0x62e0c58295031a 0x6c20c6c7e712a5) (w 0x1a8c36841b18096 0x1384279803486b3 0xfe01f848c8837 0x10ce0bd81790581)) (q (w 0x772221c85b1365 0x54a22cc6810866 0x58a237c07f01ee 0x16d450b44ed812a) (w 0x8c40f845ad8aae 0x183629380288ba7 0x1a4c1628a830b31 0xeac2f486d90c9e))))) (q (q (q (q (w 0xd7c0c543ab8d02 0x39c436418b8652 0x18960738ab88c27 0x71617781c50529) (w 0x143a359c3011515 0x13dc1f943118622 0x6c1bf43f38cce 0xe8c1ce83ff002e)) (q (w 0xce632c83388747 0x143e35088a907e5 0x14bc371c4f30051 0x2d846918b010a4e) (w 0x1a84431870105c6 0x138437142e38cf2 0xf401c80aa8dc7 0x1c9c3ab80da8073))) (q (q (w 0x1c0e7ed849c8df7 0x1c9e196819f1485 0x5a055c0910155 0x1e9221dc4150876) (w 0x20847a68a2d0446 0x342420280ff1df6 0x26f450381fb04d2 0x1cb60808bec8e57)) (q (w 0x26ea395c2690e56 0x1b6a274c71709d2 0x7c223ec6d508fa 0xf404384930672) (w 0x3cc420f8492810f 0x168470783c10ca2 0xeac0ff86230c36 0x11f4043884f036e)))) (q (q (q (w 0x54c0a7813b027a 0x199c17380ed158e 0x363a043c68110f2 0x175c0c381ff95d2) (w 0xce66ae86d11252 0xc5447f80d31765 0x5cc14a43ab8cce 0x1a7c0b9c18711fe)) (q (w 0x301a1e0c8a11252 0x5fc36c82950ca2 0x17842d8814102ea 0x13dc33380870782) (w 0x3d7414d4087821e 0x5d6498808711a6 0x1b5c35285e90d79 0xb9c14dc4f70daa))) (q (q (w 0x5021e0c8790cce 0x363c0bf89290bc2 0x23a445083c1051e 0x234c13481750fb2) (w 0x21e4988667010e 0x3b020bac6650281 0x19f423543c188e6 0x11ae0dd82ba883f)) (q (w 0x292c4c181e10335 0xa7404686530cb2 0x199c18684b70532 0x16fc7408e08811b) (w 0x11f633385e1072e 0x19344c1819b0541 0x9b4615419b8c96 0xb9c14785a1852a))))))) (q (q (q (q (q (q (w 0x3ebc2eb840b182e 0x2946ef81871b6a 0x1384239848a8c37 0x9a46f046238cce) (w 0x26344e586f88d4b 0xd420d86bd8a4e 0xd247068d1f0cce 0x2d4c2708c848e7b)) (q (w 0x347c3508667131a 0x149c23e8c848e7f 0x276c50380b901a6 0x199c30d873f05ce) (w 0x3f41a48e0d1a3e 0x2e613481a70566 0x2e405d84e10d79 0x383468f86670e7a))) (q (q (w 0x377c42f40b98692 0x188c747838710fa 0x2e41ff888109c2 0x2e668f83491c1a) (w 0x347c12a809f07e5 0x2e41f9c86b0d42 0x11f60c38db48173 0x8c04f867d07cd)) (q (w 0x1aa011c34913b6 0x8c4c684e1083e 0xd247068d1f0cce 0x219c1e083fe8047) (w 0x3834011817b02fa 0x2e468f86670692 0x16e416c402387e6 0xc4468f82548173)))) (q (q (q (w 0x1b743508b610172 0xa6a011c0230cce 0x244c046429b8cce 0x371c05288931192) (w 0x2fac1a78e0c811b 0x11cc32d43119496 0xd3e0bd817d07fe 0x10e42f482090c5d)) (q (w 0x1a841ab8b008783 0x82c5958d8e87cf 0xbe42ce43f384d2 0x24a423e892a85f3) (w 0x107e45d89311142 0x199c1d586510671 0x124c1c388fc8673 0x1b5436b86510bae))) (q (q (w 0x34c19c82e70757 0x4da19cc667062a 0x4de18089db1516 0x19f458183c11455) (w 0x144c5b043018c0e 0x154c106892a8783 0x3cc24983870aca 0x25e42eb88790cce)) (q (w 0x8343258e12841b 0x3832106c8791422 0x3cc422b862f0462 0x182410684e10d9e) (w 0x83668f88791422 0x199c079819b08a1 0x13847988cbf0c0e 0x1a7c1068d1f191e))))) (q (q (q (q (w 0x21220cdc9311252 0x14bc04f420d90f2 0x11464ed86cc8463 0x383214dc3130535) (w 0x13cc798447d8692 0xb9c717449389c2 0x13ce33386d5091e 0x7ba30dc3ff0705)) (q (w 0x16846c741ef834e 0x102c2eb8c1705ce 0x61c7d785d50ace 0x22ea2b3c0a50aa6) (w 0x149c642419b8336 0x13dc36a46238a5e 0x199c4528d8f05ce 0x1af405c850e8d7b))) (q (q (w 0x2d82287c6a10dba 0x9a428789370c46 0x1cd2287cd1f0d42 0x9b40168cb910b6) (w 0x363c47f829504d6 0x188e2d58187186a 0x7ba35ec5270075 0x322a366c187186a)) (q (w 0x3f547a686fb0f7e 0x9a439685050e4e 0xb9c27b83aa8d9f 0x18646848d8f01a6) (w 0xeae1348667115e 0xdea046c08d11ed 0xd162288259068a 0x123c09484751b0d)))) (q (q (q (w 0x226442f829a88a3 0x30ac26284108df7 0x10460528f1b0a7e 0x8c47b88930535) (w 0xb9c2eb81fe8047 0x61c33386d512f2 0x30ac21841ff8d42 0x127442d80b50822)) (q (w 0x3c6c29f84c5062a 0x10460c385ab014a 0x8c0468dc71165 0x21ac12a803a8047) (w 0xc4201dcd1f132e 0xec2708255013e 0x371c4358d1f0d42 0x8e0118285011a))) (q (q (w 0x9a468486cf1b1d 0x16ac63380a50d5e 0x37a4228403b8a0a 0x127407e82ba811b) (w 0xa6c433834102f2 0x3f4046409f8a0a 0xc540698255893a 0x13dc43585ab0cce)) (q (w 0xee282803b013e 0x1234086810706fd 0xd1204fcde9011a 0x13dc333807d10c6) (w 0x1f45a488b280fb 0x8e01186fb0076 0x8c475887d0535 0x66c2b3892a8047)))))) (q (q (q (q (q (w 0x21e43428667096a 0xee34f89291142 0x191c32983410579 0x175c46981370da6) (w 0x24ac20f84570d9a 0xa1419c80870926 0x228443c86850cce 0xec49a89290d3e)) (q (w 0x22ea01dc02311d2 0x8c474803b041a 0x383423980348047 0x1a8433383e709e6) (w 0x1b3427b885f1a3e 0x9a41d5850f0b4a 0x30c470682188077 0x22bc44b8d1f06aa))) (q (q (w 0x224c069809e80fb 0x13dc33381ff062a 0xee01d807d0b56 0x1a8470682310d8d) (w 0xd420d86bc80fb 0x22bc44a8d1f00fa 0x17cc0b7407d90be 0x22fc7068bc70052)) (q (w 0x218c68f82e307ce 0x27a043c6671192 0x2d24043413781e6 0x30c203ec4f700fa) (w 0x218c45883010c1a 0x1a8433386d51692 0x2322043c4f71a3e 0xec03e80871692)))) (q (q (q (w 0x89c2178cd88077 0x2a841578a1f0b0e 0x3b8c19381010dde 0x3b404f407d8a0a) (w 0x21e27b885f0cce 0x1c0a0b7c3630c45 0x62c550419b9916 0x73c025819b083a)) (q (w 0x61c208816f14a6 0x141463380870b56 0x278c04f416f80fa 0x13dc3338b4910c6) (w 0x8c052803b02de 0x3b427b809e8047 0x5be43e803b8cce 0x3b404640238046))) (q (q (w 0x22ea0c5c49d01fa 0x21e43338339026e 0x2284494869f09ee 0xcac1a840238046) (w 0x4de134872d1e9a 0xa3c3968c690809 0x319c1348f4d026e 0x35743288ad6826f)) (q (w 0x7c2011c02309ee 0x6c40e441ff84b6 0x12740168442841b 0x61c6c7829504da) (w 0x91a118c13711fe 0x1ec1eb42478632 0xa6e0db8ebc84db 0x1fea15ecd0310c5))))) (q (q (q (q (w 0x150478d8fbf159a 0xdac126825306ce 0x199c0c5424d8a0a 0x1c0456084f710be) (w 0x62e24b85330046 0x21ac171c667013d 0x1362180c0ed09ee 0x1c6418043119e3a)) (q (w 0x23fa180c5330046 0xc560c38d8f0b42 0x66a19ccacd0a81 0x3dec52981cf0096) (w 0x594612404b830e 0x1abc188853f0a76 0xb8a0cdc301014a 0xb8e07684f71126))) (q (q (w 0x1e640d843118e02 0x60c7d588370392 0x6c64d886c50bfa 0x72405e81891f15) (w 0x6c42a985870c76 0x1441b0835f0462 0xca44d8849d0936 0xd747b1818c8363)) (q (w 0xca42d5824d03be 0x218c04f418d8a82 0x27bc433825483bf 0x6340efc9e303be) (w 0x26c40d8853f098a 0x31ac34d89f71d9a 0x126c24e80510622 0x8c33380a50336)))) (q (q (q (w 0x62c2d583010a66 0x66e6338954831b 0x60c31a85530d89 0x316c20485650363) (w 0x6c42b54231881e 0x14ec20384030aca 0xc040c683110462 0x1c040cd818b0b56)) (q (w 0x77a0c6c5330046 0x209c65c807d0096 0x131426c8803100a 0x199c05286af0a76) (w 0xf840cd818b0b56 0x1c041718c6b07ca 0xc040c685330046 0x1c040c682e3159a))) (q (q (w 0xc42025c5330046 0x14cc011804b0a0a 0x141419c402382de 0x37a4700848a8097) (w 0x5be11986e680fb 0x126c24e80511ecd 0x636076848c8317 0x8e011839709ee)) (q (w 0x5520d8c0f110d9 0xb9c0b4415581fe 0x3a3c3808b53098a 0xbe20b4c5e10d42) (w 0x1e5a0efc3a70932 0x10542b742318fce 0x441c142338832 0xca42fb86e8849b)))))))) (q (q (q (q (q (q (q (w 0xb8e2398a9684ab 0x13a401188790075 0x115c23080108047 0xbe67c88be08077) (w 0xc064578327112d 0xc4634e832b0dd5 0x7c219cc1171349 0x1aa430785970bd6)) (q (w 0x2a94689864f0d4e 0xd161a1870d0c02 0xd4634189d71385 0x16221aec0790b3d) (w 0x13f425443618b52 0x45c34182bf0cb2 0xeae0b28a5e86c7 0x12921f2c6031735))) (q (q (w 0x17940cc43e78c86 0x67e0cf8fb6880b 0x2fa208c71d1265 0x1940dc40bf8c7e) (w 0x2d3220ac5990b2e 0x264a20cc6470c9a 0x29445c441f89ba 0x843b34431916e)) (q (w 0x29441c40219246 0x5443b84438046 0xa02228c019001e 0x2e4c43b42818a2e) (w 0x248c2d5891a8927 0x2947584499913e 0x119401444b59982 0x136631e898888cb)))) (q (q (q (w 0xf9a20fc511083d 0x146c6ec43e78c7a 0x13863238bc489bb 0x138426c89d70da1) (w 0x138c17144e98bce 0x49408e837e85c7 0x155c2d9859689e7 0x1ec42644f78ce6)) (q (w 0x1e4083801c8a1f 0x4c40958d9b00f6 0x1bc403282d08acb 0x19fc1d983e480cb) (w 0xe8c273848a87cb 0x159e17a858e8747 0x12922b5c24b1849 0x13022c3c64d0cb2))) (q (q (w 0x130633b82c1036e 0x13043228677163d 0xb5c0f644c1821e 0xddc10481f114d2) (w 0x7b61a1835306f6 0x2e8216bc59313c9 0x17cc44843538982 0x163e13e8a8a8983)) (q (w 0x245a2cfcf4b1229 0x283427e85050a7a 0xdc40dd453d8a0a 0xafc160823706e3) (w 0x19dc38e89cf0c8a 0x2adc59a89168b43 0x170c4e1868f0e0e 0x1684487859f0a7a))))) (q (q (q (q (w 0x2bba29ec353021e 0x24341a98677170e 0xbc46c743538a7a 0x167e27e8d1a8a7b) (w 0x34c32a8f950529 0x13142eb8e4b1ba6 0xe5c33586bb0d72 0x17ae679895c8b43)) (q (w 0x17f60bc817d0b39 0x183643b867f076e 0x188e29485230051 0x8c218464d9926) (w 0x9a429e44319172 0x1f843a6879a8a7b 0x7e40e443ad875a 0x1e6a132c18304ca))) (q (q (w 0x312441782b304de 0xeb600183ad0bfe 0xabc02680bd1f31 0x6ac06e80c9056a) (w 0x2f61d6804d834e 0x3260be817916c5 0x170c512864312f9 0x5ec3318a788357)) (q (w 0x1c1c4da45ff82ee 0x1a7650188428d37 0x210c33b81a90865 0x10ce00a800f0032) (w 0x1c44416853d111d 0x540078019136a 0x17fc436883b0866 0x14f61788a348867)))) (q (q (q (w 0x3c00a84331115 0x18546d844338032 0x5e433985990d53 0x197c0bb85bd0ae2) (w 0xcf444946bd82fa 0x2cec5128843105a 0x16f400a800f0032 0x21f435e88450cbe)) (q (w 0x17fc436883b0866 0x6400780151116 0x5d62f08174867b 0xa82219cba31135) (w 0xbc443189e30cde 0x20e40bb817b05ce 0x17fe00a8019001e 0xc9c42181a91f81))) (q (q (w 0x37e441f46bd863e 0x1ae420781fc8d8b 0x282c68d83230652 0x20cc16c8ba30d2a) (w 0xc41c85ff0b5a 0x3c00c85b90c1a 0x7f64428177002a 0x1af2363c5ab10bd)) (q (w 0x54007817b0032 0x1b1c21946bd82f2 0xb62219c88103fa 0x7f42d184330d7a) (w 0x5400780191076 0x16e430641fd9102 0x7f444784430d8f 0x5400780190be6)))))) (q (q (q (q (q (w 0xedc06441fd9102 0x8842ec86908193 0x16b441983650d72 0x20e42ff850b0a12) (w 0x22140bb800312c2 0x1a5444086bd0866 0x6400a8443111e 0x38d42434221801e)) (q (w 0x21cc1c383cb093e 0x16ac43e85ad059e 0x16e42cc8221105a 0x21dc0be817902ee) (w 0x3c00c80150192 0x882219c3a71102 0x10cc2cd42218b46 0x32443b81790442))) (q (q (w 0x131435f40c99102 0x19e45844221891a 0x22040fe80c9107e 0x6441d817d02f2) (w 0x217a064c015001e 0x168441981fd830e 0x21b414882950c6e 0x3c00c80d301e6)) (q (w 0x132443c4433802a 0x163477d8bab069a 0x192c32881a7069e 0x19bc55389ad1086) (w 0x20b40c4818710c6 0xe1c1c885530ad2 0x1314725848d1066 0x6435c86bb081e)))) (q (q (q (w 0x168c4428015001e 0x5dc0bd8e968313 0x20cc6c7885e869b 0x18dc1a6886d11f6) (w 0x20e42ff84330312 0x3240bb85a30006 0x6441d8443111e 0x21b20c4c015001e)) (q (w 0x1aec31b834d1b1e 0x17fc24684c5105a 0x5dc50b883308fe 0x110c447883b02fa) (w 0xd3e0078019002a 0x7f4243ce9710c5 0x154c1a783870ad2 0x5ec50b88330572))) (q (q (w 0x3242bd817d02ee 0x62400a800f0032 0xc2d4885e869f 0xd3c348c8730b43) (w 0x7f414a434f8192 0x1ab450b886d1066 0x34c2d088390bfe 0x5f40bb8189069e)) (q (w 0x20ec221888f0192 0x62600a800f0032 0x218a0fec00310e5 0x1754421834f954e) (w 0x20cc1c3882d1d0e 0x10cc26288fb091a 0xc41c85ff1416 0x110c44781770b46))))) (q (q (q (q (w 0x10ce0078019002a 0x3ebc4218315069d 0x103c419882d1d0e 0x15ec15c86b91416) (w 0x223c23f85ff0d2a 0x3c00c80150886 0x10cc0be8177142e 0x20ec0c488930d22)) (q (w 0x3c00c80150192 0x158c1104189867a 0x282c3624221870e 0x28d41108a910aba) (w 0x16942ff883904d2 0x5400c800f1082 0x6400788410d3a 0x281c34e4221802a))) (q (q (w 0xc5600a800f0032 0x17fc18a80d30441 0x5400c800f1082 0x884719888e8443) (w 0x210441c883b0192 0x88600a8019001e 0x5dc1108f1f10f9 0x3c00c883902fa)) (q (w 0x5ec41c8487002a 0x54007801902ee 0xc562d48c388443 0x218a034c06910c5) (w 0x25f441f434f81d6 0x133c6f78878881f 0x33b450584fd098a 0x540078019081e)))) (q (q (q (w 0x223c0bb829905ce 0x5400780191076 0xd3c03486430cd2 0x3c00c88411086) (w 0x218c0c48221002a 0x6244208b93067a 0x1a600a8019001e 0xd3e291852907fd)) (q (w 0x103e0be81771701 0x1b3441f8e8f10f9 0x5400c800f0266 0xbc444784f9034e) (w 0x3c24988431076 0x3242d48019002a 0x58c504809c8867 0x4cc41f897f0a5a))) (q (q (w 0x21040f38a0701a6 0xfb400a8019001e 0x20b421986f3034e 0x124c421883b0192) (w 0x10ce00c8015001e 0x412243c4ef1c81 0x41613480d501ae 0x15ec0bb82890571)) (q (w 0x290c0d681048573 0xcf40c484328bff 0x111c446443380d2 0xffa223c67b0882) (w 0x1a461a7867b1cfe 0xd3c348844702c5 0x6418f8327107e 0x281a1a7c015001e))))))) (q (q (q (q (q (q (w 0x25fc1a782210bfe 0x1a424988430866 0xcf406481891082 0x5400780191076) (w 0xffc38b841e888f 0x7aa140c4f10502 0x28f41ff41eb81aa 0x1a422382f1111e)) (q (w 0x20ec0c488410866 0x107e00a800f0032 0x290c0d681050909 0x109444287a51b96) (w 0x210c1348d31083e 0x223c14088790192 0xba4177849305e2 0x21042198069088e))) (q (q (w 0x20ec19e81890442 0x1a600a800f0032 0x10cc034897f069d 0x62442084931086) (w 0x5400780191076 0x58c22084a680d3 0xde2064c31f0a56 0xc7c06483ff0a4a)) (q (w 0x7bc144887c8193 0x5dc06482b9105a 0x5400c8841110a 0x3ed2064c00f12fe) (w 0x110404e8a09028a 0x146c0b1815f094e 0xdca0a2c1e7002a 0xb9c55e418984c6)))) (q (q (q (w 0x1a409580d30312 0x57c295809c8313 0x2760f3801502b6 0x62404e81431381) (w 0x1c54095888f099e 0x21e4064888b0cea 0x2104034831f028a 0x3c4bf80150032)) (q (w 0x3524220815c813b 0xdb442f40c9894e 0x5dc78f409d813a 0x3d6c41c414382fa) (w 0x3c00c897f013a 0x69c42f409d802a 0x3d6c07e82690566 0x170c6a18068828b))) (q (q (w 0x16840c4c88b02fb 0x27604e814510e6 0xaea0a2c4e7164d 0x27442183410352) (w 0x5e400a800f0032 0x16844bf409d80d2 0x5ec0bb8e9710e6 0x2744318e63001e)) (q (w 0xc3433482bc813b 0x351444541a990c6 0x3e9204ec069013a 0x34ac2c441ad8c6a) (w 0x7f430641e78b16 0x7be0bb85b50b5a 0x15220fec4eb0919 0x48c141422189b6))))) (q (q (q (q (w 0xae608889f48503 0x12ba15ec52d095d 0x125c1c1838112fe 0x132428189c685d3) (w 0x1845a7433d89a2 0x21021a7c2771716 0x210220fc0e101de 0x36b2219c1090226)) (q (w 0x1c4055444181e6 0x16ec1d98d1080e3 0x124e50d8d8e888f 0x150410f83210679) (w 0xcf61b583670a86 0x13c62a985a7189d 0x162605284cf12b9 0xfa2c5c2f10401))) (q (q (w 0xdc098403f8086 0x16b62388d4a8b43 0xdaa2fdc5fb1a15 0x67a2ffc20303f2) (w 0x3b448b460d85da 0x1a760f18a8a8d23 0x2e9c1b982791515 0x168416946ad8616)) (q (w 0x39fa169c6910256 0xedc7e545118a22 0x1a46271848e8b43 0x7f201dc03b1a1d) (w 0x13ac2a341fd81da 0x3cbc56e84f68d7b 0x396c05044f78aae 0x24943418511095a)))) (q (q (q (w 0x1b1608784690006 0x240425c82251079 0x25242ab89df0d02 0x1b142d585a9127e) (w 0x11a445684fd0a8e 0x3dfc77b8a9e8d9b 0x126c24e83a700a2 0x277c41e8bcb124a)) (q (w 0x146c49246cf9202 0x2522362c0030d8a 0x16ac2d4893f0d9e 0x22b436682a50d8a) (w 0x133c5cc85428d8b 0x1b3e039886c8d9b 0x143a368c10b0955 0xec400846d382ca))) (q (q (w 0x105c01446d59592 0x22c2379c4bb0872 0x1a544d886eb0116 0xe761ce8e208df7) (w 0x21b2381c53309ad 0x231a38ac1150216 0x1174014472d9d3e 0x2142338d208e7b)) (q (w 0xa427c84e88e7f 0x13a651e84a70a56 0x31d2232c45b08c9 0xa8a3a0c67116ba) (w 0x23123a1c32b065a 0x190434647459a8a 0x2c6a3a4c67318ea 0x96417f474b8e3e)))))) (q (q (q (q (q (w 0x3323a6c86f13a6 0x2d4424d40cd819e 0x376445d40cf9a36 0x29823a7c4fd0a0a) (w 0xcb466c475190c6 0x346c4b08101085e 0x231c3a7849d0936 0x1a9c37a432d814a)) (q (w 0x18040dc8029068e 0x2a940328df319be 0xcb446482e10cf2 0x22fc2ab87511162) (w 0x168c2d586cb0b52 0x1963a288630006 0x218c5528cdf0c99 0xe9c2a9836085c3))) (q (q (w 0x17cc2f18eaf117a 0x1d1423f8aed0c66 0x19445c82e1117e 0x337405e432d88c2) (w 0x9947d68bc70b1a 0xcb42df88bd0aa6 0x16a445881a71182 0x22e446482e1117e)) (q (w 0x25c205ec74500ca 0x2f1c5c485f3074e 0x93a196c1a70cf6 0xa42f98d37074e) (w 0x16fc2f28b5f0c56 0x16a4458832d117a 0x29943a282e1117e 0x19445c867b0c46)))) (q (q (q (w 0x97c532424f90c6 0x19ec4318623049e 0x22f2127c0651172 0x17cc0bf8bdd0512) (w 0x2f41228a470392 0x22fc0d385a9049e 0x232433d886305c2 0x1d1445880651172)) (q (w 0xafc3298c52817b 0x19ec05e8343022e 0x2f603288b91192 0x1c820e4c4611ad5) (w 0xa2127c25913b6 0x70a170c66b0746 0x1bcc1ea432d8bc6 0x22521a3cc27076e))) (q (q (w 0x193645f83a38b52 0x168c1cb8dcf068e 0x194e6f48714868f 0x1b2a390c5250051) (w 0x188c4bd4347868e 0x48c34184ae8c47 0x1d460b288b28e9f 0x10c437984371e4d)) (q (w 0x105c2728028886f 0x1a0c6b94437886e 0x1d56091815e8ea7 0x19e24d80670939) (w 0x4445ff846d0191 0x13142258ea51172 0x13ec25f88bb0de6 0x1932064c437082e))))) (q (q (q (q (w 0x105c27d8d37076e 0x1d5e06488c9086e 0x22cc38680651129 0x112c236884d1476) (w 0x32446487571172 0x11a445b84c51176 0x32626d846480cb 0x105c1ec84e300c9)) (q (w 0xf660888e7e80cb 0x119637983b71e4d 0x117418787511099 0x232433c84e30052) (w 0x22dc2a1853b0a0a 0x218c23288b90006 0x105c37984c50896 0x119623488bb00ca))) (q (q (w 0x22523a8c0c91175 0x15bc45e8b89034e 0x18f43248a730bae 0x22c43118e7f1192) (w 0xf3425e81110ea6 0x218c1d386d5078e 0x231c20b86f3098a 0x3c9c23288bf086e)) (q (w 0xc9c3a143c78de6 0x2134171873c886f 0x1314225854302ca 0x22e400188b7082e) (w 0xdea232c065078e 0xd2438686f90c42 0x32445d84651166 0x22e400188b70de6)))) (q (q (q (w 0x1d42064c065078e 0x22dc06488c91d4a 0x1941e388b90006 0x2312032c4c50896) (w 0x2132064c06509ae 0x1314225846d1476 0x1943a288b30192 0x32633a83d880cb)) (q (w 0x19dc4648e2d1161 0x70a1e3c72d0ce2 0x13f479343d98bca 0x122c1c8872088cb) (w 0x129c25584390c7a 0x12f623880650ca6 0x14ec45b8e951175 0x10c420484030712))) (q (q (w 0xe1c463872d118a 0x100e38a89a48713 0x12de38c89db096d 0x50434380430805) (w 0x11dc2ac86650bc2 0x1cb446284310af6 0x1b2c46240438d5e 0x1932201c6af0e5a)) (q (w 0x1cb446284030086 0xf9432640438d5e 0x10c420180430052 0x168c357872d118a) (w 0xe4c1d186868087 0x231420185590086 0xa2021c6af0e5a 0xa321f2c5250a56))))))))) (q (q (q (q (q (q (q (q (w 0x231421881a5095a 0x2c8a0d2c6af0e5a 0x3a3418f83f90a1e 0x16340ce81a71162) (w 0x6941d383b91176 0x10c402188630956 0x444357872d118a 0x1cb44628431112a)) (q (w 0x1c6412741a58d5e 0x373c73986e2849f 0x1abc39688c50862 0x155c0d288be851b) (w 0x193c32b86550aa2 0x178433282070c92 0x218c12788b30b7e 0x19945da86d8834b))) (q (q (w 0x2f0c2b842078bc2 0x1d4a162c64f058a 0x13f436484038caa 0x81c5a984c50a7e) (w 0x22c40918895058a 0xb9c464831f064e 0x10c41b5816906d2 0x10c2df85e10cca)) (q (w 0x22dc0d285c51176 0x1abc39688c5051a 0x118c51e86d4840f 0x594426846d1f36) (w 0x1cb4462843110c6 0x171445d85bf0d5e 0x44412042c5834a 0x112c27e862d087e)))) (q (q (q (w 0x231421885430a7e 0x2b92120c6af0e5a 0x1b5443684610726 0x218c27e8a3d03b2) (w 0x231421883b90b7e 0x34ca231c6af0e5a 0x150460a8f25035a 0x1314266846318d6)) (q (w 0x23041db88bf0482 0x5a44648bd70862 0x22ec16282070086 0x1cb446281a50b8a) (w 0x16fc14688b70d5e 0x113428741ad8bc2 0x30542258f2507ba 0x11946358f1b0a82))) (q (q (w 0x81c21888c1035a 0x16fc0b488c917ae 0x6942e288bb058a 0x1cb4462828d116e) (w 0x1941ac41698d5e 0x724319860b0052 0x5a44598719096e 0x218c2f085bf034a)) (q (w 0x48464041698cca 0x4862b785710236 0x69624187470909 0x129a0d6c0791b0d) (w 0x108a0e4c11107ca 0xdaa044c3950112 0x31ac6678f251f22 0x14fc2a088c9098e))))) (q (q (q (q (w 0x89c6a484fd0a5a 0x5944c58c4f0b1a 0x10c4608a931176 0x22fc2a983b1074e) (w 0x21340b488bd076e 0x22cc71888b70802 0x21b409c811b10fe 0x11842f384f90112)) (q (w 0xee44318a3d0daa 0x1abc39688c50862 0x89e33d8c2c840f 0x1a0c120c1231cfd) (w 0x22540d388b1051b 0x98c31785e70daa 0x81c23688630e32 0x262c2f985530b1a))) (q (q (w 0x10c1d38169117a 0x231421883b7117e 0x1b52131c6af0e5a 0x1a0c43185e70482) (w 0x1abc39688c50862 0xd2c13e8c5c8483 0x218c12d826103e2 0x904458427d8d06)) (q (w 0x98c45988951872 0x262c2f982271192 0x10c1d38169117a 0x231421883b7117e) (w 0x10c2120c6af0e5a 0x1abc39688c5051a 0x1b5404080b0851b 0xf4479d886d051a)))) (q (q (q (w 0x22c413e82410c5a 0xee443188951872 0x16340ce820708da 0x17cc11388c90aa6) (w 0xe9c0b488bd1316 0x10c41db88bf0086 0x22cc357872d118a 0x9f4458424184c6)) (q (w 0x96c0dd858d034e 0x154c1dc83a70086 0x231421883b7117e 0x5a445e86af0e5a) (w 0x18c2131c895040e 0x5a445e80430492 0x10c41db88bf074e 0x11b4357872d118a))) (q (q (w 0x1642124c263040e 0x1b540c183890962 0x175c2f38db518ae 0xd8463585f30c5a) (w 0x1c6438088b31192 0x10c43182630492 0xedc45f8553074e 0x1abc39688c50862)) (q (w 0x81c2368169117a 0x60e44a824109fa 0x231421883e50481 0x11b473486af0e5a) (w 0x98c0c183d1040e 0x1b5c1d483988307 0x27b401484e50db6 0x8fc103c863060e)))))) (q (q (q (q (q (w 0x23142188bdb044e 0x232438086af0e5a 0x231421888c90a5a 0x3342120c6af0e5a) (w 0xc1a124cbd709e2 0x213412486d309aa 0x218c46082e70756 0x22dc2308401117a)) (q (w 0x22540b484311c62 0x13f4357872d118a 0x2c2131c9ed011e 0x21412d828d8da6) (w 0xb9c1d5884d0492 0x22f4460820713da 0x38c445b84610802 0x22540b4808f0862))) (q (q (w 0x98c357872d118a 0x10c40c184650482 0x81e357872d118a 0x18cc799823501b1) (w 0x218c10388bf0b72 0x1b6206cc5e708c2 0x81e341830713ae 0x96c42682f90755)) (q (w 0x18d44588123040e 0x1b9c19483270d26 0x22f443188c10dde 0x31ac44a85e70306) (w 0x5a4021843109f2 0x1abc39688c5011e 0x1ee44fb87b2840f 0x2f8417d83290bf2)))) (q (q (q (w 0x3e6c426425b9f22 0x23c23081830756 0x37f445f4263912a 0x98c12d85510aa6) (w 0x2304313861f040e 0x10c6358401117a 0x2314047843102d2 0x98a103c6af0e5a)) (q (w 0x1b9c194863505f2 0x230431685f30dde 0x31ac2f38461117a 0x96e35781690086) (w 0x213412480850519 0xbe2124c4011182 0x9241d583f90652 0x96c2dc88bf0aa6))) (q (q (w 0x22f44608c6b040e 0x10c471888b708c2 0x22540b48043011e 0x81e357872d118a) (w 0x7ec7d585530419 0xca41938fbf05f2 0x1e5c12983f90646 0x1c4139815083f7)) (q (w 0xb9c0fd884d010a 0xc1c1e941fb9182 0x2140388d2110da 0x2240fd83ab109a) (w 0x118445e886309f2 0x5a4021808f0bce 0x3641038cf50d5e 0x23c20088c1112a))))) (q (q (q (q (w 0x72421840438482 0x1abc39688c50306 0x10c2021c0430113 0x1abc39688c50222) (w 0x1c640c1843109d2 0x1cb446280431166 0xfb404440438d5e 0x14a411340438086)) (q (w 0x5bc37540898c0e 0x1adc0058d1a811f 0x1a544b08a0b058e 0x153403285488017) (w 0x5a627f81a481b3 0x129c1eb839107c9 0xee40398115097a 0x60e0788b9c82df))) (q (q (w 0x386a0d2c0f11f99 0xe9c36881c90c7a 0x69c45e85530b1a 0x21b445f8e4301c6) (w 0x5bc03c89a5112a 0x22c41a3811108e2 0x72413f88b48393 0x5bc03c89a510da)) (q (w 0xf2c2d641c988e2 0x12ac02d886d01c6 0x231433086750306 0x16e08884710392) (w 0x4a4071816f0361 0x231a02dc11100b6 0x278c093416f8086 0x72607b86128363)))) (q (q (q (w 0xcba06ec0dd0dd1 0x8ac7ea89c705e6 0x1f3434a86eb1a36 0x1c8c0a241fb8fd6) (w 0x2c0411f8a2a840f 0xfe2106c6a10dee 0x8242e94227864e 0x8ac507423f85aa)) (q (w 0x3b344b0808f1faa 0x3172047c6950a12 0x129c32c83a7047a 0xe3211ec1230952) (w 0x14540504241804a 0x20421142498e6e 0xeec46d4081873e 0x155c6d7425b8d02))) (q (q (w 0xa72131c5b50cda 0x2df2139c27705aa 0x19b406282730196 0x279c0608b7c818b) (w 0x31432d82db05be 0x19b413b85570d02 0x6d46d781f0818b 0x31400c866d0aae)) (q (w 0x9dc06082c08197 0xa82060c6810196 0x19b40ca8571042e 0x32c060838f04e7) (w 0x155c3408019018a 0x287c42740c184ee 0x54062c841107e 0x1846b240cb801e))))))) (q (q (q (q (q (q (w 0x17bc16e80c50b3a 0x32c13b85570d02 0x5dc0ba40618182 0x20fc448884e818b) (w 0xb742ce81b71082 0x9dc2ab86810bde 0xe9c2fe40cb8182 0x18634080610196)) (q (w 0xb92062c0c5111d 0x211c50881f10166 0x29c33682770d02 0x772053c55710ea) (w 0x17bc131883d023e 0x155c03080c5014e 0x17bc1c040618182 0x16642cb8179036e))) (q (q (w 0x29e06085570d02 0x96c1bf40b38c02 0x65413985750082 0x30433682770aae) (w 0x6dc5898aea8083 0x32e13b85570d02 0xe041bf8f7f00c1 0x29c2f980c10196)) (q (w 0x127a030c0f50166 0x3141d38ba3136e 0x5e444d88770bfa 0x156405385f300c2) (w 0x18613b86810af6 0x65c2ba8ab306fd 0x16642cb81b70702 0x50c060866d0aae)))) (q (q (q (w 0xf52053c68100c2 0xe5c1c0856f0c2e 0x50c053825b0bde 0x304336855700c2) (w 0x1a041e188da80c3 0xe843018010814f 0x13f417440b386fe 0x196c1d286930dce)) (q (w 0x15d40cb83ef0706 0x1040f886ab0166 0x165c2fe81b50be6 0x19b413b86810b3a) (w 0x155c03080a70182 0x1062d88061076e 0x19b404b88cd150d 0x2274052889e80c3))) (q (q (w 0x231400188b8812f 0x70421140b3916e 0x31626582288183 0x32e26d84e70069) (w 0x5d6335839707b1 0x271a0dac10f1eb5 0xd9c35f821f080e 0x7765b98c0f06d6)) (q (w 0x28a004c2c70011 0x13da051c3af0462 0x7e435c42298b66 0x346a0fcc2f306ca) (w 0x6e2118c9610456 0x1124340805d0472 0x58202ec5970b36 0x197401042398276))))) (q (q (q (q (w 0x98e386847c8043 0x2b7a139c661139d 0x45c219428d8cea 0x8a62bd8228858b) (w 0x722064c5250191 0x45c1a841c981f2 0xb6e23c86d0858f 0xd12030c33f00c1)) (q (w 0xd043aa42dd8cfa 0x262e3800885bf 0x3dc2051c0530145 0x169c13242e58b92) (w 0xba61f6844684cb 0x15aa03ec66b00f9 0x7ea0edcf2503b6 0x30240ee41fb98ce))) (q (q (w 0x234470a88e683bb 0x1c4c46c42f9924e 0x6fa17dc5cd0b96 0xbc41c384810346) (w 0x178c06082888347 0x10436288c68183 0x30243a3433f814a 0x152a1a2c483090a)) (q (w 0x13142a343478e46 0x13f4284850b068a 0xcfc34a8efd019e 0x11a400185a30d02) (w 0x151a19fc5570ab2 0x11a40c5834b89fa 0xbec34a8efd0af6 0x120c26584c5067e)))) (q (q (q (w 0x36142eb81c286a3 0x168c067818b0c7a 0x24442ab857b0006 0xb3c20281c286b3) (w 0x7dc0e342cf8c7a 0xb2410d819d0f4a 0x185403184150b32 0x3efc46541c78bae)) (q (w 0x84c2f98ba30552 0x71c2b9819903e6 0x18ec7b3849f059e 0xbc01289930b5e) (w 0x207c3f6801f0002 0x1fbc3f58a37098a 0x14241a287b307d6 0xd441c3835909fa))) (q (q (w 0x156423480030b46 0x1a5477e85570af6 0x6488833f05f6 0x14241a284c5068d) (w 0x132c555402589fa 0x4012818b06b2 0x1a5477e82fb1222 0xcfc2bd855908d2)) (q (w 0x9612485468003 0x2942348483098a 0x92017c3870726 0x20f41d982250182) (w 0x11a44ef89011efe 0x60528001005e 0x2944808f831079 0x147c1d9805c804b)))))) (q (q (q (q (q (w 0xcb2017c4690c06 0x17bc012405d8726 0x400185a30aae 0x960cd818a8003) (w 0xd1401284c50695 0x3bf436e857b08d2 0x23a0ccc9110d2a 0xfa452e8d850406)) (q (w 0x156400089110332 0x34bc24140018af6 0xf8c2658a5d1b0a 0x441c086f08333) (w 0xbc5f7801b002e 0x2e42ab80030b46 0x13bc06040018002 0x41c9805d0cda))) (q (q (w 0x1a9c1e0400188d2 0x14542a3402f8e16 0x4060c4df08d2 0x3bf448883448003) (w 0x71e14b8d1a8337 0x25240fbc5a91159 0x84e05280030002 0xd20fbc1f70005)) (q (w 0x13145d5422584c6 0xe1c1c98483006a 0x71c1d38f7f060a 0x84c06080010936) (w 0xc120e3c0030b52 0xd1477e86951bfe 0x2c6403983c5084a 0x95c24183871efe)))) (q (q (q (w 0x168c24b8199038e 0x84c000855908d2 0x1a540cd41c78006 0x95c6ec870b060a) (w 0x664000800309fa 0x62a0cdc2130ab2 0x120c05d84d3084a 0xe9c7bf83870726)) (q (w 0x15640cc819b0936 0x71c4a182130182 0x349c0cc40018002 0x30600184cb1b0a) (w 0x66e0018001028d 0x71e1a28d2714e5 0x9427e8547098a 0x30434a89111dfa))) (q (q (w 0x66c2bd84690006 0x16ac45642138dba 0x356c2a24249927e 0x18a47578421074e) (w 0x1864300870b130a 0x29423f82490426 0x423480030b46 0x306c42140018336)) (q (w 0x1aea0cdc3810706 0xa62109c6970966 0x39c727425781de 0x6be2bf81ae852f) (w 0x18dc15381f9033d 0x70a0cfc27104de 0x10b447841c38742 0xac40cf82b483f3))))) (q (q (q (q (w 0x10a468d419f864e 0x8c44e426f8856 0x16544fd4271915a 0x194432c84a71d22) (w 0xa9e296810f0ea6 0x18fc353805d0141 0xb3e29383788553 0x282110c5150441)) (q (w 0x153428a851f09de 0x14cc20884690a9e 0x16a40d3896685f7 0xcfe24386d4865b) (w 0xd1e17d800112b1 0xca4025835f1209 0x131c2668f2d004a 0x165c2428ea90be6))) (q (q (w 0x12741d380511dee 0x155c02088c7143e 0x15ec34088ad0492 0x141400185a312a2) (w 0xd1c499895912ba 0x7dc4ac4025854a 0x96012804b9292 0x39e44a4857f0935)) (q (w 0x9446f83270e72 0x257428280030b46 0x961a3893312b2 0x2a2c09b82fd118d) (w 0x223c1bb837b05ce 0x168c165831f115a 0x24cc4ac85050006 0x298446f804b068e)))) (q (q (q (w 0x2574447802511ea 0x187c12e8f2c804b 0xe9c17f85970be6 0x223c340860f143e) (w 0x1c94499895d0b46 0x25242ab8347004a 0xc12488ad0b52 0xa24050404b92b2)) (q (w 0x54c0a781c1027a 0x1fa42128337098a 0x35c76582e71eda 0x231c395813701a6) (w 0xb2c195824912a2 0xc2d185a91292 0x127450f80511e9a 0x1414456804b11be))) (q (q (w 0x25641a3893312ba 0x14433686ac80a3 0xb2c18f8249111e 0xc2d185a91292) (w 0x237c4ac895d115a 0x9439289330096 0x38441e4025868e 0x15fc051404b81de)) (q (w 0x3fc77d8821093e 0x3a4420a40518006 0x126c27e82a90342 0x155c3788df3074e) (w 0x16a44a486790c02 0x168c01288ad0492 0x1bba012c9590006 0x1d2432285f30116)))))))) (q (q (q (q (q (q (w 0x24cc28280251386 0x3b2c20e408b868e 0x15e2050c2690b0a 0xdb46dd895d0656) (w 0x24fc0c0826912a2 0x378407f8185030e 0x22b401282691c16 0x1c7c4e940a3918e)) (q (w 0x23d4177819081ff 0x223c4a882e701fe 0x4de06b8735146a 0x22b4012836d0526) (w 0x28c46382691c16 0x28e45681a71df6 0x53e13480d50525 0x24cc27e85050bd5))) (q (q (w 0x3cb20c0c025068e 0x3b0c2cd895d0be6 0xd1c499849b074e 0xab40c080250b6e) (w 0x25240c0849d033a 0x9a409b82ae830b 0x940a781850526 0x25240c082690b0a)) (q (w 0x50209bc8c70146 0x61c49f8dc90d52 0x252409b817f0e52 0xd1c49988c70146) (w 0x2c7a051c8ad004a 0x1e443241378ce6 0x4b6751812d04f6 0x20f403985c3188d)))) (q (q (q (w 0x4b423f80ef01c2 0x127424d80fd074e 0x28c0128685130e 0x3f473180a281c3) (w 0x25743388b1081df 0x24cc07080ef1dc6 0x943428987068e 0x1a6c4ae40e18146)) (q (w 0xd1c49980e10a0a 0x18043a040e1804a 0x149c37b40ef8e0e 0x164623412d8d4e) (w 0xb040dd812b1626 0x2cec33b810f1b6e 0x2a5404589c30c8a 0x38446f847f136a))) (q (q (w 0xf12012c0250b86 0x196459240598b72 0x4c415b808b8306 0x1d3c2fd40e18256) (w 0x11dc33f8525095e 0x3820a7c5570283 0x3a0a070c66f01e6 0x944928181822a)) (q (w 0x24920c1c0e1122a 0x60c02580251b3a 0x315a025c0e1122a 0x6d445840e18b4a) (w 0x3e244364183916e 0x22dc0d8835d00e6 0x74c0788e04830b 0x22f20c2c8b7030a))))) (q (q (q (q (w 0xf5c2df83a71712 0x1c8c26e41a187be 0x1414264800a8383 0x74e28282308017) (w 0x31e2878181018d 0x1c2c0a2803301b1 0x7de2dd8dcc8067 0x22e20ffc26103fd)) (q (w 0x133c55442318a36 0x22ec396805b116e 0x14b413a42498e06 0x1a143a288b30e5a) (w 0x16dc1b8425d89fa 0x12ac32c82bf046e 0x19d408b82c71b06 0x2c8a11bc25d1162))) (q (q (w 0x213412ec3b900f6 0x22cc431824902ca 0x1c0c45d86850e8a 0x129a11bc2370946) (w 0x2864436424984ba 0x11e40d683b90daa 0x218c25484a71cfe 0x19d42e1811104bb)) (q (w 0xfdc27d4237846e 0x191437d426187da 0x141434287451166 0x8dc45c87031176) (w 0xf1c34642758e5a 0x1a143a288b304ea 0x23242e187031176 0x8de11b88b90d36)))) (q (q (q (w 0x361213acf0f195d 0xa2641583eb0bba 0x3b6a149c7231375 0x70a154c3bd0a2e) (w 0x45c3a98d190c86 0xa4431851b0bc6 0x1a0408b85110552 0x2d5c43641c39176)) (q (w 0x6c427581d9157e 0x43c2d888b70aae 0xa6c43642a98d02 0xc7c07880e30cb2) (w 0x14544b0839d05c2 0xaa427e89750a3e 0x22dc02188c71192 0x22e411b88c50002))) (q (q (w 0x341a071c8bb0386 0x6d405981170a36 0x231445d80e30d96 0x29c43640e3846e) (w 0x16e45e58b370caa 0x8dc059810f0672 0x22e428280ce81e3 0x2cdc12d886d1796)) (q (w 0x3c42d186cb0aae 0x38c4648681021e 0x33e0b78237118a 0x9fc0db835d10d9) (w 0x258418f82bf0576 0x38c45c85050d02 0x33c02d8431118e 0x43c4648237118a)))))) (q (q (q (q (w 0x16ac0da80b2819f 0x38e11b88c5112a 0x3c63288d5b0df9 0xbc3858af30051) (w 0x29a452640298c02 0x155c335817503e2 0x3bf2017c5b50abe 0x140c37e81690d26)) (q (w 0x22dc267849b09fa 0xe9c45d80f1005e 0x37cc30086f10052 0x1a0446088630b6a) (w 0x10c446388b9019e 0x22f42ab8237118a 0x1804519402981c6 0xa409180cf0d02))) (q (q (w 0x1b7438680bc805f 0x33c296802e817b 0xa606783550052 0x2ef2017c2a71191) (w 0x303c2428553026a 0x22f444a81a11e1e 0xf2434a84cf003e 0x231c43683cd0b7e)) (q (w 0x10c68b825d035a 0xa445f88c110c6 0x8dc462802f0d06 0x1d4c79d810f094e) (w 0x22ec11b847f0166 0x1444431833e805f 0x1a0c087802f0572 0xbe11b847f0166)))) (q (q (w 0x59429f84cf02dd 0xa46ea827c819f 0x2b40ac846a81c7 0x214690807101c6) (w 0x22ec067884d08ce 0xbc27e851b07ca 0x8dc23f80290166 0x8dc46283a3021e)) (w 0x17c029117e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,66527433515093),(2,1013422629388877957),(3,9445602264933595562146),(4,4021678473083544305710),(5,314474552821496189809985060916),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,139104664338552),(17,139102516093015),(18,138546787311701),(19,4686035998007800537120),(20,127005875404852),(23,824257693560086580),(24,563003284902903825),(25,1148541614333263924),(26,119860593524776),(28,936857034120347781),(29,127557980176517),(31,120960574595205),(32,127008962437301),(33,16980017204),(35,14315123785353289572356),(37,16912916604),(38,164713947643010271641226181265045783388164),(40,36573216159660210968133651),(44,1049456374747553926),(45,118211795648564),(46,134155922612429),(47,90713400713236),(48,8449478085502700003490),(49,69827377856572),(50,121510062096436),(51,423386198359572501),(52,1573027),(53,981897982156128310),(54,136349576364152),(56,114358941220999),(59,387322213545590788),(62,8560320695476474642612),(64,71334740884036637108084869),(67,16980287528),(68,140204712845519),(69,1098995419214585989),(70,9003002016997143920788),(71,2576175536713881254364135654137900),(75,139102583947304),(78,1335399),(79,1098999269652971668),(80,1012665480980766080012057485353),(81,9297969729258100793399),(82,16979255381),(83,8560329705974398378119),(85,936828446482432135),(87,140200551743650),(89,9150548947440507879476),(91,155035032051733),(92,15503483006),(93,1035947774888738918),(94,9408708771281705009193),(95,134702926627003),(96,563016479982411861),(98,563001636575420442),(99,118209580007440),(100,16711901399),(101,1013431426489106472),(102,42208100642531451327938504698673660059),(108,1153045214564614196),(110,38387896273771601955930159),(112,544994935452770372),(114,103366240944275),(119,9408961001457939103841),(122,125906363785349),(127,136902151209122),(129,1148517422460141730),(130,25995041347460474903633926),(144,73753182904656193365139607),(150,1153061708849963198),(153,571992890495377446),(155,16712106215),(159,1126021967399051411),(160,8560329705974667075782),(161,15369674915),(162,140752589594829),(163,126459139006569),(167,8560329707623934517446),(170,1787976884513071108),(181,77077212192565436492202119),(182,12147933320),(183,12080611380),(184,1035951067718557792),(185,66498778860209895488528425),(190,2039971),(192,1761415),(193,98961684086836),(194,12080283700),(196,1335416),(197,32040297778966558713430092),(198,14765695172),(199,262473513614020486333089488900),(200,14905446628856175190060),(204,68726188367957),(205,7932829615108083712054),(207,314474552821352054827612553220),(209,574473393843658247406673633301),(210,120960574365829),(212,139101174259764),(213,17114800343),(214,116009349562505),(215,2129868431410723715891493056167940),(216,82472499576884),(217,140203236565207),(218,1745079),(220,100067236438150),(221,126455515504774),(222,126456052375686),(223,563009333223759925),(224,15101255873),(226,292763115857379348),(227,314474552784580183114539188300),(228,117107988676660),(230,67623992074276),(232,1067456477390913684),(233,572025878663061551),(234,15033884768),(235,127008962699430),(236,14899970195),(237,262470492148165809932731891761),(238,309512818435974972918651650080),(239,4990047236500343779694526687797298),(241,1099003666021966005),(242,3210048751039437512708),(243,98531513050719486512644174),(245,1787975784867209222),(246,77380661344279578776363170),(247,1040457418943701096),(248,102266259734690),(251,1121523315238371524),(252,69827377619015),(253,314474552378742799696000426038),(254,15101239492),(255,102266460979345),(256,563000534983155748),(258,37782953708079374922121269),(259,123709353992385),(261,486445391383273513),(262,633902378470275654318923940002),(264,68726053888055),(265,68725852823612),(266,123708011634850),(268,1148540514352070696),(270,1228947),(272,140752589643989),(274,1148537765438693416),(275,4685909879623900274705),(276,1121527164602982526),(278,9335043388883439091857),(279,126455716831369),(280,1013432523785158708),(281,9003056068993060839629),(283,16711581748),(284,122058542899342),(286,609133602644351443406569668711),(287,105016045478050),(288,1459212463857246217),(289,8781505959233355653262),(291,139100905013300),(292,999917325649100945),(294,65894242622850079749456006),(295,1139536612759576738),(298,572024229798092847),(299,103366241058949),(304,1135030266232471759),(305,17114456257),(306,463926289976598566),(310,114362498449553),(311,69827377635407),(312,558512880086581288),(313,140754200207543),(314,20771662158013924806109589873562845249),(320,8191322743263783567505),(321,8191178622027722571921),(323,1148554810553598177),(324,1010196854899893411803036221484),(326,136904768676021),(329,15101296833),(331,134155184283795),(332,103366241058964),(337,32038895677780574549164076),(339,17114521783),(341,4686035992509705363511),(348,15101255878),(349,104465886920854),(350,9408947481311798935702),(353,1107989974220185750),(354,100615448461398),(355,1121523864994103479),(358,46731727372293),(359,140202430939286),(360,140203236565158),(361,139649050722388),(363,616568497541970713639300284513),(364,127558852305022),(365,135254360244371),(366,9408884439711967797410),(367,999917327729746074),(369,17114554581),(370,4095636594410358423596),(372,9187519005579833639119),(380,76774685616783690067050544),(381,138555177050236),(383,106115557081250),(384,1144014365272825896),(385,103915996954786),(386,1144040757646008425),(387,139100905914530),(391,1148553159809441954),(392,69825297080375),(394,38387859348739562897072169),(395,106114683756605),(406,4464575975085928947734),(408,32947139744644019507281964),(410,140202632241302),(412,127008023134391),(413,106115691282594),(414,20771337609743962300899133998844182560),(418,37782621626152553066119244),(422,14295670947),(423,1148524020133961863),(425,136903426236500),(430,14295416965),(433,118210252169311),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(469,436884902009708561),(470,94295447471459179536552369613503823436279214114177062),(479,122060220784775),(498,1004420928095289396),(499,134705074331846),(501,1837526928123871308),(503,923326993851793540),(505,5192923331761572231898179614187561),(506,932334193106534532),(509,986377388634980484),(510,9445872513900546457788),(511,119860593524899),(513,124809469681847),(518,6530823023408126959654),(519,139103590449315),(521,135252682399907),(522,74357719601440902302056622),(524,135802438254779),(525,1139532216055480360),(526,454892702778335252),(527,963869836059918422),(536,1139528365549494324),(538,262470492037476325645896499244),(539,38387305766268418042265644),(541,1076480171736342663),(542,1108003719927685270),(543,1144045712428294318),(544,117110606307506),(545,9334710100518767632471),(552,139102583545977),(553,1121496924207546530),(556,127005875339414),(562,14430027871),(567,990909028627521669),(573,15503843494),(582,120960574849172),(585,4612140932571314167849),(586,34088551882774),(588,1117018066275606614),(595,122060220711062),(598,123709488226454),(602,9335034403677772824780),(604,135255434215631),(608,1076430138319315031),(620,1153060609405583580),(624,138003139313814),(630,999912929481638033),(633,7932987261437885997188),(648,1108009218089869462),(666,1013432525530955909),(667,125907034874034),(670,562985691240636452),(682,122058744193205),(686,4612176966318350024741),(690,1212432),(691,562979093835259945),(697,1062977070777794724),(706,51682885427207),(707,122060220711091),(708,9371513496330056687701),(709,563000535318700068),(711,869295345410384034),(712,38387490413869084560539692),(713,1121523314164293729),(717,1071984270166769830),(719,122604070346862),(720,127008694264004),(743,3579091739246523310141),(744,130857387729111),(746,463926291520200745),(750,1639370194458083372),(751,17181941985),(760,1135037413527748780),(767,59927746158624),(770,16711950558),(774,20771337520602607069576071153784602628),(780,1144039658134380649),(781,65894242622850078675615876),(786,120960574783635),(836,17114800359),(837,1040437629076996243),(839,17181909224),(840,1098998719897550996),(845,2089209),(846,73752887581088085536284834),(847,1026943868463816800),(850,463901001746030614),(856,1139538264443338916),(857,1139516821281841314),(858,139103053660200),(862,123709958037712),(864,9076897063191639670932),(865,1130504121851306078),(867,15503482966),(869,1026919679208005684),(870,563003285440143392),(871,810728206470512692),(874,981902929958592674),(875,1153060608667254972),(886,617050326775963686),(888,140203236565190),(906,968372886065676340),(915,571987392802971689),(919,1139544861513105604),(920,616564265711283714835000279132),(921,1751958533056086060),(923,15101296847),(925,81919790981188),(927,13758750865),(932,1121527164670107745),(933,16711999681),(934,17181450402),(935,999917328870719671),(937,122060220809399),(943,3350805),(953,3318043),(973,1769972931565568044),(975,1783483730447679532),(977,1819512527466643500),(978,1842030525603495980),(986,1769972933713313868),(1005,3318085),(1013,1824016129241759820),(1032,70126220951342272520568966),(1041,80273342496875),(1046,80273342496808),(1049,1026900988382969956),(1052,954843394345042004),(1053,864771401797632064),(1054,1134987379439861884),(1055,1143994578694602878),(1056,963850593599782998),(1057,819735405523927094),(1058,1035908187637710950),(1063,1008886589873487968),(1065,1499157),(1078,810728206269186100),(1080,1098994319703179412),(1085,125908511531156),(1087,16980222145),(1096,572025879535558743),(1101,89618654216292),(1150,3984965149812410720297),(1151,3837377668281373466665),(1155,1116972980930379896),(1156,125908377272456),(1160,69827377684559),(1181,574473699359187608764872269960),(1199,56631359103055),(1200,69827377741886),(1201,95118830026900),(1202,14429618321),(1204,563003286044123168),(1205,1117012568181407864),(1206,131401304367238),(1209,67624126308374),(1211,1148557009912430812),(1214,17114521810),(1215,10134519894),(1218,77380550686333686760734924),(1223,1148548761964495038),(1225,140752589668572),(1232,17114259637),(1234,127008023134358),(1235,135255031472338),(1236,139102516822221),(1238,120960574963893),(1239,15101255815),(1244,14295867540),(1246,30240126828564),(1247,136905774579798),(1249,136905574121655),(1251,32039854985043497118449708),(1252,140202632290487),(1257,140750441906338),(1265,9999908916),(1268,1121523315976626358),(1269,2040033),(1270,140754468577468),(1271,16980041909),(1273,125909182636167),(1275,69825498669118),(1283,32989040254996),(1284,10067542161),(1285,69827377725500),(1289,572025878327337013),(1290,133),(1295,69825498636358),(1296,16980582631),(1297,33551602663466231273193518),(1300,2398355985748178935849),(1306,32989040255012),(1310,16980336855),(1313,34088551882790),(1323,68725986992148),(1324,109409930584151),(1329,1153052362061512877),(1330,9408947485158948569250),(1333,562985691106377760),(1334,135254628819094),(1337,69827377856604),(1338,4686035998007666155573),(1339,118210453495989),(1341,122058542899350),(1343,563017029805252677),(1344,1098981675453816996),(1346,563017030140862524),(1349,106115355779234),(1351,68726725247027),(1353,123709823836368),(1354,141303955308668),(1358,140200686035106),(1360,69825297104947),(1362,1148544911525945506),(1366,9445881522749001547966),(1367,30240126844950),(1368,139101174423714),(1370,572010485164728352),(1373,936845491127328910),(1374,563000534983155732),(1376,1144031959606616104),(1378,14295687315),(1381,114358941237381),(1383,623988277804311466755734274188),(1384,563017030409134125),(1386,136905708339413),(1387,16980287698),(1388,120960977436820),(1391,136905708339381),(1392,140204444541154),(1395,1098996520874180756),(1400,140754200477925),(1404,140750441865391),(1406,136905574113505),(1407,990895283725566097),(1410,118210789040275),(1411,1148517422661386385),(1414,123709689569415),(1415,869298093988085922),(1419,117107988676648),(1420,127558449922184),(1421,17181909223),(1430,8191223664072517992500),(1431,17181712591),(1432,140752589553869),(1433,9076834016645281628337),(1435,1228933),(1436,1098999269653364869),(1438,16711999717),(1439,16711999713),(1442,15503909074),(1447,1148524020133937318),(1449,1153060609606852796),(1451,9076843046387410083975),(1453,117112082825397),(1458,118211795779765),(1465,563000535318634528),(1467,16711999701),(1471,1044962121102721159),(1481,14429905059),(1484,68725181653069),(1488,1499284),(1489,69827377872958),(1491,134153372082354),(1494,8117526758669507674244),(1495,100615448461352),(1496,824257697989820468),(1507,495452590638030889),(1510,14429888659),(1515,572010485097603104),(1521,125356205187204),(1522,3837386691973973729321),(1523,3837386693623241170985),(1524,990909030104211589),(1525,981897982156210240),(1532,140200686092464),(1533,106115490046128),(1535,14899929223),(1538,38085074315869460290191404),(1542,118211393142934),(1543,68725651284027),(1554,3911115112128344326160),(1555,127008492937429),(1583,968378385771675814),(1584,1139531666433941652),(1589,69825297129531),(1594,9187550532977523703905),(1596,139104932896988),(1600,108312969494662),(1604,127008023158934),(1609,140203236507863),(1617,113811265822860),(1623,32947139744651717431099436),(1632,981902380337037398),(1633,1153027620096893104),(1635,563005484933161020),(1636,118211594346631),(1637,562985691509088288),(1639,2576128491365168170659189591752748),(1645,563017029805285453),(1646,463926292258414633),(1648,1026941674273022100),(1650,127008023117960),(1652,113809185407112),(1653,140204712960181),(1654,572025878461554743),(1657,1148554809681100897),(1658,14942434715138039472204),(1661,563003286044188704),(1662,1004420928095387712),(1666,134153372082339),(1668,454893802491289620),(1669,74357498236005667501949062),(1670,626471413061253009550160543838),(1671,127557309087877),(1672,8560316187478465282246),(1673,9445881521099197178046),(1674,1148524020133937302),(1676,8523395679379461947524),(1677,69827377872990),(1678,9408974512256620175567),(1680,114360954527884),(1686,4021840609817492029444),(1690,292766964148076561),(1692,1148553160413692102),(1694,563017030878896181),(1698,2040001),(1702,80273543823400),(1704,1482885),(1707,10134519848),(1708,9335178535360133865692),(1712,140202833854684),(1713,85221144821800),(1716,1044961020786016365),(1718,1107986125593673863),(1719,968356942006222888),(1720,16980582646),(1725,12147892357),(1728,824241754668605480),(1732,657605269384118312),(1733,83022859804712),(1734,135),(1735,454896551270432809),(1738,16980582615),(1740,141304223236136),(1741,1212551),(1742,1761428),(1745,8412674663849934356612),(1746,9003038028203050565764),(1753,10000318504),(1758,10067517573),(1759,68726255427661),(1761,9076834016645281652910),(1763,140204712829121),(1765,15053020599040051159118),(1770,126455716831366),(1771,1153051262550024368),(1774,68726724984891),(1776,463901001544704022),(1777,14295728309),(1780,14765695109),(1783,15101313244),(1788,17114521813),(1789,67076786413621),(1793,1153060608667254977),(1796,125908377288852),(1797,56630687752199),(1798,140754602811582),(1803,17114800372),(1805,1098995421161300116),(1807,1121499673456427156),(1809,1108007568553951367),(1814,4686035998007800373303),(1816,139102651064525),(1817,16980304085),(1820,10067542151),(1821,1228821),(1823,9933299847),(1825,15369674899),(1826,140754602959063),(1829,125908847075476),(1830,125908847075509),(1832,9445804952206936891567),(1835,114362498449541),(1836,1071984270166909094),(1839,1108007568822427783),(1840,463926290647785513),(1843,16711868597),(1846,68723436593188),(1850,125908377288885),(1853,68725986992196),(1854,9003002016998419103892),(1855,1108007568822427798),(1858,1499271),(1863,140204712960220),(1870,572024230267854903),(1874,572010485164728400),(1878,562985691710398496),(1880,981901280825409620),(1882,33539064520742),(1890,314468809833471633321831620652),(1891,73753182904656193364852908),(1897,612541232543621205),(1899,563017029805056045),(1903,563000534513369133),(1904,1468229559052197894),(1910,15101239489),(1911,121504558719036),(1916,2535563673971069091792498601279492),(1917,47832447107091),(1918,68727664713805),(1923,136903493566660),(1924,3209981195393813356548),(1927,563017029805154349),(1933,53332622811168),(1944,1008926177124515936),(1948,4058752127205888016406),(1949,122060220588179),(1951,118211661512887),(1956,14610298741271156154444),(1957,16980582583),(1958,51682885427219),(1959,572025878663061566),(1961,188437),(1965,1745046),(1967,81917307691044),(1971,32040297760945562395926534),(1974,3763487110841554223108),(1984,1212563),(1995,135252212596902),(2001,17614380569782094230370428678681182212),(2002,572024229798355023),(2006,3837377684775725506565),(2009,125359091097781),(2020,127558449938628),(2021,127008694124740),(2026,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2572454 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c4b084fd0d79 0x16c11b88c50862 0x6c459b86ce819f 0x43c01788b7158a) (w 0x134466d853a805f 0x37a45d88f5a81c7 0x231c26284cf116e 0x8dc46284970862)) (q (w 0xd0c79f875281e3 0x91c38c80068247 0x22dc09d84cf118e 0xd04431805b05be) (w 0x22e2003c02f1166 0x21fc46340f181e2 0x1c45b83e5099e 0xbc45980f100b6))) (q (q (w 0x22cc2828b2c800f 0x22ca078c4fd005e 0x7ea09ac02f1392 0x1a5407186bb0016) (w 0xbc15288c104de 0x56629d8043118e 0x232444a80bd0305 0xa9400380f102b2)) (q (w 0x4d2003c02f1166 0x17dc00440f18a5a 0x346c4b08a730d76 0x22fc07888c90d2a) (w 0x16c45b84cf0052 0x231c01780071172 0x1c45c83630086 0x1e01788b30682)))) (q (q (q (w 0x4bc1bd822f0575 0x263918341021e 0x22ec01788b30052 0x29ec5454007800e) (w 0x2f9c45e402986de 0x11942df88bf074e 0xa431685a30b72 0x1bac2f984fd13a6)) (q (w 0x218c03284371746 0x1adc10185d71182 0x133c34a86bb05ce 0x232445888c70222) (w 0x22ec00388b7017a 0x2ffc0ec886c8053 0x2cdc21b86eb09fa 0x44400388b11182))) (q (q (w 0x1a5435d86b70406 0x232401488b7099e 0x231c45b88bb017a 0x62a014c8950086) (w 0x1a544888efd0182 0x2cc05185050b52 0x232401488b90862 0x22ec45888c1017a)) (q (w 0x231445b8007112a 0xe9c0f24029846e 0x22fc464802d0de2 0x133c71684850906) (w 0x2cc05185a90d96 0x22c445b88b90862 0x1c11b8895118a 0x1b2c0d988be805f))))) (q (q (q (q (w 0x225411b88c50b52 0x18dc78783ac80b7 0xacc192842f0b02 0x3d4c79c82b5065a) (w 0x231445988c1090a 0x69c45b84cf046e 0x324c45f80071162 0x232402d88950a5a)) (q (w 0x1cca02dc8b3005e 0x89c0634065864a 0x1c44a88b100b6 0xa40b788b3005e) (w 0x11fc0c240299176 0xcc014c029005f 0x22e428c80d88067 0x231401988b70002))) (q (q (w 0xce014870b046e 0x3f438a801f033d 0x16e00388b11182 0xe9c1db8315117d) (w 0x231428d805b094e 0xa400388b1046e 0x445c8043118e 0xcc4648029116e)) (q (w 0x10e44a8237118a 0xc9c0148469019d 0x232402180071162 0x1052003c8b30066) (w 0x8c2019c2e50436 0x36401788b70002 0x1c11b88c50e46 0x93c34e40078052)))) (q (q (q (w 0xdf4014c30d0cd2 0xbe43b830d0e32 0x1a021c08b1759 0x16c420a405b953a) (w 0x28e33c86010aae 0x2ce1bd858f1665 0x123a05ec40914fd 0x138c56c40c78cc2)) (q (w 0x22e337808a819f 0x36628289110315 0x3c649280251229 0x4d60528a570049) (w 0x1ddc0b3844f0bb9 0x5663d287331056 0x59e2c281eb14ad 0x209435b8efd0bb9))) (q (q (w 0x1a54282856702ce 0x3e8a0b3c4cf04d2 0x1bac77d80d70656 0x61c0d385a71a12) (w 0x287c7708ea482d3 0x159c2c287e902d2 0x1a5426782690142 0x102c69640a18a0a)) (q (w 0x3b7c10086bf0ac6 0x133c55e80d70906 0x148c73f416984d2 0x11140ad416f8cf6) (w 0xedc687417582be 0x16400241838b72 0xfb400680791632 0x14d2002c1c1072a)))))) (q (q (q (q (q (w 0x11a4391854d165e 0x443b4005800a 0x1e610a805990e6 0x61666080011d61) (w 0xdfc1c08fcb0011 0x261ff80170036 0x368a00dc723165d 0x6c004418b84ee)) (q (w 0x2426d82928013 0xf52004c00500f2 0x49408e84f30702 0x260e080088037) (w 0x16408f811907dd 0x1a2c0dd4079840e 0xdec15d83ef04be 0xd043918e8515f2))) (q (q (w 0x704103807900b2 0xdca002c0050012 0xd04087845904be 0x1660f682dc8013) (w 0x2fea03cc7c7065d 0x10646e141198616 0xc2c08c82591516 0x1043368d050682)) (q (w 0x64c12b4119800e 0x278c29b8ce0823b 0x47e00384c5099e 0x4964b083171415) (w 0xb9c545811903c5 0xb0c31e8a0b024a 0x1c1a082bb02f2 0x4660038277023e)))) (q (q (q (w 0x1c08c84fd0aa9 0x12e003804b021e 0x243c079835d0315 0x243a079c69f0006) (w 0xb0c001864b1cea 0x3cc020806102e2 0x29dc48c406190f2 0x3544427406180c2)) (q (w 0x12c03081130212 0x3752002c007000a 0x2a02025c375154a 0x18648b82d30cde) (w 0x3ce18280410c31 0x3cc0018a77124d 0x12a030c30b00c2 0x1c341a78b4f0826))) (q (q (w 0xc2c030867d0686 0x160038277000a 0x1c6418680291985 0x1600380050352) (w 0x21da014c6d5095d 0x540bc844318be 0x2ac400c817b001e 0x1e6c03c400f8682)) (q (w 0x5628281d312c2 0x258c2b8821703a1 0x12e17d89328033 0x4c2030c65f15f9) (w 0x1e9203cc12b1b02 0x131424940f385e6 0x754469410982e6 0x18043278d128227))))) (q (q (q (q (w 0x46c421411995c2 0x44e59f81128237 0x1ae22b846100d5 0x210a08dc0570235) (w 0x12ac32a847916ae 0x1ac67281830236 0xedc2db86730a4a 0xf9c346411b91a2)) (q (w 0x19cc46883b70236 0x2b54467411b8b6e 0x19cc1ea83871cf6 0x29642db811300d6) (w 0x44c08d8cf311c2 0x4962258ea4823f 0x133c50f83a71a22 0x3b40634171919e))) (q (q (w 0xfc40b8847309c6 0x16dc67988e1023e 0x31e08d8113167a 0x2cf434482e90a61) (w 0x125c03581130a66 0x1ae5bb80c70236 0xfc4344817111c1 0x2cf408d8b7700d6)) (q (w 0x237a035c1130b6e 0x166a035c06b1442 0x7da063c603077a 0x2fac30e883b072a) (w 0x11dc63a80a70972 0x44c2db86730caa 0xedc5828b1b0e3e 0x18743a440a780d6)))) (q (q (q (w 0x29c664883b1a1e 0x44c2db83b7160a 0x29e58d871f00d6 0x29c3a484c111cd) (w 0x1c4447a81130b6e 0xb1a053cb1b0e3e 0x19cc4e1811705ae 0x46e03581130b6e)) (q (w 0x29a00dc01b1349 0xd4c331800714ea 0x1ac09b81130cc2 0x1c44035801b01e2) (w 0x31d430e86610c86 0x16dc08981370c82 0x6e58d871f00d2 0x6c68785931f2d))) (q (q (w 0x1874322806b0ce6 0x44c09b864118ea 0x2af200dcb1b0b6e 0x162400382f110a6) (w 0x2ddc08d8353124e 0x16dc035867315be 0x6c47b8113152a 0x6e58d871f0e0e)) (q (w 0x2502035c663026d 0x6c134841d167a 0x29e457806b000e 0x185406680191d8d) (w 0x197c2ab822915e2 0x16ec00d82a50ce6 0x2942c580248033 0x1d2c47b40cd8b12))))))) (q (q (q (q (q (q (w 0x25040c380cd0227 0x29405380d30032 0x1c457847f124e 0xbc4089401980d6) (w 0x250400d82691b1e 0x1c00c893500c2 0x29401288af00d6 0x19545a24019924e)) (q (w 0x18600d82a513d2 0x1bc1c140198032 0x245a037c1291b7a 0x39f200cc01916ee) (w 0x13fc24e40a78cc2 0x44e3448018819b 0xac4157804f0209 0x2cfc474404f84d2))) (q (q (w 0x41600d8019064e 0x1d2c082831f0231 0x4163a581050e0e 0x19cc56f8a29000d) (w 0x23a400d88a1020a 0xca082c5b70e96 0x195c74e857b0be6 0x3ac48c8e1f0556)) (q (w 0xbcc1758007051a 0x16dc08282e705e2 0x23a415286730d2a 0x1a2400c801b0e96) (w 0xcc510804a8067 0x12e1788a288067 0x1832019cb3f0065 0x466147810585ea)))) (q (q (q (w 0x1a02ec65f00b9 0x284473406b80d6 0x2b8447a801913d2 0xa9409b86410cba) (w 0x2ddc47288ef0036 0x23aa08dc0331132 0x176035811b00ba 0x2ddc47280a102cd)) (q (w 0x2b7c47a8019000e 0x19cc4738a210d12 0x23bc44c80330036 0x33f425240a18b6e) (w 0x47e0648bea8237 0x19cc32a811b077a 0x47a08dc0a100ba 0x28408d8c750c06))) (q (q (w 0x17601985b700ba 0x1d32050c1111819 0x351402e411b8e3e 0x35406b810480bb) (w 0x47e2398690820b 0x12a09bca63015d 0x2d5c5bf4167864e 0x174716811282e3)) (q (w 0x246a089c0330036 0x227c6c78113167a 0x174178801b04d2 0xc9c07780188227) (w 0x174019801b063e 0x44c03540ef8b6e 0x1a247a7801880d7 0x1ae077806b0066))))) (q (q (q (q (w 0x44e50584cf1139 0x5ce2db828d00d5 0x55c06f8eef0299 0x346403880ad07de) (w 0xd46de8467010a 0x212c06380c90222 0x1a4099804b033a 0x5942db806b06b6)) (q (w 0xcc1b2824506ce 0x3bc0b9800705e2 0x1a2400c801b00ba 0x6e37f820c8033) (w 0x2ddc00c806101e1 0xd5c0b040199442 0x20c08140338126 0x932025c0330296))) (q (q (w 0x17622f8455161a 0x1861dd8b5707b5 0x21c2008c0110c35 0xfe5f480fb007e) (w 0xdfa008c0170021 0x122c59c84c30186 0x9a408c82b2802f 0x7842f88dd680d7)) (q (w 0x34444c2843f046a 0xa1c45740c388d2 0xc8403240c79142 0x3be78d859080cb) (w 0xd207dc30b000d 0x2cbc01a41198a46 0x380a0abc221040e 0x378c0034173898a)))) (q (q (q (w 0x60e29688ae82f7 0x13e427280890069 0x64e6e380970317 0x17a42f3811914c9) (w 0x217c0c986d70112 0x25c33d83130e0a 0x217c18741199b8e 0x3b44dc41938cf6)) (q (w 0x22bc2968192833f 0xd41c8818c8327 0x68626282e304c6 0x6a60c9849d113d) (w 0xd4416813902e9 0x4a44dc8b3700e6 0x16947b6417581da 0xb45cc84271df2))) (q (q (w 0x39ec09a849b0a76 0x5d444e84cf0006 0x229c07e8101059e 0x46445681a91e9a) (w 0x227c1a48d451156 0x2272080c8af0326 0xc2c15882670882 0x3d9a0d4c495000e)) (q (w 0x6a40018efd0afe 0x25cc15a849f00a6 0x22ac08c88ad114e 0x14e27f85031a8a) (w 0x3bf435b85610689 0x18dc0d782b28353 0x14424f802d0352 0x133c0018e7b026a)))))) (q (q (q (q (q (w 0x6a6200822480a3 0x88c19987c70f6a 0xd6c31b86990566 0x14444e82e300a6) (w 0x22b4080850309fe 0x229c6a288ab0232 0x6be4578193113e 0x1c081825f17f1)) (q (w 0x86c11182b304d2 0x1adc1738203180a 0x22740d781a10d76 0x217c453805300a2) (w 0x22ac08c88ad06b6 0x13fc28188af1a8a 0x14e0c9889f0202 0xb40aa81a91e91))) (q (q (w 0x5d444e8e7b026a 0x40402980fd059e 0xd2408c88ad114e 0x14e4578193113e) (w 0x40644b852d0245 0x353208cc52f0431 0x34540938b3704fe 0x4d40698123821e)) (q (w 0x406080889f112e 0x227444b80ed0245 0x14bc27641018202 0x22bc02981008247) (w 0x153c28e80ca80a7 0x144c2a441018a9a 0x40422d80cb006a 0x391444f4127828a)))) (q (q (q (w 0x11a4080889d0002 0x22bc02988a10e1e 0x2272029cd451156 0x1c8c44f800102ae) (w 0x4060e08d451156 0x355c25083a71a1d 0x15f4511414581fa 0x5d20abc4a1019a)) (q (w 0x38c18f815701fa 0x1a5444881d312c2 0xfdc453889d04e2 0x227c36e8ac1084a) (w 0x22ac08088a100a6 0x3040e341579a8a 0x64e26786951dfa 0x55c0d0c0a5115a))) (q (q (w 0x22ac08088a1113e 0x55e21280531a8a 0xefc2538d0f1add 0x168c22b81570762) (w 0x5d20d4c52b02af 0x9c44b08145063e 0x35144558053113a 0x13f40d4889f0342)) (q (w 0x40445085a302ae 0xfdc0298d451156 0x2820a2c457084a 0xc44f80a18762) (w 0x5160a28d451156 0x542a98dfb0015 0x38c2ed82e5138e 0x74c448869514e6))))) (q (q (q (q (w 0x3f540ac8a0b1faa 0x80c752853f03a6 0x5d2005ca0b14e6 0x2c2628de91aae) (w 0x2b041388961063e 0x51444e80a1113e 0x228436e835b114e 0x14c6a288ab0202)) (q (w 0x3962005c42507ee 0x28f401a40158b72 0x36640b985e7028b 0x38ec242415786b6) (w 0x225c4b980fd02ae 0x258437588ad001e 0x14c6a288ab0016 0xdec3598376801f))) (q (q (w 0x51643f814482af 0xd6c42f8d9902ad 0x31405b8a5682af 0x80c3d189c70ee6) (w 0x29cc54280e31faa 0x1b840ab88ad099e 0x2284453800f063e 0x14c2fb85f50202)) (q (w 0x18ec1648590801f 0x133c53982031dfa 0x140436f8583150a 0x14c08088a1001e) (w 0x2dc0a288ac816f 0x100401a40b78016 0xb7c176813d138e 0x351445588a7000a)))) (q (q (q (w 0x290c75a82a2818b 0x2a1410180c5112e 0x51445684cf14e6 0x140437286df016e) (w 0x17d42fb800f09fa 0x2284005835b114e 0x1f02007c0530202 0x10dc17b896119ea)) (q (w 0xacc07e89a4816f 0x229c75a80b704d2 0x16e42cb865506b6 0x540ce867f076e) (w 0x176c6df8695150a 0x40445084cf14e6 0x2c0a288ad00a6 0x3c45285d11146))) (q (q (w 0xce444b40158be6 0x17cc2cb8655002a 0x229433f83b70b72 0x358c0af400f801e) (w 0xc7c0888b3717fe 0x22b468d8ba309fa 0x14c005800f028a 0x22b40fc8192801f)) (q (w 0x227c04b8003143e 0x404450847f001e 0x3e0298d451156 0x74c0718fd5138d) (w 0x1b74453889f1582 0x1a5435b86bb0406 0x3b140fd401580a6 0x386c01a40c592c2)))))))) (q (q (q (q (q (q (q (w 0x1c0e480cf0cde 0x154c0f3859105da 0x309c5ff88a5028e 0x15643f080c509fa) (w 0x22ac4538caf0f6a 0xb9c00580531a8a 0x227423884970406 0x2c5c43d40c5801e)) (q (w 0x176427e88a317fe 0x227400a80c501c6 0x228435b86bb001e 0x5602986950202) (w 0x2c258819f0069 0x14ea062c00f113a 0x31400a826f0a0e 0x5602981011142))) (q (q (w 0x1cc09e80d11059 0x4a401a86430c8a 0x3b46ab8391011a 0x23642f8de9031a) (w 0x22740058015098a 0x2ffc00b4015801e 0x318401a86a30a4a 0x199c44f84711c62)) (q (w 0x217c45682710836 0x2c0078015113a 0x227a005cd451156 0x20b200ac89d0006) (w 0x77200bc46f0c4a 0x257c61240c58426 0x30444c81651732 0x29445688a70016)))) (q (q (q (w 0x32e065808c819f 0x1a03ec39700f9 0x328c01a40d181f2 0x182472886f481f3) (w 0x11c40768e1a8203 0x226417881130cc2 0x22b40d588af1a8a 0x44c73380068227)) (q (w 0x5160b285648227 0x22ba0abcd451132 0x133c55a81599c2e 0x227c0cf889d115a) (w 0x1c33181570226 0x3d2470581ea82bf 0x43c29f889702e7 0x5cc67d4193914e))) (q (q (w 0x2af40c9812a82e7 0x351444c815f05e2 0x133c00c88a50802 0x227c0cf889d115a) (w 0x227a0abc1570226 0x3ac003415f826a 0x57e069815e81d7 0x55a0c9c2f11579)) (q (w 0x44c0cf889d02be 0x55e06981348227 0x55e0ab80ed1139 0x45421e85250069) (w 0x22742388b171c46 0x67e050803482bf 0x64c07540c98192 0x227c33a815f099e))))) (q (q (q (q (w 0x351444c88ad02ae 0x4b20abc0d30226 0x1b54606412d8e0e 0x57e42f8a6d006a) (w 0xd2064c1130191 0x33b444b41a18a56 0x13f44578baf0353 0x6be13d80068357)) (q (w 0x14bc56581ab0255 0x10e429f81651096 0x131425d8035088a 0x44c6a28899115a) (w 0x4c20d8c4fd02ae 0x198442f8d9b0086 0x15b46d24043800e 0x123432586590d1a))) (q (q (w 0x1984053803f135a 0x10d4148403f800e 0xd9c1b5821f038a 0x29e6a28899114e) (w 0x29c0d9c4c90a7d 0x13f46a2889905e2 0xc02053c4fd1e36 0x20b46b68ead0a5e)) (q (w 0xfac3af80db003e 0x6cc05380b512d2 0x11fc27e88a7093a 0x19643258d451132) (w 0x19842478475084a 0x6ac037401f913e 0x594425852f0072 0xd42228439003e)))) (q (q (q (w 0x1234247847308ea 0x217c33081b1007e 0x44c6a28899115a 0x9a00fc0c902ae) (w 0x226408c88af028a 0x22b400f889d1a8a 0x32444f81570226 0x22bc2608448803f)) (q (w 0x2641da8e1708ae 0x47c14b882d006a 0x227c00f81131bd2 0x198426281570192) (w 0x9e45684cf113a 0x69401e8acf0151 0x123400b8285105a 0x7c71f804303b2))) (q (q (w 0x351444c81651096 0x362c054401782ae 0x20c0a4820902ba 0x20b403a8ce88073) (w 0x20c01c814b0272 0x7c04a80171c7e 0x22640b2884b02ae 0x184412140179a8a)) (q (w 0x5c057823903e2 0x217c1788a0b115e 0x38fc0de8095004e 0x55c03c88ad003e) (w 0x351444c81651096 0x35ec6ab40178032 0x55c00b80070256 0x351444c81651096)))))) (q (q (q (q (q (w 0x212c71f882c802f 0xe66a2889902ca 0x76401c845d1595 0x14cc04a801704c2) (w 0x5944258157003e 0x2a200bcd451132 0x4b201cc161047e 0xb5471688af0ce2)) (q (w 0x217c22981f1112e 0x39ea01ecd451132 0xf41078045070e 0x1fc0a580390126) (w 0x4f4425885f00ea 0x355c5044039913e 0x594425889d0072 0xe66a28899006a))) (q (q (w 0xe401ec661023d 0x44c4568017006a 0x5e00f80c902ae 0x351444c8e2d02b1) (w 0x7e44f8ba1112e 0xbc40c98cc702e5 0x198c32f80071146 0x22745d0801f112e)) (q (w 0x6445288a7007a 0x7e44f8d451132 0xd201ccac10a7d 0x4dc706401f803e) (w 0x181c38384570b86 0x5c00f803910be 0x44c0ab80c9004e 0x2444164017915a)))) (q (q (q (w 0x82410b8abb0102 0x4e409d82ff063a 0x217c0a68153045a 0x8fc0ad401f810a) (w 0x15c0ff813b02a2 0x20b404880ab015a 0x348400f80f701ce 0x73200fc08510be)) (q (w 0x17fc1b58d3d03ea 0x2e9c003402785de 0xf614f80068073 0x1a01fc29d000d) (w 0xa8400340438612 0x15e14c8006808b 0x1a037c66f000d 0x9dc00340758cda))) (q (q (w 0x20613c800680f3 0x1a042c195000d 0xc640034091832e 0x26636080068127) (w 0x1a053c303000d 0x268400340a995be 0x2b65ad80068157 0x1a05acb65000d)) (q (w 0x78c00340c9979a 0x39e6a8800681b7 0x1a07bce4d000d 0x2c1c003411399d6) (w 0x3d607a8006823f 0x1a096c9ef000d 0x40c00341379f66 0x39607280068207))))) (q (q (q (q (w 0x1a09cc2851d8d 0xd34003413b8882 0x5160b68006827b 0x1a0a4c28d000d) (w 0x95c00340418082 0xbe01780068297 0x1a0a6c41f000d 0x22c003411d823a)) (q (w 0x1e02580068117 0x7a025c28500f9 0x1cc0a6401f850a 0x247203ec12b025e) (w 0x1c6c2ef40a38146 0x21dc391874c825f 0x54e262829282a3 0x1aec173887713a5))) (q (q (w 0x3c434a872302a6 0x4140e540f1825e 0x10341bd4105937a 0x35c1668294825f) (w 0x29c57f810282a7 0x3ce17580f282af 0x1e0038033014d 0x66a019c5191ac1)) (q (w 0x294012415980d2 0x178c2df856e804b 0x45409440a58726 0x37c1f7411580e6) (w 0x6d446840df81d2 0x2a14486889f02ce 0x2462074c2f10d2a 0x248a0a8c4cf02a2)))) (q (q (q (w 0x194023415b93d6 0x11e06b804f146a 0x248a032c0f50589 0x8fc31540f59e96) (w 0x1824183415d955a 0x2d4c2de85e102ba 0x57637f86a110ee 0x1bfc0ae83f31235)) (q (w 0x247449389bf0d42 0x8444f89230032 0x69c09980f511a2 0x6448e80f511a2) (w 0x248a010c89f1246 0x249407489270d36 0x860ad89190042 0x133c0c981a31cf5))) (q (q (w 0x1e46f088d081d3 0x25fa07ac89f04ce 0x86010807d01ce 0x8447388770235) (w 0x28c24c40219246 0x1f644f86850b52 0x34c55780fd025d 0x1f448e8a07034e)) (q (w 0xddc12c8aa505ce 0xa9443b870d06f6 0x249c010889f0692 0x16e493887700b6) (w 0x1f64bf8e391081 0x15c01f8091035e 0x28e173807501d6 0x25fa073c09112fd))))))) (q (q (q (q (q (q (w 0xb44493400d801a 0xacc48e8327033a 0x99c07e80f50562 0x2344006814d007a) (w 0x3603280e700ea 0x282201ec0eb1c7d 0xf40a64065801a 0x25b44c7403d80ca)) (q (w 0x14840a2816300aa 0xd9417c8919063e 0xf442882530756 0x3444f80a306b6) (w 0x1bb40a24055854a 0xd9418f82bb033a 0xf4428406584a6 0x10448e85a900ca))) (q (q (w 0x227c006805511a2 0x1f2006c0210146 0x3ec0d780570122 0x239c03a80eb0072) (w 0x1b7402d400d801a 0x19f402c80b28073 0x21dc1a4803911a2 0x382201cc8e70e1a)) (q (w 0x6b4484403d81da 0x12a02ace430286 0x115c008404b8b7e 0x11cc02a8011882e) (w 0x3da025c04b1c86 0x11cc02a804b0022 0x1cc1c040119c86 0xf2025c3df07aa)))) (q (q (q (w 0x2142b940118022 0x94138403d8bca 0x166008814680ab 0x16e06584eb0e6d) (w 0x4aa032c66b1145 0x1ce44b810f01a2 0x3e203ec00b1131 0x47c0ab808309ea)) (q (w 0x28e42f810305c6 0x59429f84c5013d 0x1f4068806f10be 0xd2059c05b1142) (w 0x127407e81230e7e 0x212c17180a306ae 0x38b445780d10166 0x2284039807d00aa))) (q (q (w 0x13d404f40b380b6 0x27e068806f10be 0x32e08f807f1945 0xfac3d280f31a69) (w 0x212c0b280311996 0x26c0b18d570196 0x86c1ab809f006a 0x13f4171885f114e)) (q (w 0x3ca04dc4ff0a06 0x6441b383690496 0x59401887eb07d6 0x40c05181f31096) (w 0x2cc28184ff0136 0x1cc03e8e2d115e 0x15442f88a701a2 0x332039c05b1142))))) (q (q (q (q (w 0x11343cf87eb02aa 0xcf419081910056 0x87c018853d140e 0xbc40b2836714d6) (w 0x225c08781748057 0x9c1b3831f0056 0x16c45088a702ca 0x14c44c82f105c6)) (q (w 0x9e02a80730dba 0x7e27a8467003d 0xcd405781ff1575 0x11745658d570246) (w 0x7c01a8119012a 0x1cc42f80271096 0x392c451401f85c6 0x38c4538ccf15a2))) (q (q (w 0xbc450584c9098a 0x22840e980730d2a 0x232013c05500b6 0x282c2628027084a) (w 0x22bc560807d05e2 0x228402a8497003e 0x7e076807300b6 0x227a013cc8900b1)) (q (w 0xae457801f1bf2 0x192018c5250341 0x1aec262848f0aba 0xbb46ee826b1cda) (w 0x7c44f869508e2 0xa3a02ac02b01da 0x45c01340598aba 0x9a414588970ad2)))) (q (q (q (w 0x12341c380590c72 0x1314247866b1146 0x7c44f80ed08e2 0x164419c88a4804f) (w 0x225c3a984fd1a36 0x18c2ed8027140e 0x228c26484d100aa 0x11c4262848f0cd6)) (q (w 0x16c450802b01da 0x1f2013c01f113e 0x9e013805585e2 0x1a5401380550d75) (w 0x3446ce40278056 0x9e013801f113e 0x9c45680a10835 0x2c5a015c01f113e))) (q (q (w 0xac630803117fe 0x11c401388ad1352 0x264a00fc01f113e 0x13ac00f88ab0e3a) (w 0x35c43258ad6804f 0x22ac01388a1002e 0x19c400d4027803e 0x22bc18089608037)) (q (w 0x351444c802709fa 0x21c456801f1156 0x5c4508273024e 0x1c7400f88ab010e) (w 0x22ac04380171142 0x19dc054401f803e 0x22b44e181a8804f 0xae32f85bd18f2)))))) (q (q (q (q (q (w 0x269c2a38f3b00b9 0x1a0c08b85110a36 0x444f89610602 0x1b7400f889d10be) (w 0x173c37540559156 0x1544508a85099e 0x15600f889d0d2a 0xd7c6868bd701dd)) (q (w 0x76a02cc2e705de 0x63a02dc8a70856 0x1b9c31b828f03ea 0x150478d836b00b6) (w 0x227463588a717ae 0x1cfc018405b803e 0x217c18d83070506 0x2274012889f115a))) (q (q (w 0x1b0c36c4031803e 0x16c0b2884b0062 0xc04096805902a6 0x44445686dd0652) (w 0x2274012889f18d6 0xc444b4059803e 0xa440b2804f1096 0x1b64173809306ce)) (q (w 0x1643758aa10d26 0x9444f88ad0222 0x269a018c01f113a 0x1c5c6ac84d90ca2) (w 0x19942f080311142 0x15401288ad113e 0x156400f889d0056 0x3e00788988057)))) (q (q (q (w 0xae00f889d0056 0xc60388d890161 0x1fc041816b1059 0x76419a81ff0062) (w 0xc642f852d0222 0x212c01880cf113d 0x14ec29f844b02ca 0x22bc74788ad099e)) (q (w 0x227401580531132 0x4440af4031803e 0x148c2f68034809f 0x6c04b89770a52) (w 0xc4455865f002e 0xac457801f10be 0xac01988ae8037 0x2bc2018c01b1142))) (q (q (w 0x445586710e12 0x6c4508031113e 0x7c44e802b115e 0x39ec0338a568037) (w 0x9400088a101d2 0x227400c88ab113e 0x342a015c899003e 0x4e33f8013160a)) (q (w 0x20b4030843b02e1 0x16d42ab80130076 0x4e1db85d10cfe 0x22942da800b0056) (w 0xac1db81410036 0x22942ab85b50016 0x16d40a7401b8036 0x37ba009c013076e))))) (q (q (q (q (w 0x227426788a109fa 0x212a015c01b003e 0x12240b280d312ca 0x102c404850d0d9a) (w 0xcc43cd83e107c6 0x22646078497114e 0x95400f889d0016 0x29cc101800b1132)) (q (w 0x156434a802b0d76 0xae00988a50036 0x191c32780a5009d 0x22b433285e10db2) (w 0x264a018c2e70056 0x1a0c11e40338e2e 0xd9c18f86e50602 0x226436e84fd0a72))) (q (q (w 0x444124403b8016 0x13e42f81651096 0x7cc12882811095 0xc8c3d2405590be) (w 0x372c18080550652 0x13c2a1836b06ce 0xcc450803b0a0e 0x229c018800b1132)) (q (w 0x229436e801b09fa 0x22b400f889d0026 0x11a454940138056 0x1b3413a8a728057) (w 0xa2018c695099e 0x193c32886a3014a 0x191c32781210cca 0xc02014c5e10cca)))) (q (q (q (w 0x24c1b381390806 0xa436c82e70636 0xc445686650bc2 0x22842808507009e) (w 0x168c00588990056 0x227442f88a70026 0x6c27e8559003e 0x8cc36a40138dba)) (q (w 0x15d401b83db07be 0xe6c23b86550c86 0xe0a014c85f0b7e 0x217c23c802917fe) (w 0x22bc4be801b09fa 0x11b449d40138026 0x7a442581ff00f6 0xf4366810302ca))) (q (q (w 0x156442f857b068a 0x542d180e9099e 0x44508e7b070e 0x227c00f889d004a) (w 0x2a3c0ef849e8053 0x15bc44b85d71e12 0x22942ab86790082 0xe1c01680750052)) (q (w 0x226473d813501d2 0x140c27f84cf00a6 0x168c45085051582 0x9400d80150002) (w 0x7c44e8013113e 0xb627e86048057 0xac45580171142 0x6c009801f012e))))))))) (q (q (q (q (q (q (q (w 0x6e04880448027 0x64c1348edf008d 0x3ac04c402b85e2 0x22b450582f100ea) (w 0x1314341815f09f2 0xcc2018c10f0026 0x282c1798a731732 0x940e98ea518d6)) (q (w 0x229c018889f1582 0x13142ac801f113a 0x92018c6dd0026 0x45441640339c5a) (w 0x44459b80eb0192 0x29d435a88ac806f 0x227c00980a1006e 0x227401888970066))) (q (q (w 0x6c4164031803e 0xd416d8587077e 0x13e4049867b0daa 0x7c42f809709ca) (w 0x6e07580750026 0xdc44f84ff0689 0x14e400d88ad0d9a 0x13142ac84fd0852)) (q (w 0x227401888af0026 0x3b4c44f403b803e 0x594425807b006e 0x4c262803b0a7e) (w 0xd1201dc01f113a 0x140c27f84fb0802 0x1c44f88ad097e 0x212c027801b01d6)))) (q (q (q (w 0x150c29d816509fa 0x13142ac885f0076 0xc445785330026 0x3a2003c01f113a) (w 0x227c00a80250b46 0x6e003801f113a 0x5bc25384f90da9 0x229c0158111115a)) (q (w 0x4c262855910be 0x227444b8031115e 0x6c24b8007003e 0x14b4027400789fa) (w 0x131400d80070a7e 0x1e01888af0026 0x31200dc0310305 0x22b2015c42905e2))) (q (q (w 0x150c29f802b0316 0x6c0278013098a 0x40a015c031115e 0x1cec022403b90be) (w 0xec01e8085070e 0xa243d2821b014e 0x1b345b98c0f0b7e 0x1d403c8113115a)) (q (w 0x14fc2a184290056 0x217c453801b009e 0x22bc00984c50ab2 0x1c00f889d0062) (w 0x257c0cc80288037 0x168c0748041114a 0x6c44f8015004a 0x156400f889d000e))))) (q (q (q (q (w 0x2bc2003c031115e 0x22ac00b86ff0ce2 0x3c01888af000e 0x33b2003c01f113a) (w 0x2bc433b8897005a 0x170444c80c70e3a 0x44558d450cbe 0x228400f889d004a)) (q (w 0x137c01a400f800e 0x1c450801309de 0x20b41cd8e568037 0x1b5422a84ad0216) (w 0x27cc27784df0036 0x1c450800f113e 0x20b2003c85f0026 0x145c1df810b142a))) (q (q (w 0x13bc26f8035095a 0xae41e78a92801f 0x3c6d981110252 0x60406f400f935e) (w 0x22b451e80350256 0xdc08880a114ea 0x228442f800b1132 0x4e00f889d001e)) (q (w 0xbc40df82051cf5 0x4fc416401b899e 0xa633d85231cbe 0x179c4f68101060d) (w 0x2854014803508c2 0x22b438086a10112 0x19ec44c80370036 0x217c00988af00a6)))) (q (q (q (w 0x1c451801f113a 0x67a009c00f1142 0xa600984e509f2 0x282c44b82a7115d) (w 0x22b401b82f102d2 0x131400588990052 0x227400788a10026 0x3474061400f803e)) (q (w 0xd400c871d0b86 0x30c28985448027 0xa623483f109be 0x2cc4003801f0025) (w 0x1c23485c30052 0x22ac38e8019012e 0x227c00f889d0002 0x140c0284013801e))) (q (q (w 0x9409a8f09093a 0xa405588968053 0x36400d838b115e 0x3046df88990906) (w 0x22ac00a85a50016 0x4c4508017099e 0x3c44f8097004a 0x227400388a3114e)) (q (w 0x6405d4007803e 0xe4493400b92d6 0x4c4045897e801f 0x2da009c0d10256) (w 0x80c2ad88d10422 0x247c5058a73000a 0xd6c73d8dbf02a2 0x16006891b0042)))))) (q (q (q (q (q (w 0x243450582e702f5 0x161ad800f000a 0x1400684c5026d 0x140178924800b) (w 0x246400980f0800b 0x161ad800f000a 0x2202006c0811515 0x3ac6ce400f813a)) (q (w 0x10c08e4005800a 0x56048814a8027 0x241a00bce7b0049 0xa00dc06d1c72) (w 0x7e41988390b56 0x6c0bd80219b36 0x2140098005035e 0x15c0bb8b0f000e))) (q (q (w 0x1c5f180210276 0x2c3a002c057000a 0x1d4042803f001a 0x3e0402b8177000a) (w 0x3605f8a8a800b 0x2c3c00680db1515 0x3600980150676 0x1602b8177000a)) (q (w 0x3602b81770019 0x3400d806d01c9 0x15c0bb80ff000a 0x3605c800e800b) (w 0x4e04e82d91101 0x1607580fb0009 0x564218b930335 0x6e2ec80bd01c1)))) (q (q (q (w 0xff2010c5b91021 0x28d425584e105ce 0x82c55785d701fa 0xa9401080bb034e) (w 0x110c42083850336 0xfec1fa83830702 0x1c419818707de 0xae1c082b88053)) (q (w 0xeb2016c46d04d9 0x2f9466e804d044e 0x213c1328fad178e 0x2d441d88390056) (w 0x125c4118029000a 0x7400385a9034e 0x3654483837f005a 0x8405d88330aa6))) (q (q (w 0xfd41c28381054a 0x213a010c3ef07f6 0x1c5c41d883f044e 0x1c01087190e02) (w 0xe041bf802d003a 0xbe332872e8043 0xdfc018c6c7001d 0xdfa01bc497006b)) (q (w 0x3bb4034403982fa 0x40c4403b86fe 0xdc420803b1072 0xe1c00b403786fe) (w 0xd441c8037109e 0x364488808e8077 0x23f410185d9001a 0x16ac011883d11fe))))) (q (q (q (q (w 0x4f46a28007120e 0xe1c411809d00d2 0x20cc01b884f06fe 0xdfa006c0350076) (w 0x1cc201ac00d0286 0x213c41c84cf0d2a 0x34358883d006e 0x1b1a01dc3851902)) (q (w 0x1c2d48881002e 0xd441c803b120e 0xdc427837f070e 0xdfc2d180130b46) (w 0x4c0f7800e8027 0xdfc0068039120e 0x210c7af8ae6801b 0x61c48384511726))) (q (q (w 0x103c419813d1a8a 0x21cc0038667001a 0xc2009c069107a 0xa4009c013004a) (w 0x3514483883d0e32 0x17c2bb4017800a 0x2b9c06980170bc2 0x241c01188410336)) (q (w 0x341c280051a8a 0x5e41e86670026 0x20fa012ce331079 0x210c33881a70266) (w 0x1c4413980071ae2 0x2104011896b0016 0xfbc1fd83f5004a 0x5c41d883d0026)))) (q (q (q (w 0x4c1c1800d015a 0x12d4010819a8017 0xfd41f783fb0016 0x3441e802f0026) (w 0x44415e400b870a 0x171c19840138cf6 0x862e38cae802f 0x1d3a011ca73107d)) (q (w 0x17cc11d81b90b3e 0x19fc2ce8597107e 0xe0400583850de2 0x12aa012c5bf0706) (w 0xe0c1c08683058a 0x80c00b4029892e 0x133c54280e30d6e 0x20ec11581c11e62))) (q (q (w 0x33b468d89610622 0x1a541fa83fb07de 0x3bf401040178016 0x3e9428086b70406) (w 0x1a542ac84cf150a 0x2c0148843002e 0x3cc401288450ab2 0x341c085bf1f92)) (q (w 0x20e41f783f507f6 0x175c54740178022 0x69c03a82b30ade 0x1d3c07e88430d4a) (w 0x20fc33d852d095e 0x3f2479884cf002e 0x9442280111072 0xe0c1c0800d070a))))))) (q (q (q (q (q (w 0x16fc1fa83fb07de 0x20ea00bc0070016 0x17dc06e402181d2 0xa633c8d38804b) (w 0x2102017c5a9000d 0xe041c180030026 0xe040148845005e 0x1c341bb4013870a)) (q (w 0xbc4421883b0686 0x16940848e6105ce 0x4441980ad000e 0xa442280131072) (w 0xe0c0058385001a 0xa604e80138702 0x73a017c00d0319 0xc7c1b982450482))) (q (q (w 0x271c3d189f70fb6 0x6c0c385d5004a 0x16a47d288230aa6 0x20ca00dc00b0d2a) (w 0xbb441d801b0022 0x1aec76b82e705e2 0x1a5423f802f098a 0x6e0058029107e)) (q (w 0x20cc7308b451089 0x5423880070022 0x340fe40119082 0x9400d884e804b) (w 0x11ec1ff401b800e 0x49441f402982f2 0x16e401480130096 0x6344dc84c509c6)))) (q (q (q (w 0x6c42280ed001a 0x460088025109e 0x34403483830921 0x34008806f000a) (w 0x14034802a8023 0x442ac801f1082 0x89c00e401b800e 0x4c41f8159005a)) (q (w 0x7c420801b109e 0xe04008800d0ab2 0x1441d800700d2 0x175c37880228037) (w 0x168c2d4856f108a 0x21044278003099e 0x20cc03a8017030a 0xfec1fa80070036))) (q (q (w 0x14034838107de 0x20e41c2800d0016 0x8400540058022 0x6e00280111072) (w 0x4e41f889b0025 0x1ac3cf81551081 0x1c9c06b80d5002e 0x210c52b817702fe)) (q (w 0xbb42eb80090ae6 0x282c53982e705ea 0x16a4422801b0026 0x1400688230b46) (w 0x4441c84cf1066 0x35a453940098016 0x274007889b0b62 0xc420801702ee))))) (q (q (q (w 0x2c00684cf0012 0xe41980111072 0x5c0bc81d7001d 0xc42780011082) (w 0x600888391066 0x210400685a1001d 0x440008559003e 0x156400f88410056)) (q (w 0x1da001c0110002 0x54082806b0092 0x121406b80d50402 0x2104001884f099e) (w 0x15642d58187003e 0x20e400588230002 0x600380050022 0x20fc6a28a131075))) (q (q (w 0x3c1c41c84cf0e0e 0x64007800d0706 0x241c347871d109e 0x2102001c00b0002) (w 0x9c0a488430066 0x3c1c41f88390006 0x1a3c38e8707109e 0xe0c6a2883b001a)) (q (w 0x44838019001e 0x600089070b86 0x2001c10d020e 0x363450a8003043a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h41 h44 h58 h59 h64 h76 h78 h79 h84 h92 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2572454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1084 21),Z1905,(R u120 Z2837 120)⟩,⟨⟨Z286,Z4004,Z286,Z286⟩,(R u121 Z1280 121),Z2135,(R u121 Z3040 121)⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,Z1530,Z2385,(R u120 Z3292 120)⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),Z2606,Z3475⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R u120 Z2895 120)⟩,⟨⟨Z370,(R Z4025 u84 84),Z370,Z370⟩,Z1339,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z556 79),Z4128,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1554,(R u79 Z2418 79),Z3309⟩,⟨Z942,Z1757,Z2646,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3870,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1391 u92 92),(R u101 Z2320 101),Z3187⟩,⟨⟨(R u78 Z654 78),Z4147,(R u78 Z654 78),(R u78 Z654 78)⟩,(R u79 Z1585 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3353⟩,⟨Z992,Z1810,(R u100 Z2687 100),Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1224 120),(R u120 (R u100 Z2049 100) 120),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z488 76),Z4064,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1490 85),Z2361,Z3226⟩,⟨(R (R u79 Z774 79) u80 80),Z1614,Z2553,Z3424⟩,⟨(R u85 Z1060 85),(R u37 Z1873 37),(R u120 Z2790 120),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u120 Z2841 120)⟩,⟨⟨(R u78 Z291 78),Z4011,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1294,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3100 u92 92)⟩,⟨⟨(R u76 Z541 76),Z4100,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1537,Z2394,Z3296⟩,⟨Z899,Z1729,(R (R Z2615 u59 59) u179 179),Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R u120 Z2906 120)⟩,⟨⟨(R Z400 u80 80),(R Z4029 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1353,(R Z2219 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4133,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1562,Z2425,Z3318⟩,⟨Z946,Z1782,Z2656,Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3899,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,Z2009,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z446 65),Z4049,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1452 21),Z2332,Z3198⟩,⟨⟨(R u78 Z707 78),Z4152,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u79 Z1589 79),(R (R Z2484 u80 80) u108 108),Z3375⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1847 100),(R u37 (R u21 Z2716 21) 37),Z3609⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R u57 Z1239 57),(R u120 (R u100 Z2054 100) 120),(R u121 Z2979 121)⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4070,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,Z1501,Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3430⟩,⟨(R u85 Z1066 85),(R u37 Z1885 37),(R u120 Z2794 120),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u37 Z1914 37),Z2852⟩,⟨⟨(R u79 Z331 79),Z4015,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2167 u108 108),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4119,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1541,Z2409,(R u120 Z3301 120)⟩,⟨Z908,(R u100 Z1749 100),Z2627,Z3500⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3821,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R u120 Z2910 120)⟩,⟨⟨(R Z405 u80 80),Z4034,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3166⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4138,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R Z1576 u15 15),Z2429,Z3322⟩,⟨Z962,(R u100 Z1796 100),(R u120 Z2674 120),Z3557⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,(R (R Z2032 u36 36) u56 56),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,(R u21 Z1462 21),Z2343,Z3205⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4158,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(R u79 Z1596 79),Z2488,Z3384⟩,⟨(R u21 Z1044 21),(R u100 Z1854 100),(R u101 (R u85 Z2742 85) 101),Z3613⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3995,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z500 76),Z4074,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1513,(R u78 Z2371 78),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1647,Z2589,Z3446⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),Z2804,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u120 Z2889 120)⟩,⟨⟨(R u79 Z344 79),(R Z4019 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1335 u92 92),Z2188,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z550 79),Z4124,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u78 Z1545 78),Z2414,(R u120 Z3305 120)⟩,⟨(R Z930 u84 84),(R u100 Z1753 100),Z2642,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1387,(R (R Z2299 u41 41) u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4142,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z1580,Z2444,Z3327⟩,⟨(R Z983 u84 84),(R u100 Z1800 100),(R u120 (R u100 Z2679 100) 120),Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1217 120),(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4059,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u85 Z1481 85),(R Z2354 u14 14),Z3209⟩,⟨⟨(R u79 Z770 79),Z4165,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1601,Z2541,Z3415⟩,⟨(R u21 Z1050 21),(R u100 Z1867 100),Z2770,Z3637⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4000,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨⟨(R u78 Z504 78),Z4082,(R u78 Z504 78),(R u78 Z504 78)⟩,(R Z1524 u14 14),(R u78 Z2375 78),Z3261⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1656 u80 80),Z2593,Z3470⟩,⟨(R u21 Z1080 21),(R u101 Z1896 101),Z2826,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u120 Z2838 120)⟩,⟨⟨(R u78 Z287 78),Z4006,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1282,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4093,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u78 Z1532 78),Z2387,Z3293⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),Z2607,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),Z1957,(R u120 Z2896 120)⟩,⟨⟨(R Z375 u136 136),(R Z4026 u84 84),(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1340 u92 92),Z2214,(R u121 Z3137 121)⟩,⟨⟨(R u79 Z557 79),Z4130,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1557,Z2420,(R u120 Z3310 120)⟩,⟨Z943,Z1758,Z2647,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3871,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R u101 Z1998 101),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1392 u92 92),Z2325,Z3192⟩,⟨⟨(R u78 Z703 78),Z4148,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1586,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3357⟩,⟨Z995,Z1811,(R u120 (R u100 Z2690 100) 120),Z3604⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1228 120),(R u100 Z2050 100),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z489 76),Z4066,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1493 85),(R u78 Z2362 78),Z3227⟩,⟨(R (R u79 Z775 79) u80 80),Z1620,Z2560,Z3425⟩,⟨(R u85 Z1062 85),(R u37 Z1875 37),(R u120 Z2791 120),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3753,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R u120 Z2842 120)⟩,⟨⟨(R u78 Z293 78),Z4012,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1296,(R Z2164 u108 108),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u76 Z542 76),Z4102,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u78 Z1538 78),Z2399,(R u120 Z3298 120)⟩,⟨Z901,Z1732,(R (R Z2616 u59 59) u179 179),Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u120 Z2907 120)⟩,⟨⟨(R Z401 u80 80),(R Z4031 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1355,(R Z2220 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4134,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1566,(R u79 Z2426 79),Z3319⟩,⟨Z954,Z1785,Z2662,Z3548⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3900 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,Z2011,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1456 21),Z2335,Z3201⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4153,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,(R u79 Z1591 79),(R Z2485 u80 80),Z3376⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1848 100),(R u37 (R u21 Z2719 21) 37),Z3610⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3988,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u57 Z1242 57),(R u100 Z2055 100),(R u121 Z2980 121)⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4071,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,Z1504,(R u78 Z2368 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3441⟩,⟨(R u85 Z1068 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2795 120),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u37 Z1915 37),Z2858⟩,⟨⟨(R u79 Z334 79),Z4016,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2168,Z3105⟩,⟨⟨(R u76 Z546 76),Z4121,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u78 Z1542 78),Z2411,Z3302⟩,⟨Z926,(R u100 Z1750 100),Z2630,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R u37 Z1972 37),(R u120 Z2911 120)⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3168⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4139,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R Z1577 u15 15),Z2435,Z3323⟩,⟨Z979,(R u100 Z1797 100),Z2675,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,(R Z1470 u157 157),Z2346,Z3206⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4159,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,Z1597,(R u57 Z2490 57),Z3385⟩,⟨(R u21 Z1045 21),(R u100 Z1857 100),(R u101 (R u85 Z2745 85) 101),Z3632⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3996,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u57 Z1254 57),(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z501 76),Z4076,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1515,Z2372,Z3258⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1653 u80 80) u92 92),Z2590,Z3447⟩,⟨Z1076,(R u101 Z1892 101),Z2806,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u101 Z1936 101),(R u120 Z2890 120)⟩,⟨⟨(R u79 Z346 79),(R Z4021 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1336 u92 92),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z551 79),Z4125,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u78 Z1546 78),(R u79 Z2415 79),Z3306⟩,⟨(R Z932 u84 84),(R u100 Z1754 100),Z2643,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z417 1),Z4041,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1388 u92 92),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4143,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u79 Z1582 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3328⟩,⟨(R Z985 u84 84),(R u100 Z1801 100),(R u100 Z2681 100),Z3599⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1218 120),(R u120 Z2045 120),(R u121 Z2945 121)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4060,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u85 Z1482 85),Z2356,Z3210⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4166,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1606,Z2547,Z3417⟩,⟨(R u21 Z1052 21),(R (R u100 Z1868 100) u108 108),Z2771,Z3639⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4001,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨⟨Z505,Z4084,Z505,Z505⟩,(R Z1525 u14 14),Z2376,Z3262⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1657 u80 80) u92 92),Z2594,Z3471⟩,⟨(R u21 Z1081 21),(R u101 Z1898 101),(R Z2827 u56 56),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1086 21),(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨⟨(R u78 Z288 78),Z4007,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1288,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3052⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4094,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1533,Z2388,Z3294⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2610,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),Z1958,(R u120 Z2900 120)⟩,⟨⟨(R Z376 u136 136),(R Z4027 u84 84),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1341,(R Z2217 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1558,(R u79 Z2421 79),Z3313⟩,⟨Z944,Z1763,Z2649,Z3525⟩⟩,⟨⟨⟨Z87,Z3872,Z87,Z87⟩,Z1182,(R u101 Z1999 101),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1393,Z2329,Z3196⟩,⟨⟨(R u78 Z704 78),Z4149,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u79 Z1587 79),(R Z2482 u108 108),Z3359⟩,⟨Z1001,Z1817,Z2700,Z3606⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1229 u84 84),(R u120 Z2051 120),(R u121 Z2977 121)⟩,⟨⟨(R u78 Z491 78),Z4068,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1496,(R u78 Z2365 78),Z3231⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3427⟩,⟨(R u85 Z1064 85),(R u37 Z1879 37),(R u120 Z2792 120),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u37 Z1912 37),Z2849⟩,⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1305,(R Z2165 u108 108),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4114,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1539,(R Z2404 u15 15),(R u120 Z3299 120)⟩,⟨Z903,(R (R Z1734 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨⟨(R Z403 u80 80),(R Z4032 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1358,(R Z2221 u108 108),Z3155⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4135,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1571,(R u79 Z2427 79),Z3320⟩,⟨Z956,(R (R Z1787 u33 33) u36 36),(R (R Z2668 u36 36) u56 56),Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,Z2020,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1458 21),Z2340,Z3202⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4156,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1592,(R (R Z2486 u80 80) u108 108),Z3380⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1850 100),(R u37 (R u21 Z2720 21) 37),Z3611⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3990,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u57 Z1245 57),(R u120 (R u100 Z2056 100) 120),(R u121 Z2981 121)⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4072,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,Z1507,Z2369,(R (R Z3235 u64 64) u191 191)⟩,⟨Z830,Z1634,Z2583,Z3443⟩,⟨(R u85 Z1069 85),(R u101 Z1889 101),Z2796,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R u120 Z2887 120)⟩,⟨⟨(R u79 Z335 79),(R Z4017 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2169 u108 108),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z547 76),Z4122,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u78 Z1543 78),(R u79 Z2412 79),Z3303⟩,⟨Z927,(R u100 Z1751 100),Z2639,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R u37 Z1973 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3178⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4140,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R Z1578 u15 15),Z2437,Z3325⟩,⟨Z980,(R u100 Z1798 100),(R u100 Z2676 100),Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3913,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1206 u56 56),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨⟨Z469,Z4057,Z469,Z469⟩,(R u85 Z1475 85),(R Z2351 u14 14),Z3207⟩,⟨⟨(R u79 Z764 79),Z4160,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u79 Z1598 79),(R Z2511 u33 33),Z3390⟩,⟨(R u21 Z1046 21),(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3633⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3997,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1256,(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨⟨(R u78 Z502 78),Z4077,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1518,(R u78 Z2373 78),Z3259⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u92 92),Z2591,Z3449⟩,⟨(R u21 Z1077 21),(R u101 Z1894 101),Z2823,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u120 Z2893 120)⟩,⟨⟨(R Z349 u69 69),(R Z4023 u84 84),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1337 u92 92),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,Z1548,Z2416,(R u120 Z3307 120)⟩,⟨Z936,Z1755,Z2644,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3867,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1389 u92 92),(R u101 Z2307 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4145,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1583,(R (R Z2457 u44 44) u176 176),Z3351⟩,⟨(R Z986 u84 84),Z1808,(R u120 Z2684 120),Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3981 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1222,(R u120 Z2047 120),(R u121 Z2973 121)⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4062,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,(R u85 Z1487 85),Z2358,Z3211⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4167,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1608,Z2548,Z3418⟩,⟨(R u21 Z1057 21),(R (R u100 Z1869 100) u108 108),(R Z2776 u56 56),Z3641⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4002,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u121 Z1274 121),Z2112,(R u121 Z3038 121)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,Z1527,Z2382,Z3263⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1658 u80 80) u92 92),Z2600,Z3472⟩,⟨(R u21 Z1082 21),(R u101 Z1901 101),(R Z2829 u56 56),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u120 Z2840 120)⟩,⟨⟨(R u78 Z290 78),Z4008,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1293,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3099 u108 108)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4098,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u78 Z1536 78),Z2390,(R u120 Z3295 120)⟩,⟨Z898,Z1712,Z2613,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3814,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u120 Z2903 120)⟩,⟨⟨(R Z377 u136 136),(R Z4028 u84 84),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1352,(R Z2218 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4132,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1560,(R u79 Z2424 79),Z3317⟩,⟨Z945,Z1765,Z2651,Z3545⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,Z1187,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1449 21),Z2330,Z3197⟩,⟨⟨(R u78 Z706 78),Z4151,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1588,(R (R Z2483 u80 80) u108 108),Z3372⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1845 100),(R u37 (R u21 Z2710 21) 37),Z3608⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,Z1235,(R u120 Z2053 120),(R u121 Z2978 121)⟩,⟨⟨(R u78 Z492 78),Z4069,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1500,Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3428⟩,⟨(R u85 Z1065 85),(R u37 Z1880 37),(R u120 Z2793 120),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3755,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u37 Z1913 37),Z2850⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4014,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2166 u108 108),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4115,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u78 Z1540 78),(R Z2406 u15 15),Z3300⟩,⟨Z906,(R (R Z1735 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R u120 Z2909 120)⟩,⟨⟨(R Z404 u80 80),(R Z4033 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2222,Z3158⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4136,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R Z1574 u15 15),(R u79 Z2428 79),Z3321⟩,⟨Z959,(R (R Z1788 u33 33) u36 36),(R (R Z2670 u36 36) u56 56),Z3553⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3905,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,Z2026,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1461 21),Z2341,Z3204⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4157,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R u79 Z1595 79),(R (R Z2487 u80 80) u108 108),Z3382⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1851 100),(R u101 (R u85 Z2736 85) 101),Z3612⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3992,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1248 57),(R u120 Z2057 120),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z499 76),Z4073,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1511,(R u78 Z2370 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1641,Z2588,Z3445⟩,⟨(R u85 Z1073 85),(R u101 Z1890 101),Z2797,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z343 79),(R Z4018 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1331,Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z548 76),Z4123,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1544,Z2413,(R u120 Z3304 120)⟩,⟨Z929,(R u100 Z1752 100),Z2641,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1384,(R u37 Z2290 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4141,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R Z1579 u15 15),Z2439,Z3326⟩,⟨Z982,(R u100 Z1799 100),(R u120 Z2678 120),Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3915,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,(R u120 (R u100 Z2043 100) 120),(R u121 Z2943 121)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R u85 Z1478 85),(R Z2353 u14 14),Z3208⟩,⟨⟨(R u79 Z765 79),Z4161,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u79 Z1599 79),(R u121 Z2516 121),Z3412⟩,⟨(R u21 Z1049 21),(R (R u100 Z1866 100) u108 108),Z2753,Z3635⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3998,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨(R u78 Z503 78),Z4078,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1521 u14 14),(R u78 Z2374 78),Z3260⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1655 u80 80) u92 92),Z2592,Z3469⟩,⟨(R u21 Z1078 21),(R u101 Z1895 101),Z2824,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3793,Z35,Z35⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u120 Z2894 120)⟩,⟨⟨Z353,(R Z4024 u84 84),Z353,Z353⟩,(R Z1338 u92 92),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3129⟩,⟨⟨(R u79 Z555 79),Z4127,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1553,(R u79 Z2417 79),(R u120 Z3308 120)⟩,⟨Z941,Z1756,Z2645,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4043,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R Z1390 u92 92),(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u78 Z651 78),Z4146,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3352⟩,⟨Z990,Z1809,(R u120 (R u100 Z2685 100) 120),Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3982 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1223 120),(R u100 Z2048 100),(R u121 Z2974 121)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4063,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,(R u85 Z1488 85),(R u78 Z2359 78),Z3225⟩,⟨(R (R u79 Z773 79) u80 80),Z1609,Z2551,Z3420⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1870 100) u108 108),(R Z2777 u56 56),Z3642⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4003,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1277 121),Z2117,(R u121 Z3039 121)⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,(R u78 Z1529 78),Z2383,Z3291⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),Z2604,Z3473⟩,⟨(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R Z2830 u56 56),Z3742⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
