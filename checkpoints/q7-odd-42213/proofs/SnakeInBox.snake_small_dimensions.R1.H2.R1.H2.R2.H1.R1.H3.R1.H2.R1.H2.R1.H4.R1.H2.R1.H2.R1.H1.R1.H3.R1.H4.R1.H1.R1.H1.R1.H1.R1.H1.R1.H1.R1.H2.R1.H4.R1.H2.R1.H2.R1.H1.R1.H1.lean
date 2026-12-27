import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s1938235 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094124083) (lf 16980598971) (lf 57349)) (node (lf 12147925139) (lf 9371810785588751548590) (lf 3227927) (lf 12147925139)) (node (lf 10847144907794660253702) (lf 770070) (lf 3342673) (lf 10847144907794660253702)) (node (lf 12819226791) (lf 15638257833) (lf 139653412798566) (lf 12819226791))) (node (node (lf 13221798021) (lf 68723839311925) (lf 9335178535360133824700) (lf 13221798021)) (node (lf 1237129) (lf 1459221259950268420) (lf 3260709) (lf 1237129)) (node (lf 57727649128485) (lf 1576329145188302926) (lf 3342691) (lf 57727649128485)) (node (lf 106114751766697) (lf 139104127590605) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1188972292462395396) (lf 16980123837) (lf 9445881518900173848766) (lf 1188972292462395396)) (node (lf 19327623184) (lf 1679437) (lf 3227955) (lf 19327623184)) (node (lf 1532077) (lf 486444291670442020) (lf 98967321215016) (lf 1532077)) (node (lf 12550856883) (lf 1153051262549885104) (lf 12550856883) (lf 12550856883))) (node (node (lf 2951623176328392572936) (lf 106115691405495) (lf 3350935) (lf 2951623176328392572936)) (node (lf 125905424130181) (lf 7449862223) (lf 3260741) (lf 125905424130181)) (node (lf 11611185293) (lf 495453140528185382) (lf 125356540198966) (lf 11611185293)) (node (lf 1098981675319459988) (lf 9224480056518695862450) (lf 1098981675319459988) (lf 1098981675319459988)))) (node (node (node (lf 1204359) (lf 8254906427) (lf 68727732019293) (lf 1204359)) (node (lf 12147925125) (lf 35738289143856) (lf 3195163) (lf 12147925125)) (node (lf 100616656707719) (lf 8255152219) (lf 3293533) (lf 100616656707719)) (node (lf 16040452239) (lf 1908905) (lf 16040452239) (lf 16040452239))) (node (node (lf 2617434119) (lf 11658900736126696767532) (lf 69827243532351) (lf 2617434119)) (node (lf 1269907) (lf 6912860231) (lf 3227943) (lf 1269907)) (node (lf 468400752277372936) (lf 194620404039779) (lf 3309933) (lf 468400752277372936)) (node (lf 11879653521) (lf 69826438291503) (lf 11879653521) (lf 11879653521))) (node (node (lf 1122437) (lf 16980091053) (lf 17249067201) (lf 1122437)) (node (lf 55528357437477) (lf 7315497029) (lf 3244349) (lf 55528357437477)) (node (lf 4094042157) (lf 8707908163813707907236) (lf 126455112319016) (lf 4094042157)) (node (lf 33538661834773) (lf 8188084274) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 3422724115) (lf 12953575607) (lf 3326217) (lf 3422724115)) (node (lf 125906229436549) (lf 16040730831) (lf 3211591) (lf 125906229436549)) (node (lf 3288719399) (lf 9076843046387410583718) (lf 1572928) (lf 3288719399)) (node (lf 34638307581975) (lf 17114783975) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 4630585349) (lf 12819325083) (lf 68727664902204) (lf 4630585349)) (node (lf 3691175943) (lf 106115624304816) (lf 3211553) (lf 3691175943)) (node (lf 127005875298439) (lf 8389369947) (lf 3277151) (lf 127005875298439)) (node (lf 35737416622097) (lf 1639370194458083372) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 11208351879) (lf 12685107381) (lf 69827176415294) (lf 11208351879)) (node (lf 120956615032972) (lf 1630345) (lf 3195179) (lf 120956615032972)) (node (lf 8560081976655523119240) (lf 59930162520101) (lf 3285391) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 16040911055) (lf 3557187603) (lf 3557187603))) (node (node (lf 11610988677) (lf 35738356211759) (lf 3195139) (lf 11610988677)) (node (lf 55528894341157) (lf 14832738445) (lf 3211583) (lf 55528894341157)) (node (lf 7315234853) (lf 1892455) (lf 105565196386356) (lf 7315234853)) (node (lf 32988906012692) (lf 2007219) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 10134659219) (lf 17114341567) (lf 3244303) (lf 10134659219)) (node (lf 1368103) (lf 1712335) (lf 3342663) (lf 1368103)) (node (lf 3154436111) (lf 7047274597) (lf 139650862661696) (lf 3154436111)) (node (lf 34088551759894) (lf 8523849851) (lf 34088551759894) (lf 34088551759894)))) (node (node (node (lf 4630814725) (lf 35738222026805) (lf 9445872513900345131228) (lf 4630814725)) (node (lf 1237127) (lf 140750441906352) (lf 3326241) (lf 1237127)) (node (lf 1384489) (lf 16980353229) (lf 3162467) (lf 1384489)) (node (lf 11215908654132681342992) (lf 15906676909) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 13356032135) (lf 12953559221) (lf 9445881521099734106334) (lf 13356032135)) (node (lf 104463940632718) (lf 745549) (lf 3326251) (lf 104463940632718)) (node (lf 385069) (lf 59930162274341) (lf 3187075) (lf 385069)) (node (lf 11289668611578937106450) (lf 140203773452495) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 13892706439) (lf 69823216672815) (lf 3260675) (lf 13892706439)) (node (lf 99517413531813) (lf 7449747535) (lf 3350935) (lf 99517413531813)) (node (lf 11879686309) (lf 61029808136231) (lf 138550545711156) (lf 11879686309)) (node (lf 1098981675319574692) (lf 2056419) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 3556941843) (lf 12819292335) (lf 3277077) (lf 3556941843)) (node (lf 30239321546759) (lf 753684) (lf 3260747) (lf 30239321546759)) (node (lf 4058562945784431820814) (lf 15638257893) (lf 2080894) (lf 4058562945784431820814)) (node (lf 1107986125593821334) (lf 8523833403) (lf 1107986125593821334) (lf 1107986125593821334))))) (node (node (node (node (lf 155653) (lf 8254890043) (lf 17114816731) (lf 155653)) (node (lf 12147925139) (lf 1581121) (lf 3277079) (lf 12147925139)) (node (lf 10847144912193109417990) (lf 573462) (lf 3178845) (lf 10847144912193109417990)) (node (lf 11745419407) (lf 1908965) (lf 139654889193596) (lf 11745419407))) (node (node (lf 1105927) (lf 68723839311917) (lf 9445872510601273245884) (lf 1105927)) (node (lf 10067542152) (lf 15369609413) (lf 3309861) (lf 10067542152)) (node (lf 216195324652584968) (lf 17114587355) (lf 3178861) (lf 216195324652584968)) (node (lf 11879686313) (lf 139104127590573) (lf 11879686313) (lf 11879686313))) (node (node (lf 11342520455) (lf 12685058221) (lf 9408965512754617893054) (lf 11342520455)) (node (lf 19327877153) (lf 5436448837) (lf 3309875) (lf 19327877153)) (node (lf 12483674284) (lf 486445941139210276) (lf 100066832859176) (lf 12483674284)) (node (lf 12282388627) (lf 1007715) (lf 12282388627) (lf 12282388627))) (node (node (lf 2951695233922430500872) (lf 12953575611) (lf 3178761) (lf 2951695233922430500872)) (node (lf 99517413499013) (lf 6375989263) (lf 3293509) (lf 99517413499013)) (node (lf 12684992653) (lf 9076870068535266394310) (lf 126456051843126) (lf 12684992653)) (node (lf 34638307680295) (lf 16980549861) (lf 34638307680295) (lf 34638307680295)))) (node (node (node (lf 9798992004) (lf 4501284810151336230938) (lf 68727731888189) (lf 9798992004)) (node (lf 12147925125) (lf 35738289143840) (lf 3277083) (lf 12147925125)) (node (lf 127005875314855) (lf 8255168603) (lf 3342685) (lf 127005875314855)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033))) (node (node (lf 4764917767) (lf 11658900734477227950124) (lf 69826438225983) (lf 4764917767)) (node (lf 1532059) (lf 6912794631) (lf 3309863) (lf 1532059)) (node (lf 468400752277356552) (lf 15504023779) (lf 3342701) (lf 468400752277356552)) (node (lf 1466419) (lf 1648378493358686254) (lf 1466419) (lf 1466419))) (node (node (lf 11342585993) (lf 1564735) (lf 17249050817) (lf 11342585993)) (node (lf 29139809902597) (lf 5167947789) (lf 3277117) (lf 29139809902597)) (node (lf 7315267629) (lf 9003056068993060733092) (lf 138549740404776) (lf 7315267629)) (node (lf 29140480991253) (lf 2023669) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 1812127763) (lf 140200686117047) (lf 3178765) (lf 1812127763)) (node (lf 810742502202318980) (lf 14966972559) (lf 3227975) (lf 810742502202318980)) (node (lf 4228259887) (lf 9076870068535266164902) (lf 125357211287616) (lf 4228259887)) (node (lf 34088551858214) (lf 17114783927) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 1409392645) (lf 16845889723) (lf 68727664771132) (lf 1409392645)) (node (lf 1252030384766599174) (lf 1153027620231151792) (lf 3244321) (lf 1252030384766599174)) (node (lf 819750800968704134) (lf 8389369933) (lf 3293535) (lf 819750800968704134)) (node (lf 35737416605737) (lf 1639378441399271468) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13355835527) (lf 139100906021045) (lf 572024230268092478) (lf 13355835527)) (node (lf 120958896783508) (lf 1908873) (lf 3244331) (lf 120958896783508)) (node (lf 1044928033423917192) (lf 55531981545509) (lf 3309935) (lf 1044928033423917192)) (node (lf 3959873587) (lf 16040911023) (lf 3959873587) (lf 3959873587))) (node (node (lf 13758734477) (lf 69823350956087) (lf 3219847) (lf 13758734477)) (node (lf 55528894275589) (lf 1695823) (lf 3244351) (lf 55528894275589)) (node (lf 4094009357) (lf 61029942616135) (lf 1474612) (lf 4094009357)) (node (lf 29140413874196) (lf 2056439) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 14161191059) (lf 12819325111) (lf 3326223) (lf 14161191059)) (node (lf 30239724216359) (lf 1712333) (lf 3162443) (lf 30239724216359)) (node (lf 7449468967) (lf 57731273498665) (lf 1867876) (lf 7449468967)) (node (lf 855784546461073558) (lf 8389615707) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 11074084997) (lf 68723839311931) (lf 9445872513900345131196) (lf 11074084997)) (node (lf 1499287) (lf 1613893) (lf 3178789) (lf 1499287)) (node (lf 26940786663461) (lf 1826911) (lf 3195235) (lf 26940786663461)) (node (lf 106114751783081) (lf 16980484301) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1122313) (lf 139101174472885) (lf 9445881521099734106302) (lf 1122313)) (node (lf 122056126677134) (lf 745551) (lf 3178801) (lf 122056126677134)) (node (lf 483373) (lf 486445941139456068) (lf 3219847) (lf 483373)) (node (lf 12282405043) (lf 140203773452463) (lf 12282405043) (lf 12282405043))) (node (node (lf 13892968591) (lf 11732417495893935570990) (lf 3293443) (lf 13892968591)) (node (lf 125905692598437) (lf 6375989319) (lf 3178821) (lf 125905692598437)) (node (lf 11879686285) (lf 495453140528414790) (lf 139650057355316) (lf 11879686285)) (node (lf 1098981675319574676) (lf 2056371) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 3556941829) (lf 140200551833775) (lf 3293461) (lf 3556941829)) (node (lf 56628540153895) (lf 557076) (lf 3293515) (lf 56628540153895)) (node (lf 11879702695) (lf 15638257893) (lf 126459138850916) (lf 11879702695)) (node (lf 1107989974220062870) (lf 13946306041455445753914) (lf 1107989974220062870) (lf 1107989974220062870))))) (node (node (node (node (lf 155655) (lf 4228341811) (lf 17114816699) (lf 155655)) (node (lf 1220741) (lf 35738356260913) (lf 3293463) (lf 1220741)) (node (lf 100617059377319) (lf 1794139) (lf 3244381) (lf 100617059377319)) (node (lf 16040452263) (lf 15638241449) (lf 16040452263) (lf 16040452263))) (node (node (lf 1543577607) (lf 68723570810925) (lf 2089087) (lf 1543577607)) (node (lf 155037179535378) (lf 15369543813) (lf 3326245) (lf 155037179535378)) (node (lf 468400752277372964) (lf 1859683) (lf 3195245) (lf 468400752277372964)) (node (lf 12953460909) (lf 1957999) (lf 12953460909) (lf 12953460909))) (node (node (lf 1122439) (lf 139100905971885) (lf 17249067261) (lf 1122439)) (node (lf 1351717) (lf 6241787981) (lf 3178813) (lf 1351717)) (node (lf 1417261) (lf 9003074085041039229124) (lf 1376296) (lf 1417261)) (node (lf 1482805) (lf 1007667) (lf 1482805) (lf 1482805))) (node (node (lf 2951695242168969052172) (lf 140200686117051) (lf 3211529) (lf 2951695242168969052172)) (node (lf 125906229502117) (lf 4058707078566841466894) (lf 3342661) (lf 125906229502117)) (node (lf 15906349229) (lf 9076870068535266394278) (lf 138550679928886) (lf 15906349229)) (node (lf 34638307680279) (lf 16980549813) (lf 34638307680279) (lf 34638307680279)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 68726792364093) (lf 1089541)) (node (lf 1237015) (lf 35738289045536) (lf 3326235) (lf 1237015)) (node (lf 127004935774343) (lf 9224371956933029675162) (lf 3211615) (lf 127004935774343)) (node (lf 35737416622121) (lf 68726792429645) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 4765048839) (lf 12953559227) (lf 69827176546398) (lf 4765048839)) (node (lf 1794203) (lf 1468229558850871302) (lf 3326247) (lf 1794203)) (node (lf 97318121824421) (lf 1876069) (lf 3211631) (lf 97318121824421)) (node (lf 3691421747) (lf 1648386740299874350) (lf 3691421747) (lf 3691421747))) (node (node (lf 1384585) (lf 35738356244535) (lf 3162371) (lf 1384585)) (node (lf 55528894308389) (lf 7315628109) (lf 3309885) (lf 55528894308389)) (node (lf 4094009381) (lf 9003074083391570215076) (lf 139649252048936) (lf 4094009381)) (node (lf 33538661720085) (lf 2056437) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 3422740499) (lf 12953575599) (lf 3244301) (lf 3422740499)) (node (lf 1026915284316102788) (lf 16040714383) (lf 3260743) (lf 1026915284316102788)) (node (lf 7449485359) (lf 9076870067985174806694) (lf 126456722931776) (lf 7449485359)) (node (lf 34088551858198) (lf 16577781943) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 2483200005) (lf 9224227824150620029082) (lf 563017030879117372) (lf 2483200005)) (node (lf 1237139) (lf 140750441922748) (lf 3277089) (lf 1237139)) (node (lf 1035923583082487942) (lf 1567320846287716428) (lf 3318163) (lf 1035923583082487942)) (node (lf 26941055115281) (lf 16980484325) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 11208417415) (lf 16980091067) (lf 69826371108926) (lf 11208417415)) (node (lf 120958896734348) (lf 1044949476048404616) (lf 3260715) (lf 120958896734348)) (node (lf 1044931881915957384) (lf 59930430971973) (lf 3342703) (lf 1044931881915957384)) (node (lf 3691405331) (lf 17114718415) (lf 3691405331) (lf 3691405331))) (node (node (lf 918828891648401540) (lf 69823350956079) (lf 3227907) (lf 918828891648401540)) (node (lf 10773348923201055662084) (lf 5436465223) (lf 3277119) (lf 10773348923201055662084)) (node (lf 7315365933) (lf 61029808365639) (lf 125356405981236) (lf 7315365933)) (node (lf 32988905898004) (lf 2023651) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 14161207443) (lf 140200551866551) (lf 3178773) (lf 14161207443)) (node (lf 25841275035655) (lf 6241689621) (lf 3195211) (lf 25841275035655)) (node (lf 4228243471) (lf 7047274537) (lf 1884262) (lf 4228243471)) (node (lf 1107989974220161190) (lf 8389615675) (lf 1107989974220161190) (lf 1107989974220161190)))) (node (node (node (lf 11074117765) (lf 68723570860085) (lf 9445872513900345000124) (lf 11074117765)) (node (lf 12282159239) (lf 6778626117) (lf 3195173) (lf 12282159239)) (node (lf 26940786663433) (lf 8523604059) (lf 3228003) (lf 26940786663433)) (node (lf 11879702697) (lf 16980484269) (lf 11879702697) (lf 11879702697))) (node (node (lf 22541129293831) (lf 12953559213) (lf 9445881521099733975230) (lf 22541129293831)) (node (lf 122058542629014) (lf 181425459019852) (lf 3244337) (lf 122058542629014)) (node (lf 483375) (lf 486445941139456036) (lf 3342715) (lf 483375)) (node (lf 12550840499) (lf 1153052362330144944) (lf 12550840499) (lf 12550840499))) (node (node (lf 927837190414786694) (lf 11732696719620923932718) (lf 3318163) (lf 927837190414786694)) (node (lf 99517145063557) (lf 7449731143) (lf 3195205) (lf 99517145063557)) (node (lf 15906250925) (lf 495453140528414758) (lf 105565330604086) (lf 15906250925)) (node (lf 1098977826827436180) (lf 1859795) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 1243022085866012676) (lf 17114325175) (lf 3326229) (lf 1243022085866012676)) (node (lf 56627600613383) (lf 6375923735) (lf 3342667) (lf 56627600613383)) (node (lf 12819243183) (lf 128108608659625) (lf 138553766936676) (lf 12819243183)) (node (lf 9076653868811560468630) (lf 17114833147) (lf 9076653868811560468630) (lf 9076653868811560468630))))) (node (node (node (node (lf 141838207991812) (lf 4228341787) (lf 2072701) (lf 141838207991812)) (node (lf 1482901) (lf 35738356260897) (lf 3162395) (lf 1482901)) (node (lf 127005338443943) (lf 6376104027) (lf 3277149) (lf 127005338443943)) (node (lf 12819226767) (lf 15638241449) (lf 12819226767) (lf 12819226767))) (node (node (lf 4764803079) (lf 11658630518499585720364) (lf 69827243663455) (lf 4764803079)) (node (lf 155037179789339) (lf 1630279) (lf 3211559) (lf 155037179789339)) (node (lf 468396903785332744) (lf 6913040483) (lf 3244397) (lf 468396903785332744)) (node (lf 12953460905) (lf 69826438291535) (lf 12953460905) (lf 12953460905))) (node (node (lf 11342520453) (lf 16980091061) (lf 141304359002305) (lf 11342520453)) (node (lf 29140078370853) (lf 6241755205) (lf 3195197) (lf 29140078370853)) (node (lf 3288703013) (lf 9003074085041039229092) (lf 125355600674856) (lf 3288703013)) (node (lf 33538661834789) (lf 811059) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 1543675923) (lf 106115691372719) (lf 3227913) (lf 1543675923)) (node (lf 125905692565637) (lf 14027448519) (lf 3162439) (lf 125905692565637)) (node (lf 1433647) (lf 8781695141208057757862) (lf 139650191573046) (lf 1433647)) (node (lf 30239992635415) (lf 16443547829) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 1409359877) (lf 16845873339) (lf 68727664902236) (lf 1409359877)) (node (lf 3691175955) (lf 35738154827808) (lf 3178785) (lf 3691175955)) (node (lf 127005875364007) (lf 1810525) (lf 3244383) (lf 127005875364007)) (node (lf 26941189333009) (lf 68726792429613) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 9597689991) (lf 139101174472891) (lf 69827176546366) (lf 9597689991)) (node (lf 103364428988556) (lf 15503843527) (lf 3162411) (lf 103364428988556)) (node (lf 1044931881915957412) (lf 59930162520133) (lf 3244399) (lf 1044931881915957412)) (node (lf 3959857203) (lf 17114718439) (lf 3959857203) (lf 3959857203))) (node (node (lf 1207006484530044932) (lf 69823350956091) (lf 3187075) (lf 1207006484530044932)) (node (lf 55528088969221) (lf 6241755149) (lf 3162431) (lf 55528088969221)) (node (lf 3020201997) (lf 9003074085041038983332) (lf 100067638165556) (lf 3020201997)) (node (lf 32988906012708) (lf 2007267) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 225194276496244755) (lf 140200686117039) (lf 3211535) (lf 225194276496244755)) (node (lf 1026919682631049348) (lf 184723389923404) (lf 3293511) (lf 1026919682631049348)) (node (lf 4228243495) (lf 1908841) (lf 138551351017536) (lf 4228243495)) (node (lf 30239925518358) (lf 2056315) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 4630683653) (lf 1548349) (lf 68726725247036) (lf 4630683653)) (node (lf 12282159251) (lf 140750441922736) (lf 3293473) (lf 12282159251)) (node (lf 1035927981531652230) (lf 16980353243) (lf 3342687) (lf 1035927981531652230)) (node (lf 35737416572945) (lf 15906676941) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13355901063) (lf 106115557138605) (lf 572024230268092478) (lf 13355901063)) (node (lf 12819062927) (lf 647245) (lf 3309867) (lf 12819062927)) (node (lf 1044931881915941000) (lf 57731139018789) (lf 3252619) (lf 1044931881915941000)) (node (lf 3959840787) (lf 17114718383) (lf 3959840787) (lf 3959840787))) (node (node (lf 1216014783430647814) (lf 69823216705591) (lf 3252619) (lf 1216014783430647814)) (node (lf 10773348927599370608644) (lf 6376005711) (lf 3326271) (lf 10773348927599370608644)) (node (lf 7315234829) (lf 56631493189671) (lf 126455917625396) (lf 7315234829)) (node (lf 846776247694688404) (lf 2023603) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1220629) (lf 17114325179) (lf 3227925) (lf 1220629)) (node (lf 56628003282983) (lf 753732) (lf 3244363) (lf 56628003282983)) (node (lf 7449600047) (lf 7047258153) (lf 2064508) (lf 7449600047)) (node (lf 1107989974220161174) (lf 8523833435) (lf 1107989974220161174) (lf 1107989974220161174)))) (node (node (node (lf 11074183301) (lf 35738221977645) (lf 9445872513899808129212) (lf 11074183301)) (node (lf 12282159239) (lf 6778560517) (lf 3227941) (lf 12282159239)) (node (lf 26940786647049) (lf 8523604047) (lf 3309923) (lf 26940786647049)) (node (lf 12953460911) (lf 15906480301) (lf 12953460911) (lf 12953460911))) (node (node (lf 1188959098322862084) (lf 139101174472877) (lf 9445881521099197104318) (lf 1188959098322862084)) (node (lf 122058542596238) (lf 14631420108) (lf 3260721) (lf 122058542596238)) (node (lf 163831125229612) (lf 468429893160960036) (lf 1179664) (lf 163831125229612)) (node (lf 12148170899) (lf 1153052362061512880) (lf 12148170899) (lf 12148170899))) (node (node (lf 1187857) (lf 11732696719070832541742) (lf 3326211) (lf 1187857)) (node (lf 125906229469349) (lf 5302181903) (lf 3227973) (lf 125906229469349)) (node (lf 12684992677) (lf 468430992672604198) (lf 1490998) (lf 12684992677)) (node (lf 9002857884217955877012) (lf 1859763) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 1220755) (lf 17114325167) (lf 3211543) (lf 1220755)) (node (lf 56628540203047) (lf 770118) (lf 3178833) (lf 56628540203047)) (node (lf 16040468655) (lf 1908967) (lf 139653278580836) (lf 16040468655)) (node (lf 4228358203) (lf 16980599003) (lf 4228358203) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ce0f983d703f5 0x75e0eb83d103c1 0x10c20fdc1bb03ed 0x9bc0a1458587e2) (w 0xf3420f426584ca 0x6140fe426f8846 0x9240a1827b0876 0xd3a20fc26f046a)) (q (w 0x7aa1a4c349079e 0x35409f825901e6 0x113c22b849b0966 0xd3e003844d08aa) (w 0x7b20c4c18900b9 0x6b40f64423878a 0x161e1e581da8937 0x16262ac83950aa9))) (q (q (w 0x98e131826d0285 0x1072136c32706b5 0x13d22c5c3fd088e 0x9fc0a1458d8a76) (w 0xfac13e81f68b1f 0x164e1fe841a8b23 0x15ca2cac2530861 0x14ec244459786e2)) (q (w 0x166623f80928913 0x7aa2cdc1a10285 0x74a0b8c17502e2 0xe54137459d835a) (w 0x117622e84848b3f 0xaf425b851509f5 0xedc0a14485827e 0x168e16f82fe8b43)))) (q (q (q (w 0x16961f2823b0839 0x12e22d3c271052d 0x7da25cc13f08c2 0x4240f945a987d6) (w 0xcfa2d6c2690b57 0x14dc24045af878e 0x16c60dd81da8903 0x9ba2d9c1590285)) (q (w 0x76a1cdc3190736 0x9d40a145b5848e 0x16de1f581f884eb 0x106225bc4b7027d) (w 0x16d220fc41f07a2 0xa622dac1bb07ca 0x6b40e845b98482 0x16f61f884128b77))) (q (q (w 0x104a2dfc25303d5 0x163429645c1878a 0x10e22c6c3ab057a 0x14dc22a45c387fa) (w 0x50a2e2c0070966 0x49a119c233048a 0x114c2cc45c78032 0x73a229c00708a2)) (q (w 0x14dc27b4599835a 0xe861d083448b93 0x50a2e5c1ad03d5 0xcfa2e6c2350492) (w 0x84414045cf819a 0x117a108c0bf0176 0x334092445f88c2 0x17460e0814288c3))))) (q (q (q (q (w 0x7aa2e9c2530b95 0x98414a45d5878a 0xb9c1cf82be84c3 0x50a173c3bf077a) (w 0x884147439f880a 0xa5c11e82628baf 0xfc420745d98532 0x115c22a80068bb7)) (q (w 0x115e05580bc88ab 0x7da2eec2c9081d 0x7622efc10f0ba2 0x41c0a145e18376) (w 0x17162e2813e8bc7 0x7aa259c4b3027d 0xf0c19d45e5878e 0x13de27b82bc8bcf))) (q (q (w 0x8c612182310285 0x100c19180ad0619 0xc360af81da8487 0x10c22f4c3a3068d) (w 0x113400345eb878a 0xc8c221444d889e 0xff421d44038806 0x17b60d681ee889f)) (q (w 0x121a2e0c5c103a1 0x9dc22144878a72 0x17c604d80a28bdf 0x172202c4050bdd) (w 0x3140ea45ef8306 0x74c1e3833c8be7 0xf6c0ac81d88beb 0x50a0aec15d0836)))) (q (q (q (w 0x1372116c22d047a 0x3b40ec423d8a76 0x7e226ec141037a 0x2d22fbc0370072) (w 0xea424245f982c2 0x99c11643a9874e 0x9822fdc2970532 0x6940cf8143045a)) (q (w 0x2ac10a42618bf6 0x17ee05580b2842b 0x16ca2fec3950835 0x76c0f081bd02fa) (w 0xf7c0ec41e18532 0xebc21c45b3879e 0xf3c1ef81dc8873 0x117e22f80068bff))) (q (q (w 0x9d2300c11103f1 0x3a40ee427584f6 0xc9c1ae427b87ce 0x18161f681fa8c07) (w 0xd32186c30d03b9 0x60c05f4607872a 0x7ca304c27903e6 0x9d40fd460b82f6)) (q (w 0x1836193835e83f7 0x10ea0fdc3eb03f5 0x8bc0a1460f873e 0x182c14b4611847e) (w 0xe941b6426784ce 0x182e13481f286db 0xe7a309c3f1085d 0x1856220843d076e)))))) (q (q (q (q (q (w 0xa8415e85c909bd 0x6ec04d85908b93 0x10142c786148c2f 0xd32202c3e9075e) (w 0x10f230cc41907b2 0x186e1cf814304ee 0x78611d81e10529 0x10fe21f83d30881)) (q (w 0x7600e816101d9 0x17ba0b0c2ed0311 0xf5c2c341898062 0x27e04f85ac85db) (w 0x1862220c3e30bd1 0x9140ae458787c6 0x16b61f685de82bb 0x107a2d1c31f0b45))) (q (q (w 0x116c003441f87fa 0x1146228800688b7 0x4fa003c459000d 0x12c409f4459895e) (w 0x4fe25a813e895f 0x6e2258c4c10371 0x13cc15e41b98986 0x130627a82bc896b)) (q (w 0xaf2261c4f90579 0x13f415e44f389f6 0x13d628e8328857b 0xca227cc5210651) (w 0x147c19444fb8a36 0xca628c832889fb 0x133a1fdc53d07f5 0x14e427344cf8a72)))) (q (q (q (w 0x116629c845889cf 0xca225ac5390969 0x14ec24e43298a72 0x131e29d84c6893b) (w 0x114228cc53b0a49 0x14ec25744518a76 0x130629d84c0895f 0x119a27dc53b09f5)) (q (w 0x14dc23b44678a6e 0x127e29b849e88ef 0x137a254c5370951 0x14dc27544df8a6e) (w 0x12c629b84b089d7 0x128227ac53709e9 0x14c427044a18a62 0x12fe29884be89c3))) (q (q (w 0x1a276c53109d9 0x14c409f40078a62 0x130e29884c2827f 0x125a23dc51508f5) (w 0x145427144978a2a 0x13be28a84ee89c7 0x144a284c5150a11 0x145422d45138a2a)) (q (w 0x13ce28a84f288b7 0x11ca26bc4d909ad 0x1364252447389b2 0x123626c848c894b) (w 0x11a2256c4d90959 0x136423e446989b2 0x126626c849888fb 0x7ca0aec3e502b9))))) (q (q (q (q (w 0xfac20f44d98b5a 0x145606685f4883f 0x27428dc0970015 0x105c1c5834c8a3b) (w 0x147e0668342869b 0x148606685af039d 0x774186801b01d9 0x42c1f6836883bb)) (q (w 0x14c613a85a88a4b 0xcfc0a582c90909 0xebc1de4537867a 0x7c0ec45398702) (w 0x50c00fc4dd037a 0xa6414a815d02fa 0x7405a415d83c2 0x3f42e2401d83ae))) (q (q (w 0xff421e417d81ee 0x8ec1f2815c83c3 0x6f400f81da82bb 0x1ae03580a4803f) (w 0x85226ec0fb0c05 0x6d40f6453b837a 0x16a619783c88a7b 0x132e115813f0995)) (q (w 0x7ba076c15901d9 0x9a4148415981f2 0x16be0d983c88b5b 0x10ba2efc3f50825) (w 0xe4a2f4c16b02da 0x17a22f7c4b50a46 0x17560b581690baa 0x17d60cc84590975)))) (q (q (q (w 0xe4a30cc0170685 0x11142e1461d8296 0x78613e81e08c3f 0x8dc30a4621888a) (w 0xa4e224826b0526 0x7c2311c3c706bd 0xf22312c16b02d2 0x52420b4627864e)) (q (w 0x18ae14e82f68c53 0xf222efc21b0bbd 0xac1af43318662 0x5b40b486028c5b) (w 0x18c6193833c8c5f 0x18ce1f2823b0b61 0x972316c0290c59 0x33c30c46358412))) (q (q (w 0xf9411d85e08c33 0xb1c16683428bc3 0x93c1fc84308c6f 0x111422585708c73) (w 0x15bc22485828c77 0xb3419d463d8c76 0xcc620483308c7f 0xcc42f3c5e70821)) (q (w 0x190e00a81268c83 0x1072314c14b0c51 0x10761f283fd088a 0x164a322c3f9085d) (w 0x9161f28245073a 0xeaa323c0a50415 0xfcc20946498a6a 0xdfc1d783648c97))))))) (q (q (q (q (q (q (w 0x6340c984b68c9b 0x1946123841c8c9f 0x1852122c4450489 0xfac1358293034a) (w 0x97c14542938892 0x195626a825e8ca7 0x10ca32bc0f1024d 0x1004210443387f2)) (q (w 0x67c132860e8cb3 0xeaa307c449034a 0xb741af465b8a66 0x3ec193837309ba) (w 0x106e200841a8cbb 0x50a32fc3a50869 0x7e20cfc1a5033e 0x61408941a58cae))) (q (q (w 0x10b20c2c36906c6 0x9fc21d465787e2 0xcd417b443b876e 0xa842718528866b) (w 0xbe40aa80170722 0x94407f81ea8cc3 0x199611084108cc7 0x199e22c85230721)) (q (w 0x19a61f183950831 0x9a413386110529 0xfb430042678136 0xfa41d7860e8c03) (w 0x99e22582668c1f 0xd2a335c0850169 0x136c150466d8bfe 0x584221466f889a)))) (q (q (q (w 0x19c616e82ac82c3 0xd1a0b0c3db02c1 0xd1a339c39901ca 0x168c17246758656) (w 0x10fc0bf822c85cb 0x5fe2ec8271052a 0xa3a045c08b04f5 0xbe213dc2230c52)) (q (w 0xedc21f45a3860e 0xabe15783628bb3 0x2fa314c3e90772 0xfa421c405b80b6) (w 0x19de0d683c88873 0x169a2fec3e30bf9 0x10ea33cc449034e 0x94c144467b87fa))) (q (q (w 0x19fe02580a28cfb 0x106a340c2630521 0x91c2fe441b872a 0xbc41df468387fa) (w 0xf0417483bc877f 0xf06222867a85d3 0xd2233dc1c303f1 0x111420c43998732)) (q (w 0x1a161f183fd072a 0x18821afc0f106bd 0xc3c210462187d6 0x1a2625481028d0f) (w 0x171229dc2770a75 0x198c0f7824d00ce 0x6f40ec468b83d6 0x66c2cd41d981be))))) (q (q (q (q (w 0x41c0ce81348337 0x166e1f48362820f 0x1a3616683070579 0x1a3e1d783e906d5) (w 0x1a4612b82590909 0x9ba010c02101d5 0x1962137c2410896 0x117a32cc1430b9a)) (q (w 0x50a349c07900f6 0x117c3464695841a 0x104c0e88411002a 0x26c0f94697839e) (w 0x1a6e11284128d33 0x6b40d8801908a5 0x1a7617a81d103aa 0xb3419881510ccd))) (q (q (w 0x35234fc4130822 0x116c24f809102b2 0x105a0acc4b70966 0x1a8611281cf02a2) (w 0x2440f7802d0605 0x1a9616a82ac8d47 0xbda0fdc30d03f5 0xfa4227430d8d0e)) (q (w 0xe44208444f875e 0x1a9e1f4843c8d0f 0x1aa604e80430145 0x7d21dac3b5077d) (w 0x1342f841f58382 0x17c602680a2877f 0x113a355c1c10429 0xdc4306444f888a)))) (q (q (q (w 0x1ab61b886028c1b 0x1a0a20dc3e30835 0xe040834683888a 0x7661f381d8820f) (w 0x18aa318c3710c61 0xdcc26e46af8626 0xd9c1ea836a89bb 0xdd41bb857a86cf)) (q (w 0x15ee066859c86d7 0x17122e7c3270b9d 0x5ac0ff80670c5a 0x7bc09281d3039e) (w 0x18b607d81ad0b96 0x18b40928149039d 0x492316c0fb035a 0x3c0e946b18c5e))) (q (q (w 0xdcc09381ad0c5a 0xf221b9c32701f6 0x34c0e9462d89f2 0x7861f581e08d67) (w 0x1ad60ff820103d5 0x5b40b585e506b9 0xff422386a686bb 0x159430b85828bcb)) (q (w 0x143419046a78ab2 0xc4417b46b78982 0x1ae622f866f057a 0x1aee04781b503dd) (w 0x177618985dd05ed 0x1af6226847500f9 0x2a35fc14701ad 0x1af2360c099012a)))))) (q (q (q (q (q (w 0x104a361c08f0122 0x58c34a46c58446 0x2ec05880b3030e 0xc7421640b1817a) (w 0x108c21740bb87ee 0x61e27882ac82c7 0x1a5618e831f0909 0x1b1e22d84ab0201)) (q (w 0x128a231c44d08c5 0x10d2364c0d508b6 0x117c15e46cb863e 0xa3c126864e8d9b) (w 0x6c09746cf8516 0x54364401b826a 0x172a364c1cf03a2 0x1a44242861302e6))) (q (q (w 0x89410e83130622 0x195609f86548da3 0x1af2068c0d1039d 0x5b41d546d380ce) (w 0x14c408285d08dab 0x9d422145d183e6 0x1b5e1bc83648887 0x1b6627b84eb0559)) (q (w 0x1b6e0d680fb03d5 0x61a36ec0910d99 0x12e432446df88be 0xd1c01083448dc3) (w 0x1b8e27a83c88043 0x2fa372c0850145 0x842373c0350062 0xc0a019c0370066)))) (q (q (q (w 0x17ac0f5403788a6 0x1bae12586988dd3 0x1834376c2fd03e1 0x5340aa833c8ddf) (w 0x1bce04d81f88de3 0x16fe07d86230b7d 0x188e10d82230909 0xc0a231c463007d)) (q (w 0x103a37ac2ab0122 0x114a37bc3f30622 0x1bb437446f980f2 0x16fe07d82530b7e) (w 0x73a376c4b90a69 0xfc420846fb818a 0x1bfe0d781ce8dfb 0xcfa380c359024d))) (q (q (w 0x1832381c0cf053e 0x103a382c0fd0556 0x29a1f9c3f3060e 0x93c25b40a7840e) (w 0xb7415e420784aa 0x1c2607d86ba8e0f 0x73a385c37f06cd 0x6b414485cb0236)) (q (w 0x9c01681288e1b 0xac369470f855a 0x1c4e18082ff0e23 0x33e00780cf0255) (w 0xc0a38ac6d90605 0x19bc17b471785b6 0xa8418382f68e33 0xc0a38dc4e5057a))))) (q (q (q (q (w 0xaac38ec129004a 0x80414440fd81fa 0xbda100c1b9040a 0xeb231fc29d0c7e) (w 0x46c301860d05ba 0x14ac29a861d0c62 0xb7432b43ad8c5e 0xc52306c31f05fe)) (q (w 0x170a261c4c30a0e 0xc5230ec3af07d2 0x1b54322462f8576 0x1c86103831f0e3f) (w 0x14be297871f0965 0x1b5431f83c3085d 0x130238fc535057a 0x82c29683c70c7e))) (q (q (w 0x29432283f90756 0x191638f848d0972 0xc82325c3110c95 0x191435b471f8a22) (w 0x1c8e1c784108c8b 0x1c9607d86bb0d99 0x49c09581690205 0x1ca616d84b48e4f)) (q (w 0x1792395c02d024d 0x140c18a45e584e2 0x35c09d81b88a07 0x158434185668373) (w 0x1cb61fa86868d07 0xc4425a84850a46 0x1cc61fa84108e5f 0xaf4399c4ad0e4d)))) (q (q (q (w 0x140a39ac35905ba 0x1cb2281c4b50e5e 0x94c217472d8436 0x7c407c86de8e6f) (w 0xc0c16d82530b7e 0x49c35f81288e73 0x1a0e34185648e77 0x19ba39ec17704b9)) (q (w 0xfac2c0473f8022 0x10d23a0c1f907da 0x5541c9474386b2 0xb74242474583aa) (w 0xaa424247478cae 0xfc42ee82bc8e93 0x1c9a3a5c31d063e 0x12bc17084a706b6))) (q (q (w 0x49c0958169090a 0x10d418487068e9b 0x1c1e22d82070862 0x195c2c281770e8d) (w 0xab4277865a8e8f 0x114c03683c9064e 0x10c405d859504aa 0x15a415d82ff0056)) (q (w 0x196e14f83010612 0x15d2391c2230e45 0x92c129855f0c0a 0x130c16e82a90d96) (w 0xbfc163808d0ad2 0x189c156474f8602 0x13dc22f84eb00da 0x195c1f882dd057a)))))))) (q (q (q (q (q (q (q (w 0x1d3c2a946278056 0xbe4163865b0c4e 0xbec14f830105fe 0x117c1d682008c4f) (w 0xc9c1e4806d08b6 0x8ae11582888403 0x40c09e813902de 0x1c9c01f8197024a)) (q (w 0x131c25684690666 0x1b427484f10792 0xac10086df055a 0x8aa100c2c705fe) (w 0x6cc32781250192 0xc9c07d83c903ca 0x23c22d86df099a 0xbfc01585690402))) (q (q (w 0xc0415d83090622 0x185c2bc4201853e 0x130a1d6c55f0457 0xbec17c84c7858e) (w 0x107421d82328c2f 0x15d41fe83e9088a 0x185c15485790aee 0x189c100830f05fe)) (q (w 0x10762a982f905f6 0x97c07b81770c05 0xfd4205864f0512 0x117c03683c90ad2) (w 0xaa415e84f309ae 0xaa4392802b064e 0x77415a465b8056 0xf7412182bf05e6)))) (q (q (q (w 0xebc1b183cf07be 0x15d416983e906fe 0x15e4043865b0db2 0x189c100841d0aa6) (w 0xbe4163829b061e 0xc0417f802b054e 0x77617d829f065a 0x7604382390039)) (q (w 0xc3c0ee82018aa6 0xf220eec32d05f2 0xc2405d82ad06aa 0x141418a82438576) (w 0x1b426d84df09ce 0xac163866f0542 0xff433442d385fe 0x6438086d885e7))) (q (q (w 0x195c16e85c90022 0x21c2da43638622 0xb4e169830087bb 0x92c1f687430ad9) (w 0x3c40dd81f303f2 0xdec32f8366883b 0x15740f480fb0ada 0x2342a8856b083a)) (q (w 0xd9e07882ff054e 0x12c408182430e91 0x40e25784a70966 0x94c2df86710869) (w 0x64c32784ef0206 0x49c0b483670c72 0xc00880190256 0xbfc01582c705a6))))) (q (q (q (q (w 0xac16383630602 0x154a081c30105fe 0x19bc0478243875a 0x1a0a169c02b058e) (w 0xf240d585790b6e 0x120404943638612 0x1ccc27c436789ee 0x24a1d6c12706ae)) (q (w 0x1c9c255841d88ba 0xeb41b183670552 0x49c078802b011a 0x15d41bd868e86c7) (w 0xeb62b983678af2 0x3c42a9836301f6 0xc0088019024e 0xa9c163830105a6))) (q (q (w 0x7ea169c10305fe 0x15741f380870376 0x7ee2a8856b0ae2 0x4e40b780d70249) (w 0x102c327828904be 0xca425283c907ea 0x136c27284e3099e 0x19bc15082a900da)) (q (w 0xd8e01582c70b92 0xc44242821b0a05 0x133e10d87308903 0x137e28c872d095d) (w 0x12041548727094e 0x4ac09381690326 0x140e16380110032 0xac04681fb06c6)))) (q (q (q (w 0x171c33743638622 0xeb228cc73f01f6 0x19bc00c812701e2 0xd8c047873f0a32) (w 0xbec163810305a6 0xbfc01582a705f2 0x167a081c1dd0602 0x15cc2bb823b0896)) (q (w 0xa82169c30f0aa6 0xeb6251836389c6 0x13ac00c87010559 0x195c16e84f70b92) (w 0x15b618082ff0056 0x8e41f385b10abd 0x154c2b980870b6b 0xa9c1b3801c8b8f))) (q (q (w 0x3c41b3c55305fe 0x14643378019024e 0xc3c2b685c7011e 0xc0417f802b058e) (w 0x171a169c2d30622 0x40c169873f011e 0xac17c82fb058e 0x40e0ee830105fe)) (q (w 0x15720eec45f0e0d 0x1212169c56f07ba 0x12ca28cc2a901ee 0xf742b3456d8d12) (w 0xb4e16985508c4f 0x4aa321c00f0c85 0x1b5232dc00f002a 0x1c4c32d81930dda)))))) (q (q (q (q (q (w 0x10d437482dd02e6 0x18e417f85bf04a6 0x107620e864e8cbf 0x114c01580670cb6) (w 0x19c2b486390cbe 0xc0417f802b0206 0x16de0dd85b68cbf 0x160a313c6270abe)) (q (w 0x12022dbc5650b6e 0x1d0415483570e06 0x157c18980f10376 0x64c07886270b6e) (w 0x5432d8127031a 0xc040468713001e 0x19401f45b785fe 0x19a632885788c4f))) (q (q (w 0x15e42ba837f0d1d 0x5409380f101f6 0xbfc1538713001e 0x197c2b486718b6e) (w 0xdb42ba46838206 0x76c1eb83df086a 0x18cc2af81e901f6 0xbfc15383e50476)) (q (w 0xf9c2d8436d81e2 0x1a2611c8565003a 0xc4c18887350cad 0xac18780770d12) (w 0x1c4c0078015024e 0xc0417f81c50206 0x7a42c285768d13 0x54093836d0d12)))) (q (q (q (w 0x40c03b8713001e 0xdb60e286830602 0xbfc341c02b08a5 0x18cc2af46898602) (w 0x63e0c784b28c67 0x28c07180450015 0x76c0df81d70d02 0x1c42347c3e50476)) (q (w 0xc0417b82ff002e 0xdb61b681c50206 0x1ba6063821f03a9 0x75409582850bd5) (w 0xa16008801903a6 0x772376c07b0df1 0xbec37482c7050a 0x193c10f867c83bb))) (q (q (w 0xa1622a845b0966 0x75237cc0170dbd 0xaf2380c0c70292 0x10d421882dd07ee) (w 0xfdc16e84c28e0f 0x81a1fbc431086a 0x19ba1b1c3f706c6 0x23c2ce8711819a)) (q (w 0xb1c18082ff0056 0xd8a396c2f905f6 0x7740d881d3019a 0xbfc01585690dd2) (w 0xbec16384070602 0x7742b4473385f2 0xac17c87330006 0xa12399c30105fe))))) (q (q (q (q (w 0x15a431c85d301e6 0x1ec18082ff0056 0x1bb4142c65f00f2 0xbfc015865f0e66) (w 0xb741d546398602 0xfe40f5843701f6 0x10de09e82570366 0x14521b6c36d0aa5)) (q (w 0x1cb232fc0cd0e8a 0x118a396c59d0196 0x1cd6095873380ca 0x10ca0a9c14902a6) (w 0xb7c0a9822904ae 0x132435286df05ba 0x54c0e7443388aa 0x95c2598057018e))) (q (q (w 0xb0c36f86db04b2 0x1a4c27282a1056e 0x1e403d845508e2 0x31c1a7473f835a) (w 0x3ec2194741835a 0x10ce1148149024a 0x99c2af4743839e 0x1d023a2c72d04cf)) (q (w 0x30c3a18741819a 0x132413381ad086e 0x115427885350926 0x1d1403d80790d26) (w 0x101c31c828306da 0x99e18082ff0056 0xb1c17f83630add 0x1d1a1b1c2f905f6)))) (q (q (q (w 0xd8c31cc311043a 0x31c34481b103a2 0xb1c17f80cb019a 0x1d1a1b1c2f905f6) (w 0x7742b78311044a 0x74c0ea81b1035e 0xc0417f802b06c6 0x77617c82fb058e)) (q (w 0x1c9c1ac86570451 0x12cc22c84a9098a 0x4ac0d781690e02 0x440e981d5024e) (w 0xc0417f802b0196 0x18e42bb436385f6 0x6c40e981d1018e 0x77414183630d12))) (q (q (w 0xbfc17c82fb058e 0xc0417f802b0dda 0x774142872c83bb 0x12ca142c36d04ce) (w 0xd8e2c2822504b2 0xa1414180c30865 0x10dc3a081cf06c6 0x13c429a84930992)) (q (w 0x1cb403d869308aa 0xdb40ee81ad011e 0xc0417f802b04ce 0x1464254872683bb) (w 0x10c2133c1270966 0x166a141c3f903fe 0xa161bc83af0656 0xd8e01580cb08a5))))))) (q (q (q (q (q (q (w 0x1a0c008841d0255 0xac1b181d3035e 0xb1c065871086c7 0x1bc4206839286db) (w 0x117c295866f0a2a 0xac17c82fb058e 0xf1c0ea830105fe 0xc44114441d83a6)) (q (w 0x5a422c8267098a 0x44093812b0e02 0x74c0ea81af083a 0xbec163836306da) (w 0xc0417f802b05f2 0x15cc1f1860686c7 0xc241e483250536 0x88406680c50aee))) (q (q (w 0x141c27082a086db 0xdb420ec2c7062a 0x13f21b6c0cd0442 0xaa4194443389e6) (w 0xf2415085c909b6 0x10de163841d0816 0x4a401f82ef00c9 0xf8c2c5857880cb)) (q (w 0xc442bb85690ae6 0xdb410b830f086e 0x6c40e981d1019a 0xbe417d83630006) (w 0xd8e0ee810305fe 0x13da1b6c3eb03f9 0x63a270c3130622 0xe0c1a4418f832a)))) (q (q (q (w 0x118c0934195872a 0x1154259818f02d2 0x141e10e86fe88c7 0x6622c5c2b70c5d) (w 0x18be177860780c2 0x49231cc7330251 0x4920bec17d08c6 0xfec0a483c906ae)) (q (w 0x13240be82250452 0x10342c5468388aa 0x147c2e785210dbe 0x1a4c285807b05ea) (w 0xac37683628a3f 0x114a290c30105fe 0xbfc01585cf80ce 0x16dc2a946898602))) (q (q (w 0x774344801705ee 0x181a2dbc52106c6 0xcb410046ff823e 0xbdc18785690b8e) (w 0x14841b18689002e 0x3cc25942018b6e 0x19ba290c12506c7 0x16de17c82fb058e)) (q (w 0x1c622e3c0fb0d15 0xfea344c2b70b16 0x1672184c3090406 0x16da1fdc07b0196) (w 0x14822bdc3fb0af6 0x73c10f82190c9e 0x142c344468b835a 0x13c032468988be))))) (q (q (q (q (w 0xb3c162863880cb 0x14040b8806580ca 0x119422a846d08be 0x15c032417188a2) (w 0x11b422f850102e2 0x1144232845508e2 0x18ba032c6df01f6 0xb143034171809e)) (q (w 0x47c02b8171059e 0x117c280806506ba 0x3ec25e847108da 0x115424980c30dbe) (w 0x47e0ba805680cb 0xb2c31c835d0dfd 0x19417b866f0586 0x6b406385c70186))) (q (q (w 0x47c07d84bd0926 0x11c434486df0db6 0x1ad4231406588aa 0x4940e7811f8292) (w 0x1a2436f80fb00ca 0x4743034065835a 0x4f435a81498e6a 0x54c027822902eb)) (q (w 0x1a94061829d05be 0x73c34582f70dbe 0x194066851f06e6 0x117c278845b035a) (w 0x132425e849308da 0x944259406588aa 0x65c1e482890412 0x1b3c2e380c109fa)))) (q (q (q (w 0x6b43458221018e 0xd8c31c42cb8926 0xb7c1e4804f07ea 0x1b7c35284fd056e) (w 0x11b422f84f108b6 0xb2420b42cf88aa 0x138435c82f706bb 0x5ac259436388aa)) (q (w 0x46c1fa85cb08e3 0xaa427e82cf0792 0x6b406381cd06c6 0xb3a08dc45b08aa) (w 0x874112846302fa 0xb2c061811b039e 0x1154249845b035a 0xb7c23187348237))) (q (q (w 0x1a94027821d0186 0x73c34586a10dbe 0x33428f83730d5e 0x124c2bd80650236) (w 0x115422d84f108da 0x23c0d683fb08be 0x5e425940658122 0x46e0d981e503ce)) (q (w 0x7960f582090791 0x15a42a9868f0aed 0x19438981028413 0xb3e100830105fe) (w 0x154a1b3c3670ad1 0x3ec18783670ce2 0x5409382f701e2 0x40c167800f002e)))))) (q (q (q (q (q (w 0x80418082ff00ca 0xbcc2b5406583ba 0x1a142ac41038ade 0x15c20eec55b0aaa) (w 0x18f40ee85a50206 0x117c295865e8207 0x159a0eec29f0362 0x1a142b9420184c2)) (q (w 0xb3e310856084c3 0xc408a42f38d0a 0xf6c1db83af06da 0x4561f5843d087e) (w 0x167c10b85f30b0d 0xc3c1794367872a 0x8342d042f38636 0x57c1ea86150b86))) (q (q (w 0xf8c1c18195068a 0x11141fe85fd072a 0xbdc167829b0636 0x2fa167c31b05e6) (w 0x45604d827d022a 0x17bc29485090b15 0x168c37486370726 0xbce06682f90a2a)) (q (w 0x1caa0f0c1e10abd 0xc6c0f0436d804e 0x940934373888a 0x1941b985768727) (w 0xc0c014839287b7 0xf6c2bc436d86da 0xf6e03d85c88727 0xa2414581970181)))) (q (q (q (w 0x10fe06381cd040e 0x173415f827900b5 0x26c0588421015a 0xad401d81a480b7) (w 0x16c18b82bf05e2 0xdb42298303054e 0x3141ea83d907be 0xe541c18195068a)) (q (w 0x157c2b9809b07c6 0xf6c14d82c1032b 0x1e403d8077034b 0x3ac12485f8856b) (w 0x6541c182a5068e 0xf8c1ca805b07b2 0x19418d855f0ae6 0xb0417b830f038a))) (q (q (w 0xc6c15a82f70986 0x185c03c807b00ee 0xe4c032831d063e 0x18dc315405b8aee) (w 0x1e422f80eb857a 0x334179836d00f6 0xe4c18e831f00b6 0xd9c2b9405b80ca)) (q (w 0x45608a8564832b 0x452100c2010ae1 0xc6c31e8201059e 0xb062258568856b) (w 0xc3c14d8577032a 0x9ba0cac2f905f6 0x9be2b98569072a 0x9bc18781a505ed))))) (q (q (q (q (w 0x15dc03c807b00ee 0xad418e831f032a 0x18dc0ee41958636 0x33417c82fb03a6) (w 0x8041b98114834b 0x19402d831b0c7a 0xc7418f80ea822b 0xdb40d28693022a)) (q (w 0x19402d8195019a 0x3ae0f0857880b7 0xa7c34681b108bd 0xbe417d851503a6) (w 0xb6c01b4115819a 0x45414f81b1006f 0x45606682fb03a6 0x1ba0bec1af02f9))) (q (q (w 0x168c20e406f811e 0x6561fd82f905f6 0x69628b86890641 0x13e41e4843f0616) (w 0x1a4c34580c70b8e 0x1134247845508b6 0x6b4351819500f2 0xae438d41dd87f6)) (q (w 0x1a4c0d281e18576 0xfe4105420180f2 0x31c0e6834f04ae 0x10ac1b0426f835a) (w 0x54a15ac0fb0db6 0x80c114813900ae 0x80e15a84f90792 0xaf4161826f039e)))) (q (q (q (w 0x1cfc18e831f014a 0x1a4c0d680c30402 0x122c22684c5091e 0x1e4228846f000e) (w 0x1e434981a48403 0x3ec214862c834b 0x80a114c1ef03da 0x9bc0e7822905fa)) (q (w 0xb140d280c3014a 0xbdc18383150b16 0x1a4c28581dd0402 0x122c22684c5091e) (w 0x1e4228846f000e 0x1a8c1fd8065032a 0x5c2052c05b035a 0x54c0278735023a))) (q (q (w 0x113425d846b05de 0x10f41f48574823b 0x15c08e417187fa 0x114423780cd01e6) (w 0x113424780c3053a 0x33408f8460823b 0x47c280811c823f 0x54c0278148823b)) (q (w 0x3cc08e82d705c6 0x33414e80c3023e 0x12ec247846b0d26 0xc5208ec079089a) (w 0xbda08fc637060e 0x142c066811f023a 0x116c22a868b0d26 0x3342ce81cf00f2))))))))) (q (q (q (q (q (q (q (q (w 0x6b41fd86a3014a 0x19ba02dc06500b6 0xea41b040a58362 0x13d428680f70642) (w 0x47627b84c1090a 0xd8208fc4e50541 0xa8426d832901ee 0x474170811f0972)) (q (w 0x87420584370792 0x2940e981d1018e 0xbec2d182f90626 0x138c2948686814b) (w 0xf140e3811d8542 0x13f20a4c36d018e 0xd840cac2a109c6 0xf2418182e10052))) (q (q (w 0x74420584370b92 0xbe418980a50292 0x1d32052c2fb0b46 0x6bc112816904ce) (w 0x754093812b078e 0x4065801103a6 0xbec2d18313014a 0xb2433740a585f2)) (q (w 0x7241e282f5082a 0x1e403d81cb06da 0x115401b84e08293 0xde03c807b06da) (w 0x2940e5814905ee 0x105c16483908293 0x69629582210d42 0x1b5a0e3c30b0791)))) (q (q (q (w 0x7261f4832b075e 0x7761f5826b0879 0x73410e86830dbd 0xae422983630606) (w 0x1d2c0d282a1056e 0x1e403d869309ca 0x69605282f50292 0x14a4100c391082d)) (q (w 0xbd403d82a109c6 0xd741b681cd018e 0xbd40d2836d039a 0x696032805b014a) (w 0x80e16d80930605 0x1a4c00382bd0906 0x1cba114c07900f6 0xc82133c313031a))) (q (q (w 0x14341338289040e 0xc4c18384f30982 0x1354060865284cf 0x9be25b813f092e) (w 0xad61c884f50a4d 0xfd439882c38792 0xd840cb818d04de 0xc0c01280290252)) (q (w 0x99c16d82e1063e 0xfc434342678626 0x1304294850d0642 0xb16189830709e6) (w 0xad61e482b50821 0x157c2b4844903b9 0x15e41b082b507de 0xb8418f83030052))))) (q (q (q (q (w 0x8a413382c505b6 0xc4c01b80c7039a 0x5240d282f7060e 0x16c032831b014a) (w 0xf241c7817c806f 0xc0c36f83270c62 0x8a422982bb0616 0xdb408a807b00f2)) (q (w 0x19401b80cd0d5e 0x23c337403780b6 0x74418984370606 0xfec17c82fb0b46) (w 0xd82052c1ad0d46 0x5ac31c411581f6 0x13c0ac80f30b96 0x113423581ad018e))) (q (q (w 0x52420581ce8293 0x45427c83c907ea 0xb8c17082cb0186 0xc4c27082db05ae) (w 0x123c22a845b0d26 0x1a8c0528079089a 0x7820a4c3fb035a 0x1a8c052869307f6)) (q (w 0x145c190417d835a 0x73c0638200834b 0x4920f0c2b7035a 0x12dc07985cb02d6) (w 0xfd40f081cd044a 0xb8408a84f90792 0x5240be81a505b6 0x1a4c22d852b0e96)))) (q (q (q (w 0x16c03280a500f2 0xdc0d686a307f6 0x11840b585ca814b 0x89422d84b701e6) (w 0x16740e78079043a 0xfec35180a5019a 0xde02d8037035a 0x154a02dc4a30371)) (q (w 0x15dc2af85690bc2 0xa41d6873a814b 0x416d8303004a 0x5f600085c90293) (w 0x153c2a883fd03b9 0x5c2e441a58ab6 0x7761ec83448373 0x154c0f0c3dd0abd))) (q (q (w 0x692100c0370aee 0x6962ad8551088e 0xd12114c4290791 0x1604195839506f2) (w 0x4541f282610afe 0x98635b82db05c2 0x193a133c08f0a79 0x4409581930e42)) (q (w 0xaf4299845f0032 0x99c18f817d09e6 0xa6c13082530b7e 0x6d411482668577) (w 0x10641ca856a836b 0xc0a114c3e50b4a 0x4409382ad03ce 0x6d41e4845f0032)))))) (q (q (q (q (q (w 0x49a162c31f09fa 0x1aec22f80190022 0x8a616082288597 0xb2c07d82c507de) (w 0x13cc26082bd09d2 0xaec130831f02fa 0xa6c18785a30aa6 0x15dc17c82fb058e)) (q (w 0xaee013873a84c3 0xaec18142c181f2 0x1274228809101f2 0xb3e01b85528577) (w 0x139c178c0fb0559 0x129426d82c10596 0xbce15c871b0542 0x2443374315802e))) (q (q (w 0xae418a830300ce 0xc5600b803700ca 0x23c35d82f10605 0x144415d84ed000a) (w 0x19418a83210a1a 0x19ba178c017006e 0xb6c0a4830300ce 0x5c1788315856e)) (q (w 0x19401b820104c2 0xbdc187866885e3 0x1ce2167c2cf05e2 0x1b0c178c25304ce) (w 0x64c257434f802e 0xeac35e852d0cb6 0x58c0d980f901e6 0xd7612981ed03e2)))) (q (q (q (w 0x132c24a80c10515 0x13d41e483f9027e 0x64c0cb81e70a5e 0x5432d8127031a) (w 0x16fc1ae86c3001e 0x98418f825304ce 0x1434179832086c7 0xb3c2bb43678576)) (q (w 0x19401b820106c6 0x99c1258170859f 0x18ec00b831b06ce 0xbcc38f41718af2) (w 0x3ec15586bb000e 0x19ba003c01702e2 0xaec28683210572 0x1c18180670122))) (q (q (w 0x1e00b8315002e 0x18940c781470be9 0xb0438781b3093e 0x13a437c86a306da) (w 0xab20b8c0170576 0x140da84fd09de 0xbf418f8171031f 0x40a0b8c261000e)) (q (w 0x1c1fe82f7061e 0x80413082cf0af2 0x4640328037080e 0x196c0c58208800f) (w 0xb3c181808d0d86 0x19401b826100ee 0x40e08c84070402 0xeac1e481e302c5))))) (q (q (q (q (w 0x8a427d853307de 0x49c31284e909de 0x3c00a865b055a 0x51c25942098002) (w 0x1c3c0d9849f0c4a 0x13a4351836d0582 0xc7c10482bb0dbe 0xbf417b830f000e)) (q (w 0x80413082cf0206 0x4640328037080e 0x804003831f031e 0x4640328103080e) (w 0x1e08c80370aa6 0x5c4081c6c30605 0x8041308007002e 0x19420382cf006e))) (q (q (w 0x190c35e40078232 0x3ec35d86f502e3 0xdc0328261000e 0x1e08c84070402) (w 0x155a0c7c1b303c9 0x7962a8855b0bca 0x1f2104c6350791 0x99a114c6bb0c86)) (q (w 0x117c07980690412 0x82626b80170596 0xaae23c84a101ad 0xf2215dc15101ad) (w 0x136c271832900b6 0xdb400280170542 0x16c18581b880b7 0x46401b80650292)))) (q (q (q (w 0x136c19483c880b7 0xc2c35c82a100d2 0x46410080650372 0x1c5a160c05b002e) (w 0x19402d82c10b9e 0x1cea02dc119002e 0x961818029004a 0xb061b686bf0e1e)) (q (w 0xb042e782ad0605 0x1434288849d09da 0xae416485db0642 0xdc032805b056e) (w 0x5c17a81190402 0x128416d802480b7 0x1f423a8479096a 0x1b62012c0050002))) (q (q (w 0x173c181831585b6 0x130422e82028653 0x5439384a70956 0x941948003001e) (w 0x7ec045851c8407 0x80a045c55d0376 0x16c17b83070626 0x46403280370402)) (q (w 0x5f4179830283f7 0x46401b80650122 0x7fc1c8841485e7 0x135c293825d0276) (w 0xc2c1e484f909ea 0x55434843298d6e 0xca418e85bd0bb6 0x1a435d826701e6))))))) (q (q (q (q (q (q (w 0xc0c16d82f30d7a 0x46401b80650d86 0x15dc00b82f503f6 0xb041044155800e) (w 0x145c24e84fb09da 0x5c190850d0a22 0xb042ed85768583 0x55415b82b90592)) (q (w 0x1c08c803700ca 0x15d20aac2f503f6 0x15da160c5730392 0xbce18386b70626) (w 0x78c32d86d5085d 0x14cc0da83c90d7a 0x8a427984f501f2 0xfc418984e108fa))) (q (q (w 0x19418380370e96 0xbcc2bb81b58232 0xbdc003811900ca 0x15e20aac1fb02aa) (w 0x1b0c32180f10582 0xb6c181831f006e 0x7ec08c806502aa 0x78e1fa85ae82ab)) (q (w 0x1afa045c08b0ad5 0x11e41b680fd0942 0x46401b807d0d7a 0x5242e7830281fb) (w 0x157a0a4c2b705b6 0x16d404541fb8526 0x72045c5530ae6 0x154c2b482298b6a)))) (q (q (q (w 0x17740dc82f7061e 0x22c18e831f07e2 0x1dc08c8065006e 0x46401b81708117) (w 0x55407d86bb0dea 0x22e00385770116 0xb2c27580fb0589 0x154c0fd857882ab)) (q (w 0x464032831b006e 0x62c14841718ad2 0x6411c82710256 0x28c01d85b70af2) (w 0x234047808705f6 0x5f435b82db0606 0x1942d182fb006e 0x15a408c82f90626))) (q (q (w 0xdc2a9808b02e2 0x18f414a403b8232 0x160c13881718472 0x46401b803b0ab2) (w 0x8a2003c569000e 0xee08c830f010e 0x2c148815b0cd5 0x2a4018822d0286)) (q (w 0x2f405f81830156 0x153c04d826903e6 0x552018c30f0076 0x1d2c27084f302fa) (w 0x19418f831d006e 0xee18983f10232 0xdc17c82fb0062 0x1c2b4808b0636))))) (q (q (q (q (w 0x802003c11900ca 0x194045800704c2 0x3f2003c119006e 0x3dc09240318e12) (w 0x105c11184af01ae 0x144c164849d0c9e 0x16c19086b70a1a 0x5c2ef803700ca)) (q (w 0x22e08c800705ee 0x141b682ab00f9 0xaec0c6812482ab 0x1c6c1ab84a50972) (w 0x1a436283030792 0xae418583f300ce 0x19402d808b01fa 0xbdc00b85df006e))) (q (q (w 0x5c0a48119000e 0x46401b806505ee 0xc0c16d86b680b7 0xc1c01b86d30117) (w 0x526189811900ca 0x24e04984df08fd 0x64c24082db0606 0x524001865b031a)) (q (w 0x16c1838313004a 0x1c08c803700ca 0x13d40e3832080b7 0x3cc09f84b30a22) (w 0x55435e80690d76 0x4fe361830305b6 0x192c20b82c90d6d 0xc42ef813f0446)))) (q (q (q (w 0x5c361830305b6 0x1c02d803705ee 0x22a018c11900ca 0xc1c02d80370d86) (w 0xc4189811900ca 0x102c37184b2827f 0x125c32741498436 0xad414583f50182)) (q (w 0x5260f381e90292 0x3ec24082db0606 0x190c0c68193032e 0xc4189813f0cb6) (w 0x16c003811900ca 0x88c34f81248063 0x9541278207032e 0xd5439d8613007e))) (q (q (w 0x1a418183c906ae 0x13cc01280fd0da6 0xfc42ee8203063e 0x11a42528037063a) (w 0x1c03280310e96 0x64c24040258232 0xbdc012865b031a 0x19418f831d0372)) (q (w 0x1c01883f10bba 0x6d417b40258232 0xc7c012834f0b7e 0x46401b80650062) (w 0x6541e44025800e 0x12e408f40318816 0x1b4018836101ee 0xb6c170830308a6)))))) (q (q (q (q (q (w 0x88c10d817d0d6e 0x6340cb826e8063 0x4941d680d6807f 0x16c0b7856c80b7) (w 0xad41fa803f0512 0x16e060828e807f 0xfc1ad83c30239 0x134411e82a0807f)) (q (w 0x4e40c9828904be 0x114c036803f0276 0x1adc16d82e10606 0xbec01b803102fa) (w 0xbe418980650b46 0xc608c8007004a 0xc0c0c681930125 0x6400885030256))) (q (q (w 0xc4c17d817d0006 0x1c01285a305f2 0xe08c8065006e 0xc018831f0b91) (w 0xc4c03285a305f6 0xe08c802505f2 0x23c01b817d0b6d 0xec35b82db0606)) (q (w 0xbe418985a305f6 0xc08c8065004a 0x64c0cb81488063 0x440958127031a) (w 0xc0c08a80310032 0xec35b82db05c2 0xbe418985a305f6 0x19401280070006)))) (q (q (q (w 0x46400382cf0232 0x1e37882268007 0x4628c86b10909 0x1b62012c5190d61) (w 0x1b4c18182db0022 0xfd419c838f06da 0x1943258413082e 0xa7c3578119006e)) (q (w 0x1a008c00305ee 0x1a435e403187ea 0xce4197836d0792 0x103a01dc30b07e6) (w 0xccc19c84cd0062 0x173c03e836d08f6 0x1adc16d830300ce 0x19401b80110076))) (q (q (w 0xbdc14f86af0232 0x1a41e440318006 0x176c23e832f00fa 0xa7c01883f10e96) (w 0x46401b806505ee 0x15a2018c2f90006 0x22a00ec553003a 0x5bc309403f80ce)) (q (w 0xfc42f4812502e6 0x1c0c19387268127 0x1f4000800f002a 0x6dc01284b68003) (w 0xcf4204838f0792 0x10242d44025864e 0xc4187801c81af 0xc08c8037065a))))) (q (q (q (q (w 0xb6c07a871c8063 0x11ec25a84590c9e 0x3d603e86bd08ea 0xfc1f885a90bb5) (w 0x88c01d80f500d2 0xbdc2ef8011053e 0x1abc01b806505f2 0x90a008c1190006)) (q (w 0xcea01dc119006e 0xfe19380250662 0x623b84a90001 0x1427980250db1) (w 0x35c3118410804b 0x24c012830300da 0xea438a402587e2 0xf2421781b700da))) (q (q (w 0x940648333040e 0x1abc18f84f307e2 0x46403283070006 0xfc36c4025800a) (w 0xbec03380690606 0xc7c2798005004a 0x4418380030d5e 0x46401880650076)) (q (w 0x104410d84b0804b 0xdb419983390792 0x417d829f08aa 0xc7c1f884f7004a) (w 0x19400883070076 0xc400186af006e 0x7fc20a40018232 0x135c104825d065e)))) (q (q (q (w 0x1b640c3830b063a 0x1aec13380f301f6 0xbdc17c86af000a 0x19416d80030002) (w 0x11c409440258232 0x9c0d981f10192 0x11dc35180f906da 0xc0c012807d0d7a)) (q (w 0xbe417b829f0d86 0xc0008119006e 0x9e34886b6804b 0x1aec18180fb0629) (w 0x43578005011e 0x46403283070006 0x78c231811a8063 0x1154197838f01ae))) (q (q (w 0x89c02781748077 0x12f4236841102a6 0xcf41e184550992 0xb8418180c30076) (w 0x138416d82d705c6 0x1941b684550926 0x46401b80010d5e 0xc14f80250062)) (q (w 0x7ac1e284108077 0x3cc061863902d6 0x13c00382d705c6 0x124c26484e10966) (w 0x1abc032845508da 0x940188119006e 0x78c19c80c9053e 0x4001803b0666)))))))) (q (q (q (q (q (q (q (w 0x7c416d8026800f 0x1c04880f90606 0x4357803b0192 0x19401283070006) (w 0x9c32240078232 0x4357811900ca 0x30c03040278006 0x12dc2fa84970077)) (q (w 0x123c01d8198807f 0x1ac2458487097e 0xc0c0f4803f0416 0x9c16d82d705c6) (w 0x4c067864301e6 0xf1c19386bd001e 0xdb4204838f081a 0xc1c01b8343067e))) (q (q (w 0x94018811900ca 0xc000800705f6 0xc0c39484748027 0x4c00a86c300fa) (w 0xc1c018800705f6 0x46401b8065004a 0x1e00180010d5e 0x78c009c4630a41)) (q (w 0x9622a832f071e 0x1a009c4550025 0xdb401240118022 0x88c00940258672) (w 0xcf41e184110436 0x9440bc401386da 0x193c17182e101e6 0x115422d84e10966)))) (q (q (q (w 0x244178808a8077 0x32419981e30076 0x1abc14f80250026 0xc1c00380030002) (w 0x44018811900ca 0x122432384ae8027 0x7a414580c10922 0x65c01382db0606)) (q (w 0x1af40678643031a 0xcfc1b683c7064e 0x1941838007006e 0x4c17d80310232) (w 0xc1c784090002 0x3d2012c011081a 0x9400a83310366 0x1c3578037071e))) (q (q (w 0xc408c8065060e 0x400982fb0022 0x88c07a40018006 0x42f386190436) (w 0xc1c018801305f6 0x46401b80650022 0x600380030d5e 0xb4c2bb86330349)) (q (w 0xbbc313812a800f 0x324318853702ae 0x180c07b851900ae 0x30c1e4842707f2) (w 0x11cc24c84ff064e 0xaf425a86d908ce 0xb6c003831d09ee 0x1dc03480670606))))) (q (q (q (q (w 0xc6c01b800505f2 0xa7c000811900ca 0x15a2003c003053a 0x4635385530c66) (w 0x11541b680c50149 0x4418e831f09ee 0x19414f829d000e 0x40018119006e)) (q (w 0x1e17b82f900ee 0x5c4008c1e50ab1 0xb6c36c831d0ad2 0x99c18180fb0496) (w 0xc6c002808f0d76 0x63c39e86ee800b 0x4e19384dd01f6 0x442bb863b02b9))) (q (q (w 0xc6c08c80130ad2 0x4e2698011865a 0x5ac25784d10021 0x7c406482db0e1e) (w 0xdb438283030366 0x115404886a301f2 0xa7c002801309d6 0x1c00182f7053a)) (q (w 0x46403280370002 0x32412c86948023 0x3e41b681b303e2 0x13dc22a80910d46) (w 0x14008831d063e 0x1c17b829f053a 0xc08c803700ca 0x1c0c39240058002)))) (q (q (q (w 0xc9c32e87050c7e 0x42bb40078006 0xcb401b801c8023 0x4640018005061e) (w 0x40f08576800b 0x4e08c80370aa6 0x7622282450809 0x19418d80070aea)) (q (w 0xdc2a980110026 0x1af2012c5790232 0x9e07d87050d76 0x15d41f483b90c3d) (w 0x194418c82bf004e 0x15e401283050aa6 0x4c032831b006e 0xbdc14f82f90022))) (q (q (w 0x72012c0030232 0x154c2ba85790636 0x941838007006e 0x46403280130022) (w 0xa7436e82f0800f 0xc7c18e8003053e 0x1c129826700ca 0x460098119000a)) (q (w 0x130c36180150c6d 0x4417b82fb06ba 0xc7c12985bf04ce 0x140098007063a) (w 0xc08c803700ca 0x11240bf40018002 0x160d686a28007 0xe2b4831b0005)))))) (q (q (q (q (q (w 0x15e2003c0050d25 0xf9c33640038006 0x992008c0df070a 0x4e14a82990342) (w 0x561c280db0731 0x75c2ff82170699 0x174200ec0df07ce 0x58405f402584fa)) (q (w 0x26c13e85910cfe 0xc82013c3eb0d52 0x66a018c2b70572 0x4e2d38013045e) (w 0xa5a01bc0010a89 0x111c009403b8336 0xfe21d861a8027 0x76c119827f0bb1))) (q (q (w 0xff4122803f07ae 0x244312403f87ca 0x944133828d08aa 0x177c13d84b6809f) (w 0xf1437d834880af 0x15a030c4130716 0xce406a404f809e 0x196110841680af)) (q (w 0x108a035c54f0aca 0x1b62ee8417050e 0x762b2801d0ac1 0x1b617b82c900d9) (w 0x73a008c0110af9 0xb6c081408b878a 0xbdc00b81c50127 0x9440f840a585f2)))) (q (q (q (w 0x1af423a802d08b2 0x12e427c407d80fa 0x9441978357017f 0x1a413386bb0792) (w 0x1b14361830300fa 0x1a635b830b07e6 0xc2ef855f014a 0xbe417b8017038a)) (q (w 0x144c027407d8aee 0x1b0c190806d0a1e 0xbdc15c82b7002e 0x71400e8011009f) (w 0xbdc14e829b00ee 0x152c02785428023 0x403e81c50022 0x158a008c2f90006))) (q (q (w 0xb841a4835b06fa 0xce435b856105b6 0xf141e181cf018a 0x8841c584130c96) (w 0x42a1854f00d6 0xc00882f70536 0x73c19c86c8803b 0x6b403282210d42)) (q (w 0xbdc17c8079000a 0x1b4049806880db 0xbdc00b8001003a 0x7600185df05f2) (w 0xb240358065009d 0x4417b82f9003a 0x51c14440118006 0x40200ec1cf0d92))))) (q (q (q (q (w 0x87c25b404f86ae 0x442bb40698432 0x104a035c22b0023 0x19411083390116) (w 0xdec2a4407d8aa6 0xb84062835b0692 0xf0c35b81cf05b6 0xb24209864b078a)) (q (w 0x151c03282210716 0x1ac03e829b0a82 0x24e000800305ee 0x1ac18d80270ab5) (w 0x4404982f900ee 0x73c1d680d48023 0xb2420983c50d42 0x1f400880650442))) (q (q (w 0xbe417b801700d6 0xe2bb80030002 0x461c283950691 0x15e403b8445007d) (w 0xfe17c80030636 0x9b4035c61d0ae9 0x111418d82db05c2 0xf24193806a80fb)) (q (w 0x111403e86b70616 0x145c01880030636 0x157c0d682f9000e 0x139428b80310542) (w 0xbdc00b8553000e 0x15e42af803f05f2 0xc6c0018621002f 0xc603b83be8007)))) (q (q (q (w 0x5c001854d05f2 0x19442bb40038002 0xc1c18786b70626 0x17c42a240178006) (w 0x2340008087007f 0x5c16d830300d7 0xc4c18386b6802f 0x5e00b855280fb)) (q (w 0x2a049c09d0b55 0x1512042c07f010a 0x296000809d8cf2 0x50a03ec07d0005) (w 0x178a061c19d0346 0x9342ba84b7028a 0x3c42e5836104a2 0xe2406181308193))) (q (q (w 0x116c055804d0192 0x1dc03d80c50162 0x6b404785bb039e 0x1514187831b000a) (w 0x23417082210002 0x212064c2db0606 0x157c013827d0126 0x2942b4807d0192)) (q (w 0xc18d80010a8a 0x29c0374027802e 0xbec00c845504ce 0x140d6800703a6) (w 0x1114075406f891a 0x1f601385770636 0xb1c28b869305f5 0x29618386b70642))))))) (q (q (q (w 0x162c285806f0a09 0x1f40028307014a 0xe00b8003004e 0x50a00bc04f0791) (w 0x15e2013c27904e6 0x23418040038006 0x1be1e88214809f 0x1f6222839d083d)) (q (w 0x117c19983090791 0xbec0e981d10d66 0xbfc01586ec814b 0x2c605480b0814f) (w 0xc2a9806b0601 0x32600c85b680d7 0x24e04980850be1 0x42a2856904d6))) (q (q (w 0xccc21b40cf809e 0x6420583110792 0x74417c82fb05fe 0x17c42bb80770b3a) (w 0x33c2af81ad0026 0x42a28569009e 0x104419c85b68027 0xbec1e281b10032)) (q (w 0x16a067c1d103aa 0x1040a7814700c6 0x190416a82df0d92 0x1b40e7869d09c2) (w 0x119424886ed035a 0x19c03d845108aa 0xac0008221019e 0x83)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852009),(1,8456568927),(2,3691421703),(3,224853819301909),(8,1139536612960837796),(9,1148475085892878389),(10,125907236135081),(11,727945617956964711570090549254),(13,1044931881915957381),(14,2028401911310838193864330094723078),(15,9003038032051945513128),(16,604186074354943536044875022504),(18,1148518521837527190),(19,12819292332),(24,12282306581),(25,76774980796219570812993671),(27,1376360),(29,1153027620231135401),(31,10067542056),(32,4612154431825659731991),(39,1237086),(43,88255606532848564664836100),(48,574473396463276071850569334837),(50,563009333223759925),(52,1819489987679658030),(53,8456568884),(55,1126034609769251003),(62,9408979009256157454486),(66,1220742),(69,67623992074276),(73,104465886945430),(78,17114341416),(79,106115154387079),(82,2555890649718661526110894666432518),(83,423368055343734805),(88,999920073622847635),(93,8523726939),(95,3763586205429203845164),(97,12483698857),(100,3689659583458506326022),(103,562982942327078918),(104,454896551270432813),(107,4612176966318350180402),(118,1026918033095172228),(131,127005338443912),(172,2028384578034299047804910132412420),(174,9445872501802294223016),(177,572017629976780822),(194,609136625549358428175966994566),(196,113260906021007),(207,12953534641),(220,3689754181594427990037),(228,140203236565158),(235,103366241058964),(236,1031427681311695017),(238,9261364533069216522436),(249,104465886920854),(250,1107989974488637606),(264,76774980764688875326193806),(278,12953559214),(280,12685058222),(281,139100905971886),(305,12953575596),(307,4161200147),(314,140200551833772),(321,69825297096763),(322,140203236565190),(343,9076870068535266394319),(350,224306412503116),(353,36876259347876401184653356),(370,4685968442363652726854),(371,77380034150470326601253037),(372,1153051262549876912),(374,135802303979668),(388,15053110685878018875453),(390,9335178535360133562436),(410,59930430971996),(420,1062977070777794724),(431,752158319288533062),(437,126459138875433),(461,140754468577468),(463,140204578291884),(464,76473561146694288360972484),(474,1153061707910340784),(479,12282306708),(480,140204713099439),(507,38387969988684253630095422),(513,1148553160883396798),(525,1153060608197230779),(537,3763586205431351590988),(540,1153061709118496990),(541,1153061709118619823),(544,9335097462319832473764),(545,77078245480485829779841196),(550,213856219611140),(551,140204712976574),(554,218254266122244),(555,122058542899350),(557,222652312633348),(559,224851335888900),(560,3837377660034230853670),(578,3320765255823988736044),(588,3350817),(589,34088551882774),(591,3252517),(598,3350823),(599,216057927548972),(601,217707194990636),(602,213861052039244),(604,224854020571180),(608,216060075294796),(611,558497487125069893),(615,68726725025851),(620,1040435979809554582),(624,217711691669582),(631,3318087),(633,222657145061452),(636,224307217989731),(638,222108194734179),(643,68723436593188),(653,100615448477828),(658,8560329705973257527465),(664,1148518522240204950),(668,9445881513402145570985),(669,1148555356550946997),(706,69827377741886),(708,1067452076055625780),(710,4095636601008770613294),(711,140200551858348),(712,140200014921878),(713,9445881522748867313852),(714,572024229194113079),(715,15301681255),(716,32989040255012),(717,9408911461862038323398),(718,30240126828564),(723,140754602696880),(726,106115490046128),(728,1098981675453816980),(729,124807187701924),(732,140754468479152),(734,69827377725500),(736,563000534983155732),(738,2140029502323630850052),(741,34088551882790),(742,16980091054),(745,571992890495377446),(746,69822679752751),(747,562985691106377760),(749,69827377856604),(750,8389607501),(753,1040433780048076967),(756,69827176046639),(757,69825297104947),(758,30240126844950),(760,11342626964),(763,1107994922022486151),(765,120958897053844),(766,1153060609606852796),(768,1040432131183132807),(770,1040435979809628310),(772,122058073038998),(773,106115154362518),(774,8523849807),(775,140203236270257),(776,139101174472878),(777,69827377872958),(788,1148545463832297679),(804,1837529677708247086),(805,8389353532),(806,1148553160413692070),(810,4648863265240792809516),(811,69827377872990),(812,9335151509363248971948),(816,4021840618614055018557),(817,463906499438460975),(818,563017030878896181),(819,4021840609816753848364),(825,9003056068993060610221),(826,9003074085041173471396),(827,67076786413621),(829,1107986124788383891),(830,571992890830938160),(832,106115489988780),(838,1837528577726980174),(841,224853684822022),(842,4685900878472160854060),(843,2535603286540910613948541442342918),(844,12752183462),(845,563017029805056045),(853,1126004373065261239),(854,60480052568102),(864,1237124),(867,30829305680793252013326340),(869,69826370986046),(870,3320765255821304053764),(872,38388006877660554077855797),(880,4095636594410358423596),(882,10067443845),(883,122058542735495),(884,292763115857453076),(885,12282282047),(889,135252212596902),(891,8389492827),(893,90713736257586),(894,69827377856572),(899,15053115172981817532478),(901,130857387475110),(902,2398355985748178935849),(913,563017030409134125),(920,68726724984891),(923,572024230267854903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1938235,get4 s1938235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1938235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc5c15f83890769 0x111403e81a30736 0x157c04680250492 0x322012c0010a8a) (w 0xbec17c81d3014a 0x104012857680b7 0x1ac009830105fe 0x1dc02d40258006)) (q (w 0x87c068405b8be2 0x6b4047805a80c7 0xbfc0158041004a 0x15140098301011a) (w 0x15e403580030002 0x10a412c80168007 0x13f2009c1ed03de 0x81406b83c906aa))) (q (q (w 0xfc421682830e62 0x374360803e802f 0x21c11c800103ae 0x2540584025806e) (w 0x960128568807f 0xa5414c81a104c5 0x9601285528083 0xef2027c04f0be1)) (q (w 0x16e2aa8589070a 0xb408084ad0c91 0x58c0f8835902e6 0xc129831f0606) (w 0xefc2af402d8002 0x9c34c4067806e 0x4ca036c10500d7 0x19a03ec10d06fa)))) (q (q (q (w 0x2342f84067810e 0x940168037014b 0xc941af40b180ce 0x1f41a581330aea) (w 0x15cc1f380df070e 0xa7c14d800b0086 0xbec16382bd08be 0x1dc040808905f2)) (q (w 0x99c17e80910162 0xc7c0338253005a 0xdc0018025063a 0xb60bb83aa804b) (w 0x21c012804f006d 0x1dc05140258aa6 0x13404d82fb009f 0x19e00085450abe))) (q (q (w 0x1f601384570285 0x33a040c5e90511 0x8c04f85690442 0x942f88077010a) (w 0xc7426340238136 0x17c204fc003063e 0x27c17c80b180ee 0x157c033809b0046)) (q (w 0x54400c80568047 0x15e110841103aa 0x8e00080230a89 0x1e403d845509c1) (w 0x96a04fc2fb05ee 0x127c268801700ae 0xc4427084c109e6 0x5dc1f885dd05ea))))) (q (q (q (q (w 0xac32b82dd013e 0x1ec2e2401785fe 0xbe434d828300f2 0xac0bb80170b7a) (w 0x161418082ff0cae 0x94001800107e2 0x92c04940178046 0xbfc04682c707ee)) (q (w 0x5c01180030602 0xc0200bc55f00ce 0x5c17c8023014e 0x5e0008545004a) (w 0x13bc1e483570559 0x7bc0f684ab0852 0x4e18f82fd0026 0x74c16380190d99))) (q (q (w 0x964383402385f6 0x53422f84550966 0x8a00cc2830032 0x234047804d009e) (w 0xc7418f80130606 0xc00281ad0002 0x62011c017004a 0xbec0e981d1058e)) (q (w 0x23404780b1035a 0x1401182ff0602 0x6600b80250006 0x400980a50605) (w 0x1403b8003035a 0x9400b801905f2 0xc0404680b08003 0xdc00c82f90002)))) (q (q (q (w 0xe06d84408003 0x14ea009c3b306c9 0xd1a00bc143073e 0x50a00cc395070a) (w 0x8cc0ec85b30882 0xe1c099813702f6 0x75a011c0df009a 0x50a012c0870462)) (q (w 0x76c0eb81bd01b2 0xa8c1a4402b8462 0xedc02d4037872e 0x101c11a85cd0186) (w 0x15e12a8080809f 0x45a02dc5f70015 0xc44242406782f6 0x8b414c40778626))) (q (q (w 0x8bc131803a8103 0x50a01dc041047e 0xf7c0e080138026 0x23e1f6802703fa) (w 0x1b92049c03b0a91 0x11405140498092 0xa94074834a808b 0xa8c17482be813f)) (q (w 0x2961a283ff033e 0x29e2a283770ae5 0x42dc819f0836 0xe5407740b18482) (w 0xecc097801b077a 0x8fc11786110bc6 0x2c40e281a70082 0x29200dc00106de)))))) (q (q (q (q (q (w 0xf8c2fe841b07b2 0xdac1208041872a 0x6c01d836f0a92 0xeec1b2401b8002) (w 0x15541bb8540814b 0xdbc020815d0163 0xef2064c01b0002 0x18441ca819f0766)) (q (w 0x324117823b0162 0xec00d800106de 0xdbc020836a8163 0x2c42ab823b0126) (w 0x6e225801b0002 0xdbc01d80410a8d 0xdd41b8844b0002 0x6e120801b0002))) (q (q (w 0x42ce833705f5 0x6e00d85688077 0x10609a81a300d5 0xfa40a185e30149) (w 0x24e15183a080d7 0x50a052c3b1055d 0x10ec2e640b18d56 0xe541f183fd0b26)) (q (w 0xffc18b84208193 0x34613b858e819f 0x136206ac3790ce9 0x116c03440d7804e) (w 0xe8c01380b080d3 0x102c18440b18842 0xde1c1803681bf 0x27a00cc3e30031)))) (q (q (q (w 0xdfc052409f87ce 0x3ae1f58442814b 0x49200bc231002d 0x111406440ef86ee) (w 0x13e222804e8193 0xfa058c3e30161 0x91c027403f80fe 0x1fe2e680b0809f)) (q (w 0xf6420080030285 0x774210407f80fe 0x174a058c30f0536 0xdc42a440f58d8e) (w 0xbe207bc36b0a8e 0x41b782fb0162 0x15141ba85748163 0x24c06782be81f3))) (q (q (w 0xdbc010815f014a 0xe5406a832b0002 0x29415f40cf87c6 0xc3207dc3d307fe) (w 0x207ec39507c6 0xf4c07e40a7814e 0x35401080cf02be 0xf8c19583450536)) (q (w 0x41b780a7072a 0x3f404980fa8043 0xd1414d8021048e 0xf8c000836f0656) (w 0x407c80a7072a 0xf541ef81f68043 0x30c173806a8127 0x10e413b859b0646))))) (q (q (q (q (w 0xff4222844f075e 0x41b7857900d7 0xe7429c40a78042 0xf0413b80c30286) (w 0x842bc8445089e 0xc0a053c0a707aa 0x23c292808d054e 0x23e000836f0216)) (q (w 0x30e00083710ae9 0x15d2053c0a70ae6 0x13402040cf8b2e 0x106000810b06de) (w 0xa7417b868d0681 0x10bc0e682bd0786 0x19f405d84350d96 0x1a4c36385d502e6))) (q (q (w 0xec002826700f6 0xd442af82530ba6 0x46402085530ae6 0x30c00d80a70042) (w 0x37c33b403b8ae6 0x1c17b81cf09f2 0xbec0478567035a 0x59c07a404186a2)) (q (w 0xc3c2af8659000a 0x23c03c807b05ee 0x46400d804105f6 0x3140018351065a) (w 0xe541a2829b01aa 0x84195806b07c6 0xec2a9800106de 0xc3c036807e8083)))) (q (q (q (w 0xc1a2829b05ee 0xe541f1800106de 0x26c04940038042 0x173414d80fc80d7) (w 0x1ac0138279002a 0xec010800307b2 0x5637d80188007 0x85c00a83d50191)) (q (w 0x157c2228593035a 0xe541f180030af2 0x164a001c0210076 0xc2ad8445009e) (w 0xec1ca83e3065a 0x31400840038042 0xbec10b829b03aa 0xe541f180210162))) (q (q (w 0x561a982fe8023 0x7200cc0310041 0x6b400280ff00d2 0x15d42af82530ba6) (w 0x4403c807b0032 0xec19680210232 0x154c00d80030082 0x41c043802a8007)) (q (w 0x8400183e5009a 0x840118001019e 0x6bc0e840038006 0x33406381588023) (w 0x50402a4019835a 0x8604d860a8037 0x10c2011c02d0859 0x73a013c3f904ae))))))) (q (q (q (q (q (q (w 0x129c06984af0432 0x24403181010d8e 0x6b42e5826703da 0xbac017805c8057) (w 0xb605080bd0172 0x722017c3cd00dd 0x1662018c2850072 0x8c21840398442)) (q (w 0xf3c1e5864c8047 0x6ec10681da8077 0x10403a86048083 0x1812020c3e700e6) (w 0x83c10985b100e2 0xcac1f6804107c2 0x50a020c3e70376 0xf9c195810f0ce6))) (q (q (w 0x1c40fc404f8082 0x1561f6804f0376 0x3941a3816503bd 0x154009805d87ce) (w 0xcac1f68041009e 0xd430040138376 0x27c02d800b06d2 0x4c0dd832b07da)) (q (w 0xb84218401386f2 0xe4429184b50c26 0xb84183858c806b 0xa24218842f02da) (w 0x16f41f88665059a 0x52c20840418442 0x192027c2230512 0x88414d82f500c2)))) (q (q (q (w 0xbdc0dc82f880ab 0x1bdc33082f680b7 0x18615c83110c96 0x7d200ac0150cad) (w 0x177402d406384ea 0x1bdc19a806080b7 0xf22030c0010622 0x1b440e840658866)) (q (w 0x1e30681ad000e 0x89437e81510b31 0xdec152834a80d3 0x1b604481d680d7) (w 0x1be16c82d70cad 0x1c605e82eb0171 0x1992039c0e300d9 0xaa03ac1d1078a))) (q (q (w 0x8e42a9402b82d2 0x1fe30785a680f7 0x226110808b0cc9 0x154a043c0870aa5) (w 0x3642a9408b837e 0x24e0ed8552811f 0x154a04fc2370aa5 0x20c2a940a183ae)) (q (w 0x29e1f385528107 0x154a058c0dd0aa5 0x3942a940bb8376 0x32607485528187) (w 0x154a069c2310aa5 0xbb42a9401f803e 0x5e00b855281ab 0x154a012c0250aa5))))) (q (q (q (q (w 0x1742a940138026 0x1b6036855280bb 0x1aa039c0730aa5 0xc2bb406b8656) (w 0xe5c1c1834481b3 0xb341c840dd8546 0x37e11084130cca 0x38e0b981770b95)) (q (w 0x1d2045c08b0125 0x38c21740758442 0x172c014849a81c7 0x16e02d80d88053) (w 0xb92071c25901c5 0x1be03783a7063e 0x1c603881890171 0x24a05cc1370a89))) (q (q (w 0x1512072c3cf07be 0x27c03940e9834e 0x1b6064806c80e7 0x112045c0830115) (w 0xddc00040458132 0x116022800a813f 0x28404781a70d01 0x61407b80008193)) (q (w 0x3b415882b30b5a 0x22c04a80a70146 0x35405080450012 0x67a004c0c901ca) (w 0x7c0cf402f805e 0x1b41318681005e 0x1ec064800900e6 0x7e1ba80008013)))) (q (q (q (w 0x1512004c0870011 0x4cc2a2402f8086 0x116224807e8087 0x1b82015c02b0b95) (w 0xf142f5873705c2 0x2a404180b280db 0x1ee1c4854480e7 0x36203fc5dd01b1)) (q (w 0xfc402b406180c2 0x1be154806e80af 0x151200cc0cb0031 0x23c2a240838346) (w 0x23e1c285448117 0x151204ac3810a89 0x4b42a240c98352 0x3560ce85448197))) (q (q (w 0x1512025c04b0a89 0x11c2a2404d809a 0x2c60588544808f 0x151206cc1050a89) (w 0x36c2a240e58216 0x386070854481b7 0x1512076c1090a89 0x4c42a240f5826a)) (q (w 0x3e608c811281ef 0x7c40d9817300d9 0x94c39b872303da 0x36c07b406d87e2) (w 0x3540a140f78106 0xf406040fb8106 0x2e40338042807b 0x26c04c86c101c2)))))) (q (q (q (q (q (w 0x7cc06c814280cf 0x26629882750382 0x16c00380870145 0x18403f806f057a) (w 0xdd4026837107e2 0x19c00080030aee 0x33c1ba804d06de 0x3da003c3510002)) (q (w 0x1824005807d01da 0xc3c04d8049007e 0x54037831b00b6 0xc2bb83f100c2) (w 0x33c026837106de 0xdd4003855f06a2 0x1bac02040078002 0x1bca00ac57501ca))) (q (q (w 0x15d407283ed0176 0x394010403f800e 0xfc00a85690aea 0x560018577000e) (w 0x11c00580970cf5 0x9a42b44021805e 0x92c05d802f8082 0xc2bb81f303f2)) (q (w 0x15ca01fc57507da 0x15d400a8013013e 0x27c00a4041800e 0x2c073806a802b) (w 0x542b983d10386 0x26c01f811101ae 0xba00ac0070aea 0x26c00a81f70496)))) (q (q (q (w 0x15dc003857507da 0x1a5a00ac0410006 0x9c12b821d04ce 0x17ea017c1ad07e2) (w 0x103c0a18217061e 0x17401a816700ae 0xaf40d581b30972 0x13c043831d00ca)) (q (w 0x242b482530b2a 0x1c2ba832b065a 0x41b783f100fe 0x15dc00a855f0c1a) (w 0xbc05f40358006 0x1a407180050cee 0xfc4196860d006a 0x15dc00a855f000e))) (q (q (w 0x1a5401140058006 0x12e429a83f1071a 0x8c03b840e8047 0x38c03480050ae6) (w 0xc2bb800707e2 0x15dc30680150abe 0xa434b40238006 0x95c10e831f04ce)) (q (w 0xfc40d68023004e 0xc2bb80150abe 0x133c1c6858c8047 0x9e1f88737027a) (w 0x13c39b80570dc1 0x1b82017c25307e2 0xd618f83f1009e 0x14c0058059057d))))) (q (q (q (q (w 0x2b4055814300a2 0xfe03980b50166 0x2c37380330e15 0xce10880a9016e) (w 0x2bc14082d10035 0x3402f8033017a 0xaf424c845f0182 0xfc18785db071a)) (q (w 0xa3404680910422 0xd40b385d500da 0x9c0178217010e 0xc6c18e831f074a) (w 0x94c2ca873704ce 0x15cc01180090ad2 0x15d400a855f000a 0x15dc21283f1000e))) (q (q (w 0x3bc2b940058006 0x22c061818d01e6 0x15e40508017018a 0xea003c167000a) (w 0x15cc067837701ca 0x2ec04980a70002 0x157a004c0050af2 0x21c0698009000e)) (q (w 0xac00e400782ce 0xa414482670cc6 0x2612881ad0e1a 0x36072809501e9) (w 0x384076851b0131 0x5605c80f501b6 0x15d43568573011e 0x64429f804b001a)))) (q (q (q (w 0x360c5816d02d2 0x21400580470145 0x7cc2c880ed0386 0x34144824b0136) (w 0x100c15f400b8442 0xcac1d780370c52 0x3142b9800d8aea 0x48c1b7837706ea)) (q (w 0xdd4006401b8252 0x3600285790002 0x14ac22684990079 0x6c400780df0a46) (w 0x3140e781d5078a 0x6c2eb8573001a 0x15a411082890496 0xc2bb80050af2))) (q (q (w 0x3e1bb8460801b 0x3c006836f0001 0x2c0c6828902de 0x884004855f07d6) (w 0xc2bb8569000e 0x1e09c80050af2 0x2600280450af1 0xdd422480e90101)) (q (w 0x142bc85750002 0x15e4022800702ce 0x42003c007000a 0x7c2ba400b843a) (w 0x2742bc40098012 0x262004c009000a 0x13400a400d8136 0x3e1b780e5019e)))))))) (q (q (q (q (w 0xdbc007802101e9 0x142bc83eb0002 0x2c436080a2801f 0x2e40628039010e) (w 0x242b480030aee 0x3c2af807b009a 0x17b40468070801f 0x15e401280ab01a2)) (q (w 0x157a008c0f1000a 0x15e40658011001a 0xfac031400d800a 0x34401680428023) (w 0x2ac01c80c500f6 0x15e4008855f002e 0x15dc0048569000a 0x32406a800d0006))) (q (q (w 0x36007808301f6 0x3e06381cb0585 0x43c0a2839f01d5 0xe4283855f0cce) (w 0x3e2ba8409001e 0x48400c86550511 0x3c04484cf018e 0xa9c18982ff0636)) (q (w 0xebc0e4828505ee 0xdd42b9857500aa 0x403c836f06ee 0x1c00285790442) (w 0x15dc0048569001a 0x604201400f8006 0x37407c80a5057e 0x724009832b0062)))) (q (q (w 0x15d405383e9075e 0x15e41bb83750ae6 0x6000800d000a 0xb343334005801e) (w 0x1d42e0800b019a 0x411081d50dd2 0x15a4003800d000a 0x185770012)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h41 h44 h48 h58 h59 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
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
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u42 := (R (R (R Z4115 u48 48) u106 106) u112 112)
  have u43 := (R (R (R Z4124 u48 48) u107 107) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u60 := (R (R (R Z4138 u48 48) u112 112) u124 124)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1938235 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1452 21),(R u121 Z3138 121),(R u1 Z3 1)⟩,⟨(R u76 Z488 76),Z1601,Z3425,(R u76 Z488 76)⟩,⟨(R Z959 u17 17),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3696,(R Z959 u17 17)⟩,⟨(R u85 Z1166 85),(R u120 Z2680 120),Z4153,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1513,Z3209,(R u65 Z71 65)⟩,⟨(R u108 (R u76 Z600 76) 108),(R (R Z1735 u33 33) u36 36),Z3493,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1002,(R (R Z2406 u15 15) u48 48),Z3774,Z1002⟩,⟨Z1219,Z2796,Z1219,Z1219⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u78 Z1542 78),Z3262,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R (R Z799 u12 12) u14 14) u15 15) u48 48),Z1905,Z3557,(R (R (R (R Z799 u12 12) u14 14) u15 15) u48 48)⟩,⟨(R u85 Z1062 85),(R (R Z2566 u58 58) u178 178),Z4017,(R u85 Z1062 85)⟩,⟨(R u121 Z1274 121),(R u120 Z2911 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z375 u136 136),Z1580,Z3328,(R Z375 u136 136)⟩,⟨Z925,(R u37 Z1972 37),Z3637,Z925⟩,⟨(R u85 Z1108 85),(R (R Z2619 u59 59) u179 179),Z4057,(R u85 Z1108 85)⟩,⟨(R Z1340 u92 92),(R u121 Z2945 121),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1462 21),Z3166,(R u65 Z25 65)⟩,⟨(R u76 Z499 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3443,(R u76 Z499 76)⟩,⟨Z970,(R u37 Z2284 37),Z3747,Z970⟩,⟨(R u85 Z1171 85),(R u120 (R u100 Z2692 100) 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1524 u14 14),Z3227,(R u1 Z102 1)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u43 Z1782 43),Z3501,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),Z2824,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u78 Z1546 78),(R u120 Z3299 120),(R u100 (R u76 Z182 76) 100)⟩,⟨Z896,(R u37 Z1911 37),Z3601,Z896⟩,⟨(R u21 Z1078 21),Z2590,Z4027,(R u21 Z1078 21)⟩,⟨Z1294,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z1294,Z1294⟩⟩,⟨⟨(R u1 Z414 1),(R u79 Z1585 79),Z3359,(R u1 Z414 1)⟩,⟨Z929,(R u101 Z1987 101),Z3644,Z929⟩,⟨(R u21 Z1130 21),Z2644,(R (R Z4070 u48 48) u112 112),(R u21 Z1130 21)⟩,⟨Z1358,(R u121 Z3036 121),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1487 85),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z39 1)⟩,⟨(R u43 Z532 43),(R (R Z1653 u80 80) u92 92),Z3470,(R u43 Z532 43)⟩,⟨Z982,(R u42 Z2335 42),Z3754,Z982⟩,⟨Z1190,(R (R Z2776 u53 53) u56 56),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z126 65),(R u78 Z1532 78),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z126 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R u108 (R u100 Z1853 100) 108),Z3519,(R (R u78 Z719 78) u80 80)⟩,⟨Z1038,Z2548,Z3823,Z1038⟩,⟨(R u57 Z1245 57),(R u120 Z2838 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u78 Z290 78),Z1558,Z3319,(R u78 Z290 78)⟩,⟨Z901,(R u101 Z1940 101),Z3608,Z901⟩,⟨(R u21 Z1083 21),Z2594,Z4035,(R u21 Z1083 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2934 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z434 65),(R u79 Z1589 79),Z3385,(R u65 Z434 65)⟩,⟨Z936,(R u120 (R u100 Z2043 100) 120),Z3651,Z936⟩,⟨(R u21 Z1141 21),(R u60 Z2649 60),Z4078,(R u21 Z1141 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z3106 57),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1501,Z3205,(R u1 Z45 1)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1658 u80 80) u92 92),Z3475,(R u79 (R u76 Z543 76) 79)⟩,⟨Z989,(R u78 Z2375 78),Z3765,Z989⟩,⟨(R Z1206 u56 56),(R u120 Z2792 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1538 78),Z3258,(R u65 Z130 65)⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1875 37),Z3525,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1044 21),Z2560,Z3866,(R u21 Z1044 21)⟩,⟨(R Z1256 u17 17),Z2849,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u79 Z344 79),Z1571,Z3323,(R u79 Z344 79)⟩,⟨Z920,(R u37 Z1961 37),Z3613,Z920⟩,⟨(R u85 Z1103 85),Z2613,Z4048,(R u85 Z1103 85)⟩,⟨(R Z1336 u92 92),(R u121 Z2939 121),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u42 Z469 42),(R u79 Z1596 79),Z3417,(R u42 Z469 42)⟩,⟨Z944,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3666,Z944⟩,⟨(R Z1154 u151 151),(R u120 Z2674 120),(R (R Z4140 u48 48) u112 112),(R Z1154 u151 151)⟩,⟨(R Z1391 u92 92),(R u57 Z3118 57),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1456 21),(R u121 Z3143 121),(R u1 Z5 1)⟩,⟨(R u78 Z491 78),Z1606,Z3427,(R u78 Z491 78)⟩,⟨(R Z962 u17 17),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3742,(R Z962 u17 17)⟩,⟨(R u85 Z1167 85),(R u120 (R u100 Z2685 100) 120),Z4167,(R u85 Z1167 85)⟩⟩,⟨⟨Z88,Z1515,Z3210,Z88⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u100 Z1750 100),Z3495,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u79 Z2424 79),Z3810,(R (R Z1010 u28 28) u148 148)⟩,⟨(R u120 Z1221 120),Z2797,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z175 76),(R u78 Z1543 78),Z3263,(R u76 Z175 76)⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u48 48),(R u37 Z1906 37),Z3560,(R (R (R (R Z800 u12 12) u14 14) u15 15) u48 48)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2567 u58 58) u178 178),Z4018,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1277 121),(R u57 Z2923 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z376 u136 136),(R u79 Z1582 79),Z3351,(R Z376 u136 136)⟩,⟨Z926,(R u37 Z1973 37),Z3639,Z926⟩,⟨(R u85 Z1110 85),Z2641,Z4058,(R u85 Z1110 85)⟩,⟨Z1352,(R u121 Z2977 121),Z1352,Z1352⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1470 u157 157),Z3168,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u78 Z502 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3446,(R u78 Z502 78)⟩,⟨Z971,(R u37 Z2290 37),Z3749,Z971⟩,⟨Z1182,Z2753,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z103 1),(R Z1525 u14 14),Z3231,(R u1 Z103 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u43 Z1785 43),Z3505,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2516 121),Z3817,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1235,(R (R Z2829 u53 53) u56 56),Z1235,Z1235⟩⟩,⟨⟨(R u76 Z184 76),Z1553,(R u120 Z3305 120),(R u76 Z184 76)⟩,⟨Z897,(R u37 Z1912 37),Z3602,Z897⟩,⟨(R u21 Z1080 21),Z2591,Z4032,(R u21 Z1080 21)⟩,⟨Z1296,(R u121 Z2930 121),Z1296,Z1296⟩⟩,⟨⟨(R u1 Z417 1),Z1586,Z3372,(R u1 Z417 1)⟩,⟨(R Z930 u81 81),(R u101 Z1999 101),Z3645,(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),Z2645,Z4071,(R u21 Z1131 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z3038 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1488 85),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z40 1)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1654 u92 92),Z3471,(R (R Z533 u12 12) u15 15)⟩,⟨(R Z983 u81 81),(R u42 Z2346 42),Z3755,(R Z983 u81 81)⟩,⟨Z1193,(R (R Z2777 u53 53) u56 56),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z127 65),Z1533,(R (R Z3235 u64 64) u191 191),(R u65 Z127 65)⟩,⟨(R (R u78 Z720 78) u80 80),(R u108 (R u100 Z1864 100) 108),Z3521,(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1039 u92 92),Z2551,Z3824,(R Z1039 u92 92)⟩,⟨(R u57 Z1248 57),(R u120 Z2839 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u78 Z293 78),Z1560,Z3320,(R u78 Z293 78)⟩,⟨Z903,Z1958,Z3609,Z903⟩,⟨(R u21 Z1084 21),Z2600,(R (R Z4041 u48 48) u112 112),(R u21 Z1084 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2935 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z441 65),(R u79 Z1591 79),Z3390,(R u65 Z441 65)⟩,⟨Z941,(R u120 (R u100 Z2049 100) 120),Z3661,Z941⟩,⟨(R u21 Z1142 21),Z2651,(R (R Z4133 u48 48) u112 112),(R u21 Z1142 21)⟩,⟨(R Z1388 u92 92),(R u57 Z3111 57),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1504,Z3206,(R u65 Z64 65)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1712,Z3488,(R u79 (R u76 Z544 76) 79)⟩,⟨Z990,Z2382,Z3767,Z990⟩,⟨Z1213,(R u120 Z2793 120),Z1213,Z1213⟩⟩,⟨⟨Z141,Z1539,Z3259,Z141⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1879 37),Z3545,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1046 21),(R (R Z2562 u58 58) u178 178),Z3868,(R u21 Z1046 21)⟩,⟨(R u121 Z1265 121),Z2850,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1574 u15 15),Z3325,(R u79 Z346 79)⟩,⟨Z922,(R u37 Z1969 37),Z3632,Z922⟩,⟨(R u85 Z1105 85),(R (R Z2615 u59 59) u179 179),Z4049,(R u85 Z1105 85)⟩,⟨(R Z1337 u92 92),(R u121 Z2941 121),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u42 Z479 42),Z1597,Z3418,(R u42 Z479 42)⟩,⟨Z945,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3668,Z945⟩,⟨(R u85 Z1156 85),(R u100 Z2676 100),Z4141,(R u85 Z1156 85)⟩,⟨(R Z1392 u92 92),(R Z3129 u53 53),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1458 21),(R u121 Z3144 121),(R u1 Z9 1)⟩,⟨(R u78 (R u76 Z496 76) 78),Z1608,Z3428,(R u78 (R u76 Z496 76) 78)⟩,⟨Z967,Z2276,Z3745,Z967⟩,⟨(R u85 Z1168 85),(R u120 Z2686 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1518,Z3211,(R u1 Z90 1)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1754 100),Z3496,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2488,Z3811,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2806,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1544,(R u120 Z3292 120),(R u100 (R u76 Z176 76) 100)⟩,⟨Z883,(R u37 Z1907 37),Z3598,Z883⟩,⟨Z1076,Z2588,(R (R Z4025 u48 48) u112 112),Z1076⟩,⟨Z1288,(R u57 Z2925 57),Z1288,Z1288⟩⟩,⟨⟨(R Z377 u136 136),Z1583,Z3352,(R Z377 u136 136)⟩,⟨Z927,(R Z1983 u167 167),Z3641,Z927⟩,⟨(R u85 Z1111 85),Z2642,Z4063,(R u85 Z1111 85)⟩,⟨Z1353,(R u121 Z2979 121),Z1353,Z1353⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),Z3178,Z35⟩,⟨Z512,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3449,Z512⟩,⟨Z972,Z2325,Z3752,Z972⟩,⟨Z1187,Z2770,Z1187,Z1187⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1529 78),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z104 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1788 u33 33) u36 36),Z3506,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1016,Z2541,Z3820,Z1016⟩,⟨(R u57 Z1239 57),(R (R Z2830 u53 53) u56 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1554,Z3317,(R u100 (R u76 Z187 76) 100)⟩,⟨Z898,(R u37 Z1913 37),Z3603,Z898⟩,⟨(R u21 Z1081 21),Z2592,Z4033,(R u21 Z1081 21)⟩,⟨Z1305,(R u121 Z2931 121),Z1305,Z1305⟩⟩,⟨⟨(R u1 Z420 1),(R u79 Z1587 79),Z3375,(R u1 Z420 1)⟩,⟨(R Z932 u81 81),(R u101 Z2000 101),Z3647,(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),Z2646,Z4072,(R u21 Z1133 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z3040 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1496,(R (R Z3183 u58 58) u190 190),(R u1 Z43 1)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1655 u80 80) u92 92),Z3472,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z985 u81 81),(R (R Z2353 u14 14) u48 48),Z3756,(R Z985 u81 81)⟩,⟨Z1194,(R u120 Z2790 120),Z1194,Z1194⟩⟩,⟨⟨(R u65 Z128 65),(R u78 Z1536 78),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z128 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1867 100),Z3522,(R (R u78 Z723 78) u80 80)⟩,⟨(R Z1040 u92 92),Z2553,Z3825,(R Z1040 u92 92)⟩,⟨(R u57 Z1251 57),(R u120 Z2840 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z296 u69 69),Z1562,Z3321,(R Z296 u69 69)⟩,⟨(R Z906 u17 17),(R u37 Z1959 37),Z3610,(R Z906 u17 17)⟩,⟨(R u21 Z1085 21),Z2606,Z4042,(R u21 Z1085 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2936 121),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z447 65),Z1592,Z3412,(R u65 Z447 65)⟩,⟨Z942,(R u42 Z2135 42),Z3663,Z942⟩,⟨(R u21 Z1143 21),(R u60 Z2656 60),(R (R Z4134 u48 48) u112 112),(R u21 Z1143 21)⟩,⟨(R Z1389 u92 92),(R u57 Z3112 57),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1507,Z3207,(R u65 Z67 65)⟩,⟨(R u76 Z546 76),(R u42 Z1729 42),Z3489,(R u76 Z546 76)⟩,⟨Z995,(R u43 Z2394 43),Z3769,Z995⟩,⟨(R u120 Z1215 120),(R u120 Z2794 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z147,(R u78 Z1540 78),Z3260,Z147⟩,⟨(R (R u79 Z773 79) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3547,(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1050 21),(R (R Z2563 u58 58) u178 178),Z3872,(R u21 Z1050 21)⟩,⟨(R u121 Z1268 121),(R u120 Z2907 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1577 u15 15),Z3326,(R Z349 u69 69)⟩,⟨Z923,(R u37 Z1970 37),Z3633,Z923⟩,⟨(R u85 Z1106 85),(R (R Z2616 u59 59) u179 179),Z4050,(R u85 Z1106 85)⟩,⟨(R Z1338 u92 92),(R u121 Z2942 121),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u79 Z1598 79),Z3420,(R (R Z480 u12 12) u14 14)⟩,⟨Z946,(R u43 Z2188 43),Z3670,Z946⟩,⟨(R u85 Z1157 85),Z2677,Z4146,(R u85 Z1157 85)⟩,⟨Z1393,(R u121 Z3132 121),Z1393,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1461 21),Z3158,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u78 (R u76 Z497 76) 78),Z1609,Z3441,(R u78 (R u76 Z497 76) 78)⟩,⟨Z969,(R u37 Z2278 37),Z3746,Z969⟩,⟨(R u85 Z1169 85),(R u100 Z2689 100),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1521 u14 14),Z3225,(R u1 Z92 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1765,Z3500,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2490 57),Z3813,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2823,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R u76 Z181 76),(R u78 Z1545 78),Z3294,(R u76 Z181 76)⟩,⟨Z894,(R u37 Z1910 37),Z3599,Z894⟩,⟨(R u21 Z1077 21),Z2589,Z4026,(R u21 Z1077 21)⟩,⟨Z1293,(R u57 Z2927 57),Z1293,Z1293⟩⟩,⟨⟨(R u1 Z408 1),Z1584,Z3353,(R u1 Z408 1)⟩,⟨Z928,(R u101 Z1985 101),Z3642,Z928⟩,⟨Z1129,Z2643,Z4064,Z1129⟩,⟨Z1355,(R u121 Z2981 121),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1482 85),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z37 1)⟩,⟨(R u43 Z528 43),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3469,(R u43 Z528 43)⟩,⟨Z980,Z2329,Z3753,Z980⟩,⟨Z1188,Z2771,Z1188,Z1188⟩⟩,⟨⟨(R u65 Z115 65),Z1530,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z115 65)⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1797 100),Z3517,(R (R u78 Z718 78) u80 80)⟩,⟨(R Z1037 u92 92),Z2547,Z3821,(R Z1037 u92 92)⟩,⟨(R u57 Z1242 57),(R u120 Z2837 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1557,Z3318,(R (R Z272 u5 5) u14 14)⟩,⟨Z899,(R u37 Z1914 37),Z3606,Z899⟩,⟨(R u21 Z1082 21),Z2593,Z4034,(R u21 Z1082 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2932 121),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z1588,Z3384,(R (R Z429 u41 41) u137 137)⟩,⟨(R Z934 u81 81),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3649,(R Z934 u81 81)⟩,⟨(R u21 Z1140 21),Z2647,Z4077,(R u21 Z1140 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3105,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1500,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z44 1)⟩,⟨(R u76 Z541 76),(R (R Z1657 u80 80) u92 92),Z3473,(R u76 Z541 76)⟩,⟨(R Z988 u81 81),(R u78 Z2365 78),Z3757,(R Z988 u81 81)⟩,⟨Z1199,(R u120 Z2791 120),Z1199,Z1199⟩⟩,⟨⟨(R u65 Z129 65),Z1537,(R (R Z3237 u59 59) u191 191),(R u65 Z129 65)⟩,⟨(R u79 Z764 79),(R u37 Z1873 37),Z3524,(R u79 Z764 79)⟩,⟨(R Z1041 u92 92),Z2557,Z3854,(R Z1041 u92 92)⟩,⟨(R u57 Z1254 57),(R u120 Z2841 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1566,Z3322,(R (R Z326 u5 5) u15 15)⟩,⟨(R Z908 u17 17),(R u37 Z1960 37),Z3612,(R Z908 u17 17)⟩,⟨(R u21 Z1086 21),Z2610,Z4043,(R u21 Z1086 21)⟩,⟨(R Z1335 u92 92),(R u121 Z2938 121),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨Z459,(R u79 Z1595 79),Z3415,Z459⟩,⟨Z943,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3665,Z943⟩,⟨(R u21 Z1144 21),(R u60 Z2662 60),(R (R Z4139 u48 48) u112 112),(R u21 Z1144 21)⟩,⟨(R Z1390 u92 92),(R u57 Z3117 57),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1511,Z3208,(R u65 Z69 65)⟩,⟨(R u79 Z555 79),(R u42 Z1732 42),Z3491,(R u79 Z555 79)⟩,⟨Z1001,(R u43 Z2399 43),Z3773,Z1001⟩,⟨(R u120 Z1217 120),(R u120 Z2795 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1541,Z3261,(R (R Z163 u12 12) u36 36)⟩,⟨(R (R u79 Z775 79) u80 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3548,(R (R u79 Z775 79) u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2565 u58 58) u178 178),(R (R Z3909 u48 48) u112 112),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1271 121),(R u120 Z2910 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z353,(R Z1579 u15 15),Z3327,Z353⟩,⟨Z924,(R u37 Z1971 37),Z3635,Z924⟩,⟨(R u85 Z1107 85),(R (R Z2618 u59 59) u179 179),(R (R Z4056 u48 48) u112 112),(R u85 Z1107 85)⟩,⟨Z1339,(R u121 Z2943 121),Z1339,Z1339⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R u79 Z1599 79),Z3424,(R u78 (R u76 Z486 76) 78)⟩,⟨Z954,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3689,Z954⟩,⟨(R u85 Z1159 85),(R u120 (R u100 Z2679 100) 120),Z4147,(R u85 Z1159 85)⟩,⟨(R u21 Z1449 21),(R u121 Z3137 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
