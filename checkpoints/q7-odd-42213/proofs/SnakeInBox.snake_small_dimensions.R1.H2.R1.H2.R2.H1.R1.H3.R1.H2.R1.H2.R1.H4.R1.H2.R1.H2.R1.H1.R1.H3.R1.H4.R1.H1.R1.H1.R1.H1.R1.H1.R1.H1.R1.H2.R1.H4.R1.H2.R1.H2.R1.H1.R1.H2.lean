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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080578612) (lf 57349) (lf 57349)) (lf 483373) (lf 1908945) (lf 8523849851)) (node (node (lf 1187977) (lf 17047576702) (lf 1187977) (lf 1187977)) (lf 11215841098488869093392) (lf 51132995510293) (lf 3293443)) (node (lf 12282159239) (lf 9076653868811560468630) (lf 486445941139456068) (lf 3195205)) (node (lf 55528894341157) (lf 12953575607) (lf 16980484301) (lf 11275567144))) (node (node (node (lf 1089541) (lf 12885606464) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 1679437) (lf 68727664902236)) (node (lf 13892722831) (lf 11879653521) (lf 14832853147) (lf 3326229)) (node (lf 86322065875085) (lf 9224227824150620029082) (lf 61029808136231) (lf 3342667)) (node (lf 8412526040113556504708) (lf 35738356162593) (lf 17114718415) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 17047249022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 8707854109071898083468) (lf 9335178535360133824700)) (node (lf 1543675923) (lf 1482805) (lf 138553297944780) (lf 3227941)) (node (lf 855771900466610318) (lf 103916399665309) (lf 66527500755045) (lf 3309933)) (node (lf 127005875314855) (lf 1153027620231053472) (lf 17248690353) (lf 876579))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14966972559) (lf 9445881521099733975230)) (node (lf 10537312403) (lf 1499191) (lf 6308986960) (lf 3178801)) (node (lf 12953329821) (lf 35738356244535) (lf 893035) (lf 9663963152)) (node (lf 468396903785332744) (lf 56630687948871) (lf 2056439) (lf 125355600674856)))) (node (node (node (node (lf 286727) (lf 13087719478) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 745549) (lf 8523833403)) (node (lf 86321394720901) (lf 11879702697) (lf 50583239688212) (lf 3178761)) (node (lf 87970997764232) (lf 8254890043) (lf 9003074085041039229124) (lf 3342661)) (node (lf 88255274414894044026257412) (lf 17114341567) (lf 139104127590573) (lf 1597596))) (node (node (node (lf 2483200005) (lf 15772155968) (lf 2483200005) (lf 2483200005)) (lf 3020201997) (lf 6241755205) (lf 68726725247036)) (node (lf 1187857) (lf 3691421747) (lf 9224371956933029675162) (lf 3293463)) (node (lf 121506572181645) (lf 68723570860085) (lf 495453140528185382) (lf 3277149)) (node (lf 30239321546759) (lf 292768064666468384) (lf 140203773452463) (lf 12885426211))) (node (node (node (lf 2617434119) (lf 876628) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 7449747535) (lf 69827243532351)) (node (lf 225194276496244755) (lf 32988906012708) (lf 8523604059) (lf 3162407)) (node (lf 999903581619536014) (lf 106115557138589) (lf 1621361843598311524) (lf 3260783)) (node (lf 127005875298439) (lf 1728707) (lf 1153052362329948336) (lf 983075))) (node (node (node (lf 1188972292462395396) (lf 138553766936676) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 12819226767) (lf 5436465169) (lf 17249067261)) (node (lf 12147990677) (lf 34638307581975) (lf 6174670880) (lf 3195197)) (node (lf 417827) (lf 69823350956079) (lf 1941739) (lf 100065222246416)) (node (lf 97318121824393) (lf 1468229558850871302) (lf 2056419) (lf 11275272232)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 1486246157188972620) (lf 16980598971)) (node (lf 112710479093893) (lf 106114751766697) (lf 5839044630) (lf 3326217)) (node (lf 10537361555) (lf 4501284810151336230938) (lf 9003074083391570215076) (lf 3260743)) (node (lf 99517145063557) (lf 12819292335) (lf 69826438291535) (lf 15436316774))) (node (node (node (lf 9463472261) (lf 1597524) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 7315496973) (lf 141304224719037)) (node (lf 114910844559501) (lf 3691405331) (lf 68725718605909) (lf 3293467)) (node (lf 8117414157133615939732) (lf 68723570810925) (lf 135805189808295) (lf 3195235)) (node (lf 56628540137479) (lf 106115691323553) (lf 16040960177) (lf 688163))) (node (node (node (lf 11208302727) (lf 17046683732) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 7449862223) (lf 69827176415294)) (node (lf 14161240211) (lf 99517816152213) (lf 69825364451415) (lf 3309863)) (node (lf 158333969637392) (lf 139101174472861) (lf 1908967) (lf 3252619)) (node (lf 1384489) (lf 55531042021381) (lf 1007667) (lf 17046683683))) (node (node (node (lf 1122439) (lf 15436021862) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 14027448465) (lf 141304291885248)) (node (lf 47832446984211) (lf 34088551759894) (lf 15504023779) (lf 3326269)) (node (lf 1466531) (lf 11732696719620923932726) (lf 1941613) (lf 125353990062096)) (node (lf 792726454291169416) (lf 14027382981) (lf 16980549861) (lf 105565196386356)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 1925327) (lf 2072701)) (node (lf 918828892453707908) (lf 12953460909) (lf 8255168603) (lf 3178773)) (node (lf 120407060603027) (lf 16845873339) (lf 57731273252903) (lf 3195211)) (node (lf 125906229502117) (lf 9371810785588751548590) (lf 13503584176538449985582) (lf 16912711804))) (node (node (node (lf 13221601413) (lf 1597547) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 15906480325) (lf 9445872513900345131228)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 68725718556749) (lf 3244321)) (node (lf 14966595735) (lf 11658900736126696718380) (lf 9076843046387410583718) (lf 3178857)) (node (lf 100617059377319) (lf 869299194305052832) (lf 16040730801) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 1925206) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 14027448463) (lf 141304358887615)) (node (lf 46732801122309) (lf 1098981675319574676) (lf 17114587343) (lf 3244331)) (node (lf 1319057) (lf 139100905906333) (lf 15638241449) (lf 3277179)) (node (lf 26940786663433) (lf 13758931077) (lf 2056437) (lf 105564391079976))) (node (node (node (lf 11342520453) (lf 1925240) (lf 11342520453) (lf 11342520453)) (lf 35737416605737) (lf 14027432081) (lf 3219847)) (node (lf 1237139) (lf 1107989974220161190) (lf 55531981545509) (lf 3309887)) (node (lf 55528357437477) (lf 106115691405495) (lf 13429788191944845393964) (lf 138548129792016)) (node (lf 1044931881915957384) (lf 1630345) (lf 17114783975) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 385059) (lf 1908873) (lf 8389615707)) (node (node (lf 11342585993) (lf 16912449656) (lf 11342585993) (lf 11342585993)) (lf 11215908654132681342992) (lf 6174711876) (lf 3318163)) (node (lf 12282159251) (lf 1531963) (lf 486445941139456036) (lf 3227973)) (node (lf 55528894275589) (lf 140200686117047) (lf 16980484269) (lf 12080873524))) (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 5436448837) (lf 68727664902204)) (node (lf 11745222791) (lf 12953460881) (lf 14967070931) (lf 3211543)) (node (lf 103914386186381) (lf 1548349) (lf 495453140528414790) (lf 3178833)) (node (lf 1368103) (lf 35738221944865) (lf 17114718383) (lf 12080930868))) (node (node (node (lf 1105927) (lf 704596) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 1695823) (lf 9445872510601273245884)) (node (lf 3422724115) (lf 33538661834773) (lf 121510666272924) (lf 3260709)) (node (lf 999887088542466190) (lf 139100906021045) (lf 57731273498665) (lf 3342701)) (node (lf 127004935774343) (lf 1153027620096835744) (lf 1153052362330144976) (lf 1925155))) (node (node (node (lf 22541129293831) (lf 15301697636) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 16040714383) (lf 9445881521099197104318)) (node (lf 12147925139) (lf 34638307680295) (lf 51683221176352) (lf 3211569)) (node (lf 1335331) (lf 69823350956091) (lf 909419) (lf 10939924496)) (node (lf 468400752277372936) (lf 56630151012359) (lf 2023651) (lf 126455112319016)))) (node (node (node (node (lf 1161947396767268868) (lf 12214501430) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1433773) (lf 876621) (lf 114248139091603012690067514)) (node (lf 95118293082253) (lf 106114751783057) (lf 52232641372183) (lf 3211529)) (node (lf 155035032051730) (lf 4228341811) (lf 9003074085041039229092) (lf 3162439)) (node (lf 99517413531813) (lf 12819325111) (lf 139104127393965) (lf 1278036))) (node (node (node (lf 4630683653) (lf 12885884992) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 7315497029) (lf 141304224768221)) (node (lf 26940249612297) (lf 3959857203) (lf 1810525) (lf 3326231)) (node (lf 121508719730829) (lf 35738221977645) (lf 495452590436827174) (lf 3211615)) (node (lf 56628540153895) (lf 35738289045536) (lf 131407143362735) (lf 12886237248))) (node (node (node (lf 4764917767) (lf 1925204) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 6375989319) (lf 69826438225983)) (node (lf 10134659219) (lf 32988906012692) (lf 6376054863) (lf 3211559)) (node (lf 999903581216882830) (lf 139101174472885) (lf 1621353597059760168) (lf 3285391)) (node (lf 6715398561535624495238) (lf 1859779) (lf 1153052362061512880) (lf 1335416))) (node (node (node (lf 9731907719) (lf 139653278580836) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 5436448785) (lf 141304359002305)) (node (lf 12147925125) (lf 34088551858214) (lf 1859683) (lf 3244349)) (node (lf 811043) (lf 69823216705591) (lf 1958123) (lf 13087408144)) (node (lf 128104984289447) (lf 15503843527) (lf 2056371) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 1679555) (lf 17114816731)) (node (lf 112711552966797) (lf 97318390276241) (lf 51682885550102) (lf 3244301)) (node (lf 12550643867) (lf 12819341499) (lf 9003074085041038983332) (lf 3293511)) (node (lf 125906229469349) (lf 140200551833775) (lf 69826438291503) (lf 1278059))) (node (node (node (lf 10000343173) (lf 1597526) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 14832771277) (lf 141304224522429)) (node (lf 6493974569610265067656) (lf 92484965266054652776169490) (lf 6241820749) (lf 3326235)) (node (lf 8117414157133615939724) (lf 11658630518499585720364) (lf 9076870068535266394310) (lf 3228003)) (node (lf 88858040197222780681601030) (lf 141300197744817) (lf 16040927409) (lf 1335380))) (node (node (node (lf 13355786375) (lf 15301640278) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 14027448519) (lf 69826371108926)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 69825364418639) (lf 3326247)) (node (lf 1319069) (lf 103915996946589) (lf 15638257833) (lf 3187075)) (node (lf 26940786663461) (lf 1459212463857246212) (lf 811059) (lf 17046986878))) (node (node (node (lf 11342520455) (lf 138553901154406) (lf 11342520455) (lf 11342520455)) (lf 35737416622121) (lf 14027448465) (lf 3162371)) (node (lf 47832446984199) (lf 279253416822489110) (lf 8634112179769926238370) (lf 3211583)) (node (lf 1859747) (lf 11732696719620923932718) (lf 68726792429645) (lf 126453501706256)) (node (lf 1044931881915957412) (lf 1630405) (lf 16980549813) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 1794243) (lf 68727732019293)) (node (lf 1216014783430647814) (lf 11879686289) (lf 549490837760466970) (lf 3227925)) (node (lf 120409073885339) (lf 12819325107) (lf 61029808365639) (lf 3244363)) (node (lf 125906229436549) (lf 1581121) (lf 17114718439) (lf 17046929534))) (node (node (node (lf 11074183301) (lf 1925315) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 13758931085) (lf 9445872513900345131196)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 12839492372788973043788) (lf 3293473)) (node (lf 12819062927) (lf 106115557187765) (lf 9076870068535266164902) (lf 3342697)) (node (lf 96218610196615) (lf 1153027620231151792) (lf 17248919761) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 983126) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 14966972615) (lf 141304358756543)) (node (lf 1243022085866012676) (lf 1098977826827436180) (lf 139652943790286) (lf 3260715)) (node (lf 1581217) (lf 9298023808194401632412) (lf 15638241449) (lf 3309947)) (node (lf 57727649128487) (lf 15369543813) (lf 2007267) (lf 13087604776))) (node (node (node (lf 1122437) (lf 16912449643) (lf 1122437) (lf 1122437)) (lf 26941055115281) (lf 1712273) (lf 3227907)) (node (lf 12282159251) (lf 1107989974220161174) (lf 59930430971973) (lf 3326271)) (node (lf 29139809902597) (lf 12953575611) (lf 16980484325) (lf 139647641436176)) (node (lf 1044931881915941000) (lf 1712325) (lf 17114783927) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 139650057355316) (lf 286725) (lf 286725)) (lf 483375) (lf 1044949476048404616) (lf 8389615675)) (node (node (lf 1384585) (lf 17046683768) (lf 1384585) (lf 1384585)) (lf 106114751783081) (lf 6174711828) (lf 3326211)) (node (lf 12282159239) (lf 4228358203) (lf 468429893160960036) (lf 3260741)) (node (lf 88253503491431971867082756) (lf 12953575599) (lf 15906480301) (lf 12215091254))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 6241787981) (lf 68727664771132)) (node (lf 13892968591) (lf 7084346957107568115856) (lf 14967070875) (lf 3227927)) (node (lf 121506572230797) (lf 35738222026805) (lf 495453140528414758) (lf 3293521)) (node (lf 30239724216359) (lf 35738289143856) (lf 16040714415) (lf 12214255651))) (node (node (node (lf 1543577607) (lf 15301640276) (lf 1543577607) (lf 1543577607)) (lf 8707709976289488437388) (lf 5436465223) (lf 2089087)) (node (lf 1812127763) (lf 29140480991253) (lf 1826911) (lf 3309861)) (node (lf 999903581619568790) (lf 139100906021021) (lf 66527500754985) (lf 3162479)) (node (lf 100617059360903) (lf 1614019) (lf 1153052362330144944) (lf 1335403))) (node (node (node (lf 22541129293829) (lf 15772450916) (lf 22541129293829) (lf 22541129293829)) (lf 11745419407) (lf 8781650092566125265038) (lf 9445881518900173848766)) (node (lf 99516339626131) (lf 34638307680279) (lf 6308986912) (lf 3309875)) (node (lf 303139) (lf 35738356211759) (lf 876643) (lf 92368640737296)) (node (lf 468400752277356552) (lf 56630687883271) (lf 2023635) (lf 11275165736)))) (node (node (node (node (lf 1106053) (lf 12214517814) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 745551) (lf 17114833147)) (node (lf 112710479126669) (lf 12953460911) (lf 6308945990) (lf 3227913)) (node (lf 155037179535378) (lf 4228341787) (lf 8707908163813707907236) (lf 3211591)) (node (lf 95119098552453) (lf 140200551866551) (lf 9298226494919463764140) (lf 1278038))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 4094009357) (lf 5167947789) (lf 139105067180253)) (node (lf 2951695233922430500872) (lf 3557187603) (lf 6241869909) (lf 3162395)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 131407277777063) (lf 3318163)) (node (lf 56627600613383) (lf 35738154827808) (lf 140203773255855) (lf 1597475))) (node (node (node (lf 4765048839) (lf 983124) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 7449731143) (lf 69827176546398)) (node (lf 14161191059) (lf 29140413874196) (lf 8523604055) (lf 3227943)) (node (lf 1318945) (lf 106115557073053) (lf 15638257893) (lf 3309935)) (node (lf 8486285992611741450374) (lf 1613893) (lf 1153051262549885104) (lf 16912449571))) (node (node (node (lf 9731907719) (lf 15435915366) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 1513254010252525584) (lf 17249067201)) (node (lf 99516339626117) (lf 34088551858198) (lf 6913040483) (lf 3277117)) (node (lf 1351843) (lf 69823216672815) (lf 1925347) (lf 9664364560)) (node (lf 97318121808009) (lf 15503777927) (lf 1859763) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 1925325) (lf 17114816699)) (node (lf 918828891648401540) (lf 11879686313) (lf 6376104027) (lf 3211535)) (node (lf 14698127515) (lf 12685107379) (lf 1892455) (lf 3342663)) (node (lf 125905424130181) (lf 17114325175) (lf 13503584176538450182222) (lf 1925276))) (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 15906513101) (lf 139104664527069)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 8389369941) (lf 3178785)) (node (lf 8117414155484147122316) (lf 11658900736126696767532) (lf 9076870068535266394278) (lf 3309923)) (node (lf 88859811084653856798556166) (lf 106115557105825) (lf 17248936145) (lf 704547))) (node (node (node (lf 11208351879) (lf 15435874390) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 14966989007) (lf 572024230268092478)) (node (lf 1220629) (lf 846776247694688404) (lf 12913288357382577635406) (lf 3162411)) (node (lf 10805813393) (lf 139100905971885) (lf 15638257833) (lf 3195259)) (node (lf 22542605918217) (lf 1459221259950268420) (lf 8188084274) (lf 98967321215016))) (node (node (node (lf 9731907717) (lf 139653412798566) (lf 9731907717) (lf 9731907717)) (lf 26941189333009) (lf 1712333) (lf 3187075)) (node (lf 1252030384766599174) (lf 135801968320663) (lf 1876069) (lf 3244351)) (node (lf 1351717) (lf 11732696719620923899950) (lf 68726792429613) (lf 15771762704)) (node (lf 8560081976655523119240) (lf 1712327) (lf 16443547829) (lf 12080283700)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 1925339) (lf 68727732019261)) (node (lf 9731956871) (lf 106114751733905) (lf 14967087323) (lf 3277077)) (node (lf 14698373275) (lf 12819325083) (lf 61029808365607) (lf 3260747)) (node (lf 6641602578041397330052) (lf 35738356260913) (lf 16040911055) (lf 11274616867))) (node (node (node (lf 13221666949) (lf 1597560) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 15906611405) (lf 9445872513900345000124)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 139103053766813) (lf 3178789)) (node (lf 14966546575) (lf 106115557187741) (lf 9076870067985174806694) (lf 3178861)) (node (lf 127005338443943) (lf 1153027620231151776) (lf 17248919729) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 16912449622) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 13893165199) (lf 9445881521099734106334)) (node (lf 1243039678052057092) (lf 9002857884217955877012) (lf 6376103969) (lf 3309867)) (node (lf 12953329809) (lf 9298010295745849426076) (lf 1908905) (lf 3342715)) (node (lf 216195324652584968) (lf 1026932878448541828) (lf 2007251) (lf 11274977320))) (node (node (node (lf 11342520453) (lf 16913358972) (lf 11342520453) (lf 11342520453)) (lf 35737416605713) (lf 14698569875) (lf 3252619)) (node (lf 1237127) (lf 1107986125593821334) (lf 57731139018789) (lf 3350935)) (node (lf 55528894308389) (lf 140200686117051) (lf 15906676941) (lf 1277987)) (node (lf 385069) (lf 14027366537) (lf 16577781943) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 105565330604086) (lf 155655) (lf 155655)) (lf 483363) (lf 647245) (lf 8523833435)) (node (node (lf 1207006484530044932) (lf 139654889193596) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 97318524493969) (lf 5704810516) (lf 3350935)) (node (lf 1237141) (lf 4094124083) (lf 486445941139210276) (lf 3293509)) (node (lf 88255274378863047984037892) (lf 140200686117039) (lf 139104127590605) (lf 12886179904))) (node (node (node (lf 4630585349) (lf 12885778496) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 7315529805) (lf 563017030879117372)) (node (lf 927837190414786694) (lf 1466419) (lf 14698569883) (lf 3277079)) (node (lf 121508719763613) (lf 68723839311931) (lf 468430992672604198) (lf 3342673)) (node (lf 56628003282983) (lf 35738289143840) (lf 140203773452495) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 15435874388) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 6376005711) (lf 69827243663423)) (node (lf 3422740499) (lf 33538661720085) (lf 6376087639) (lf 3326245)) (node (lf 999903581619568782) (lf 106115557138605) (lf 66527500738601) (lf 3211631)) (node (lf 127005875364007) (lf 1630403) (lf 1071986469257216176) (lf 1925283))) (node (node (node (lf 1188959098322862084) (lf 15301804132) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452263) (lf 1712209) (lf 9408965512754617893054)) (node (lf 10537312389) (lf 30239992635415) (lf 6308888608) (lf 3178813)) (node (lf 319523) (lf 69823350956087) (lf 1007723) (lf 98965710602256)) (node (lf 97318121824421) (lf 1468220762757849094) (lf 2023603) (lf 15771959336)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 876623) (lf 16980599003)) (node (lf 95118293049477) (lf 11879702673) (lf 6308945942) (lf 3293449)) (node (lf 155037179789339) (lf 8254906427) (lf 9003056068993060733092) (lf 3227975)) (node (lf 125905692598437) (lf 17114325179) (lf 1957999) (lf 15302099044))) (node (node (node (lf 2508919334607006007301) (lf 139650862661696) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7315365933) (lf 7315628109) (lf 141304224719069)) (node (lf 114908697043081) (lf 3959873587) (lf 8389369947) (lf 3244315)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 131407143526599) (lf 3162467)) (node (lf 56628540203047) (lf 106115691421873) (lf 16040960209) (lf 1597603))) (node (node (node (lf 10134560903) (lf 16912449620) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 5302181903) (lf 69827176546366)) (node (lf 14161207443) (lf 32988905898004) (lf 8523604047) (lf 3260711)) (node (lf 4362346513) (lf 139101174472877) (lf 15638257893) (lf 3342703)) (node (lf 8486322024707295297670) (lf 55531042086981) (lf 1007715) (lf 16912769148))) (node (node (node (lf 11342520455) (lf 15772467302) (lf 11342520455) (lf 11342520455)) (lf 8781505959783715618958) (lf 1712335) (lf 17249050817)) (node (lf 1237015) (lf 30239925518358) (lf 13060772241828668530722) (lf 3309885)) (node (lf 1368227) (lf 11732417495893935570990) (lf 2056427) (lf 9664380944)) (node (lf 128104984289445) (lf 1035941177349128326) (lf 9224480056518695862450) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 12214796342) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 1695939) (lf 16846119099)) (node (lf 918828892453732493) (lf 106114751766673) (lf 8255152219) (lf 3244303)) (node (lf 102814874558611) (lf 12685107355) (lf 61029942616135) (lf 3162443)) (node (lf 99517413499013) (lf 17114325167) (lf 13503516619794991923246) (lf 1278072))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 14832738501) (lf 139104664527037)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 8389369933) (lf 3211553)) (node (lf 8117414157133615890572) (lf 11658900734477227950124) (lf 8781695141208057757862) (lf 3342691)) (node (lf 88859811120685952352403462) (lf 141300197728433) (lf 17248936113) (lf 1335382))) (node (node (node (lf 13355835527) (lf 876630) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 16040730831) (lf 141304358985919)) (node (lf 46732801122323) (lf 1098981675319574692) (lf 17114587355) (lf 3195179)) (node (lf 12953329821) (lf 139100905971869) (lf 1908965) (lf 3219847)) (node (lf 57727112241189) (lf 15369609413) (lf 2023669) (lf 100066832859176))) (node (node (node (lf 9731907717) (lf 983147) (lf 9731907717) (lf 9731907717)) (lf 35737416622097) (lf 14027432081) (lf 3195139)) (node (lf 1252047976952643590) (lf 855784546461073558) (lf 59930162520133) (lf 3277119)) (node (lf 29140078370853) (lf 11732696719070832541742) (lf 13429720636300764741676) (lf 9664659472)) (node (lf 1044928033423917192) (lf 1908935) (lf 138554908639412) (lf 12080300084)))) (node (node (node (node (lf 873787397950718084) (lf 12885590080) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 1053962173398220994) (lf 68727731888189)) (node (lf 11745239183) (lf 12953460905) (lf 16846135515) (lf 3293461)) (node (lf 981886983818403986) (lf 16845889723) (lf 56631493189671) (lf 3293515)) (node (lf 8412490009117514285188) (lf 35738356260897) (lf 16040911023) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 15906480269) (lf 9445872513899808129212)) (node (lf 1204243) (lf 12550824083) (lf 139103053652125) (lf 3195173)) (node (lf 12819030159) (lf 139101174472891) (lf 1908841) (lf 3195245)) (node (lf 100616656707719) (lf 9445602264933595480224) (lf 17248886961) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 17046683734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 16040845519) (lf 9445881521099734106302)) (node (lf 1243039680132456466) (lf 1098981675319459988) (lf 6376005665) (lf 3326251)) (node (lf 10805813393) (lf 1564735) (lf 1925227) (lf 10470162448)) (node (lf 468400752277372964) (lf 1630279) (lf 2007219) (lf 11274993704))) (node (node (node (lf 11342585993) (lf 17046683755) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 119860928987282) (lf 3260675)) (node (lf 1499287) (lf 1107989974220062870) (lf 59930162274341) (lf 3178821)) (node (lf 55528088969221) (lf 106115691372719) (lf 15906676909) (lf 1335452)) (node (lf 368675) (lf 1613961) (lf 2056315) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1232305c5670c15 0xbfa444c3e10996 0xb7a17bc2f70bce 0xbea16ac2d50bbe) (w 0x64416a42ff856a 0x1804328488b81da 0x8e411d812c911b 0xdf41c3821c911f)) (q (w 0x22462aa840486fb 0x18fe32185d90c7d 0x4d2321c34905b1 0xc0209ac43b086e) (w 0x8741c9865f04ce 0x224e31f834506b2 0x143628685db0a25 0x8241b681a505d5))) (q (q (w 0x19f435e86d9030e 0x2c339867b0cea 0x22560f483b88a27 0x14d244bc26d014d) (w 0xbb244cc5e70bda 0xaa4176489b8ba2 0x444072812c913b 0x3e407e801e913f)) (q (w 0x228e2eb82d89143 0x229615e82bb023d 0x1fe2367c74b0d9d 0x2112453c8030af6) (w 0x872454c84f0af6 0x148a1c2c37b070a 0x19ac31e48ab89da 0x168c13748ad8c1a)))) (q (q (q (w 0x22c63ab8718915f 0x22b2459c3890281 0x87245ac34b0be6 0xe5417b48b7872e) (w 0x17ec1ca82fa9173 0x1f642ad88229177 0x22fe2bd8508917b 0x18ea459c15b1165)) (q (w 0x219410e48c18c1a 0x230e0b6818b0326 0x1e1a462c3670ca1 0x1a8c07a48c782a6) (w 0x232e0a981409193 0x422466c6a301ed 0x872467c0e902a6 0x94417548d18522))) (q (q (w 0x54c0a1425184aa 0x235615482cc91a7 0x1aa246bc57b0c7d 0x1cb438f46838d06) (w 0x1aa610484110dba 0x200246cc5a30439 0xae416c48db8be6 0x237e227848c91bb)) (q (w 0xb52470c29f0775 0x168c2e248e38316 0x56c1c483c091cb 0x82434386de91cf) (w 0x23a62fd82fa8dbf 0xeea475c1bf05ed 0x23b61a5818b06fa 0x17a477c2bd05f5))))) (q (q (q (q (w 0x174c28248f1837e 0xd5c2f9863c91e7 0x23de308821c91eb 0x1a9247cc35f0755) (w 0x3a43fa46a58ea2 0xad416c48fb8f16 0x1aae34386aa91fb 0x8c410e48ff81ea)) (q (w 0x1f2c41e801e9203 0x12fc2c0863e907b 0x241626684e69207 0x241e0e085fd0a75) (w 0xbda484c35705b1 0xe3410e490b8372 0x5b40b781f6921b 0x24462b8863e921f))) (q (q (w 0x422489c6070ca1 0x1574487491582b6 0x24662bd85c4922f 0x82248dc5fb05f9) (w 0x70c0fc46dd8dba 0x177c31c491d8aaa 0x46425448939126 0xa540fd411988fa)) (q (w 0xa440c581fa923f 0x248e14f83c09243 0x24963db88331141 0x228641887b31141) (w 0x15740fd823d0b89 0xad42f98908924f 0x157414f81f89213 0x5841a883c29253)))) (q (q (q (w 0x24b615482ca9257 0xeb224fc49f0bdd 0x1804312492f829a 0x24ce1b382ea9263) (w 0x116c252c4a509b5 0x17ba49ac1490282 0x174431249378c2e 0x24ee266848c9273)) (q (w 0x24f620888b10e8d 0x5d40ef493f8b2e 0x250e2e888c49283 0x251e26689459266) (w 0x19ea4a4c60d0cb9 0x252e00586d90ea2 0x25361a183550439 0x13824a7c02d03c1))) (q (q (w 0x19e446449518852 0xb2233cc00b0cee 0x1d4438d49538552 0x255e0a784e892ab) (w 0xb624acc5870a11 0xaa4175495b8646 0xd141ac821c92bb 0x25860be850492bf)) (q (w 0x5240a1831d0731 0x1a16343868492c7 0x872343c0d50911 0xb6c16c838b0472) (w 0x17ba4b2c2b505fe 0xf3428449678576 0x39446e49698906 0xd7c2ff865091bb)))))) (q (q (q (q (q (w 0x25b60be81de92d7 0x25724b7c2bb0439 0x1744175497186ce 0x25d625a893092e7) (w 0x18924bbc1750599 0xde41de4979865a 0x114c2c2841e92f7 0x25f61e385cb0b8a)) (q (w 0x8724bfc3950cbd 0xd341c249818c2a 0x260e0ab83c30782 0x18824c2c46709d1) (w 0x12d44bc49878c02 0xef24c4c60112f3 0x19ec005498b82ae 0x96c1dd467b8cfa))) (q (q (w 0x10d42c6467d84c6 0x12224c6c5c50b96 0x44c0a2498f879a 0x264e36f874e9323) (w 0xbea4cac42b0c41 0x265e0b781c712de 0x8724ccc2b505ad 0x252c104499b837a)) (q (w 0x26760cc89989297 0xee24cfc5d10595 0x1b6410449a1829a 0x268e2e982ea8db3) (w 0x14024d2c5d10c41 0x1c6c20849a78b9e 0x26a619d821c8e37 0x26ae1a983410439)))) (q (q (q (w 0x184c26b81150951 0x26be2bd850a935b 0x142a4d8c23905b1 0xf3424349b38b12) (w 0x26de2e88650936b 0x19ce33a86730015 0x199a33ac0ef0925 0x26ee26289b9872a)) (q (w 0x199a4c0c56f1301 0x120a4dec61309ae 0xaec19049bf879a 0x270e306865e9383) (w 0x95c2cb83631325 0xbba4c9c64d0ca2 0x133424949c58552 0x272626684e4938f))) (q (q (w 0x1ab249cc9390595 0x3bc0a446ad8ea6 0x1f7c26687ec9397 0x273e08880d2939b) (w 0x1f624e8c38f0ccd 0x4224e9c8070382 0x1d405a49d581fe 0x2766077810893af)) (q (w 0x272a4edc07f0175 0x4c24e5c491098a 0x4440a049dd822a 0x278625a862493bf) (w 0x1caa4f1c27f0759 0x135626a84111162 0x2742395c08913ad 0x99405348b18c2a))))) (q (q (q (q (w 0x26a61a389a893a3 0x276a4ebc5710c51 0x33c23f49db8542 0xb342e9850293cb) (w 0x172c21a85c493cf 0x148c2e78654886b 0x20ec4f285ee93d3 0x27962b7841d0ada)) (q (w 0x18ec1de858906f9 0xb5a4f5c60d0696 0x8dc31d85eb0462 0x27be14683c093db) (w 0x2ea052c0a5028d 0x22c09b49f1813e 0x27d62d4821c93e7 0x27de1a5887d1351))) (q (q (w 0x8724fcc0d505b1 0xf0a19ec33d069a 0x1d5c38049fb8532 0xadc0cf82d68e03) (w 0x17417e49fd841e 0x164c35449ff80b6 0xdfc19e4a018b22 0x25ea501c3c10786)) (q (w 0xa64146821d067a 0xd1c4fd497b9406 0xf0c14c838493f7 0x4040e64a03877a) (w 0xbe417d816f04b6 0x163c1ef853c940b 0x197c29682f8940f 0x3a416a452d8706)))) (q (q (q (w 0x282e12d83c09413 0xbea506c09f04dd 0x17ac16c4a0f81de 0x121c25580d50c7a) (w 0x71c17c4a118906 0x285608983209427 0x285e2fd838305f1 0xce019803505a9)) (q (w 0x18ea50cc58f0a65 0x18ec43e4a1b8af6 0x240612e8900943b 0xf0c16c82df056e) (w 0x287e1be89ee85bf 0x28862ed85ed05ad 0xb6a511c59b0cb9 0x262512c5db0bda))) (q (q (w 0x1a140054a27887e 0x28a62fc85348d0b 0x522515c1c905f9 0x27405d4a2d813e) (w 0x24361c9890c945f 0x28c62fa819b05b5 0xbf2519c58f0cbd 0x28d615a82ff04c6)) (q (w 0xbfa51bc4ed0a49 0x26c416d4a398bfa 0x28ee12d82f69363 0x149a51ec90d05fd) (w 0x28d44b24a3f89da 0x28f62fd8a3c92cb 0x29061c185fb05fd 0x872521c9810cbd))))))) (q (q (q (q (q (q (w 0x2862522c34f067e 0x291e3268a1987be 0xd76105821506b9 0x292652282611385) (w 0xf02525c5eb0cbd 0xbda51dc37f1476 0x18043274a4d8702 0x19842d18980949f)) (q (w 0x25543814a518cca 0x22ea381c3d50822 0x29424aac2b501fe 0x17e42cd88b1116e) (w 0x8741c78660916f 0x15a431d4a539302 0xef416c82df0bd6 0x178433242df8696))) (q (q (w 0x8ec0cf46638cc6 0x118c44b4665806e 0x274602a89d0912f 0xfba332c16d0cc9) (w 0xf2c27943ef878e 0xf261e4847e89e7 0x72a1eec3c507b9 0x5bc0e741cb82de)) (q (w 0x7360b781cc839f 0x67a23fc5690b19 0x5b40ce419f82da 0x6860b681a0833b) (w 0x190a2c6c16d1201 0x15842bc464381d2 0x15de2b085768af3 0x6ca451c5e71145)))) (q (q (q (w 0x59c0db41b382ce 0x6d60b381b4836f 0x612159c1690565 0x158c2cc418582ca) (w 0x16562b185948b33 0x13ba2cbc5630b2d 0x5940c344ef8aca 0x6260b28188830f)) (q (w 0x26ca480c0731239 0x57c395491d8be2 0x26ce1aa89ec8e57 0x265a493c295124d) (w 0x8444be49978bfa 0x86610c89fc92fb 0x292246fc4d311bd 0x17ec29649ed876e))) (q (q (w 0x27f62b18a008a5b 0x27aa476c16d11d9 0x183444949eb8be2 0x28062f98a109127) (w 0x2a289c1650a25 0x19dc00546818d02 0x2e33f800a8cef 0x82233fc6d50411)) (q (w 0x1b6c10446d58dae 0xace37282b28413 0x104236bc7170821 0x1c7420846db8e32) (w 0x1c5e38f84108dcb 0x13ba208c7210821 0x1cdc27747198e66 0x1c7e39884ee8e3b))))) (q (q (q (q (w 0x13ba390c73509dd 0x1d6430544ef8e5e 0x1cc63ae860a8e5f 0x182a399c7550c15) (w 0x1d4c364460b8eb6 0x1c2e3a9870a8d93 0x19fa39ac7530e89 0x1d4c36b467f8ea6)) (q (w 0x13be3a984ee8daf 0x1ba235fc7570d7d 0x1d5c39f46e98eae 0x19de3ab86768e6f) (w 0x1b6a36ac7570da9 0x1d5c38f46db8eae 0x1cce3ab87328e3f 0x1a6a346c7510d19))) (q (q (w 0x1d44360469b8ea2 0x1b363a886cc8d83 0x1c62387c7510e1d 0x1d2c36147198ea2) (w 0x1cfe3a587488d87 0x1c42382c74b0e09 0x1d2c00547118e96 0x8263a582088017)) (q (w 0x1a3a372c74b0dc9 0x1cb434f468f8e5a 0x1ac639686b08d3f 0x1c1a35dc72d0d75) (w 0x1cb438947078e5a 0x1c9639687248e27 0x1c5a340c72d0d01 0x1bf437d47178e5a)))) (q (q (q (w 0x1b1e37e86c68df7 0x1b4a359c6fd0d65 0x1bf434846d38dfa 0x1a8637e86a08d23) (w 0x7a378c6fd0de1 0x105c00f46fd9076 0xf161e2801e882f 0x7a396c7ad003d)) (q (w 0xf1c00f47459072 0xf2e1e5801e878f 0x7a209c413003d 0x1f6c00f441b8836) (w 0x1d2e41a801e8e93 0x7a3a8c831003d 0x20fc00f4753903a 0x1d5e420801e8eab))) (q (q (w 0x7a3acc833003d 0x20dc00f475b9012 0x1eb63f9801e8ebb 0x7a3b5c76b003d) (w 0x7420f401f8f12 0x1e263d7841e803b 0x107a009c013083d 0x1f1c3c440198032)) (q (w 0x1bf63e386fc883f 0x1cb2279c17309e5 0x1f143a2472d82c6 0xf2e0b983ca8e8b) (w 0x1c8238ec16b0e39 0x5ac277472182d6 0x1c7e0b5871e89df 0x1d2238cc16b0e31)))))) (q (q (q (q (q (w 0x1eec3a547498f3e 0x1d463d987508e97 0x1d523a9c7ab0ea5 0x1f4c3ab47558f9e) (w 0x1d663db87588eaf 0x1d723adc7a70eb5 0x1e8c3d6475d8f7e 0x1d8e3b1876a8f13)) (q (w 0x26ca00fc77f003d 0x265c17b476b8be6 0x1ebe1d789ec8f5b 0x224a3e3c66b13d5) (w 0x5f44f347db8bf6 0x40407d87528fe7 0x18a42b885109013 0x20760be85068a23))) (q (q (w 0x20c60be88f30591 0x20ce15682ab1295 0x20d616782cb02f6 0x4c00c801d1079) (w 0x3ec41e483790f2 0x17f429c48398202 0xae416d483b8382 0x2434474483f8326)) (q (w 0x89421586a89083 0x224e28185050ac2 0x154c474c59b0b89 0x265e0c882da91e7) (w 0x16324d9c32d0f05 0x7e40fb82f9071a 0x17ec2cd85531132 0x6f44c0438d8382)))) (q (q (q (w 0x23cc32f85350afe 0x156427885f90b36 0x27ae0e0853493cf 0xe1c1e049ed8b36) (w 0x1ebe1de8a450f5e 0xadc508c03b05ad 0x97410e82198432 0xb7c1e183bd0ed6)) (q (w 0xb5433281368ed7 0x140c2e786209493 0x18f411b88f694ab 0x6b44a548f78c7e) (w 0x18343304a57834e 0xd2c2f9876a94b3 0xec11e819e8ed7 0x18f42f582d705b2))) (q (q (w 0x68c0ef4a5b8c7e 0x86416c4a5d82ea 0xa2c10e4219856e 0xd7c1dc4297852e) (w 0x244e264891294bf 0x28da062c0c50219 0xadc50a410d8356 0x59c0b281de94c3)) (q (w 0x5760ae877094c7 0x1752532c2b105d9 0x12b42414a6789ee 0x12b426484e494d3) (w 0x29b60db81de94d7 0xdd2488c4ab1221 0x206a1b8c371040a 0x13921bac3810712))))) (q (q (q (q (w 0x8243764a6f8956 0x2740a44a71866e 0x29d6118819e94e7 0x1d4a04cc43b0131) (w 0x29de0098019003a 0x1d5a53cc1a905dd 0x29ee44080130032 0x2f253ec13d0171)) (q (w 0x296203bc08900ee 0x1b45174a7f8cd6 0x2a062558484945f 0x2ca541c389077d) (w 0xe041dc40b38116 0x5ac28187b8950b 0x188c43d4a8782ca 0xcca544c5610ace))) (q (q (w 0x82437b4a8b8dce 0x1882546c30506e6 0xabc2ea4a8f8ace 0x2a4e30286249523) (w 0x2a5603b8a2f1079 0x193a54bc47b00ed 0x230254cc24b049a 0x55c5414a9b8cd6)) (q (w 0x1cf42bc4a9d8cda 0x89454fc5610dae 0x9244b98a989543 0x19b454149738496) (w 0xa0c33f86e09507 0x1b8601585068507 0x1c8e23686d70e45 0x1c22551c2250af1)))) (q (q (q (w 0x2a9601583d30d0a 0x2522506c3911419 0x2aa62cd8aa78cd2 0x19a4555c39514b1) (w 0x2abe2b28502955b 0x5bc2b582671299 0xeec1a38a509563 0x149a559c66d0706)) (q (w 0x9241784ab58ba6 0x92c1754ab78496 0x2a3e2b08a8e9573 0x2aee0b3816503c1) (w 0x120a55ec2230c51 0xc9c5494abf879e 0x2b0e2a885c69583 0x15cc21189a70c41))) (q (q (w 0x2b160258526934f 0x2b1e1268249146d 0x148a564c4ed0a05 0x1e62565c44b08a2) (w 0x23f2566c34b0692 0x2b12567c5f30696 0xc3c1b94ac58092 0x2b4e2cd85ca95a3)) (q (w 0x201a370c17f0dc1 0x141a56ac8190cde 0x18f256bc429085e 0x1d0a56cc2dd0bd6) (w 0x2b6e2b08aa30dbe 0x2b762b385630c99 0xd8c56fc6090ca1 0x209c45a887e95c3)))))))) (q (q (q (q (q (q (q (w 0x19bc4174ae390f6 0x19b44434ae58cd2 0x1402572cae5105a 0x17cc56c4ae7885e) (w 0x2ba62cd866295b3 0x2bae2a8847b0b8d 0x1012576c4ed1589 0x11243264aef88f6)) (q (w 0x2aba578c4cf09ce 0xd8c1d34aaf8ac2 0x2bd601f83c495e7 0x78257bc583033d) (w 0x643a54af98052 0x104257dc013003a 0x89455e4afd8856 0x2bfe2cd8666957b))) (q (q (w 0x11ec580c5510809 0x1834334863c9607 0x27da583c5f3160b 0x19424fbc34b0f9e) (w 0x5b457a4b0986be 0x29de4148a7695eb 0x1402585c4230905 0x193a280c5610aca)) (q (w 0x160c4604b0d8c12 0x2c462f98355161f 0x2c4e05084730171 0xefa58ac1a30601) (w 0xe240ab8a510532 0x1d3c2cb4b178cda 0x22c2c182449633 0x1dc517874a848b)))) (q (q (q (w 0x4c3a54a2f88f6 0x2c76197894a9637 0x1892517c155145d 0x166c29a4b1f8c06) (w 0xc9c5794b218aa2 0x9cc13c86dc95e7 0x2c961b483aa9647 0x2c9e2cf81c70a69)) (q (w 0x2c42594c357160d 0xa645284b2b8cd2 0x19b42fd83831566 0x4c00c87589567) (w 0xeea596c859003a 0x55454a4b2f8702 0xdde37b8376952b 0xeaa598c3231261))) (q (q (w 0xd841d34b3386ca 0x17a43334b35864e 0x2c444868660966f 0x1aa2588c60d0cd2) (w 0x12f441b4b3995c2 0x18443204b3b897e 0x250e4a182ec967b 0xa64146837d1485)) (q (w 0x13b42824a438cda 0x2d060d581e0967f 0x18825a1c74d0b2d 0x11342934b45884e) (w 0x6ac2768543021a 0x15442cd8434968f 0x19b42cd8a431693 0x14cc133821c9697))))) (q (q (q (q (w 0x160c2f486110a72 0x20da5a6c63f0c7a 0x8625a7c46f08ea 0x184431d4b518632) (w 0x2d561b3888c96a7 0x18ea5abc59f0a75 0x2d6610e894d0b06 0x1c5a5adc01915e9)) (q (w 0x2cca5aec4cf0992 0x17444994b5f84e6 0x2d8e2c7865296c3 0x29ea5b2c2af05d5) (w 0x2c6a53dc881003a 0x139258dc8650032 0x11ac2744b67896a 0x8725b4c4b308d7))) (q (q (w 0x22025b5c299051a 0xb5a5b6c56f0cba 0x2db25b7c17102da 0x2dac1dd4b6d8ad6) (w 0x2dce25a881896e3 0x2dd63bf834916dd 0x250a5bbc6030c41 0x99c0e5494386ce)) (q (w 0x24ca5bcc5390a66 0x13ca5bdc16702d2 0x284416c44f38ada 0x2df60d581de9423) (w 0x18043264b7f82ea 0x2e0e04681369703 0x2e25c2c5a30cbd 0x197a5c3c28f013e)))) (q (q (q (w 0x284a5c4c5a3072e 0x8645b84a138722 0x284457b82d696e3 0x2bde2f085e70c76) (w 0x120a5c5c32f0759 0x2b1c1d54b8d89f6 0x2b2e56584e6971f 0x1d025c8c04d07cd)) (q (w 0x2e4e2bb83d50e0e 0x2e56242822f0056 0x2e5e1b281af05d5 0x2b2c22484450a45) (w 0x166c2a885329597 0x27b62a989ec9733 0x173c333858f0a49 0x188a5cdc6250bfe))) (q (q (w 0xd2c16c4b9d865a 0x2e860388748973f 0x270a16fc5f305bd 0x15ec31c4ba38bf6) (w 0x29141de4ba58be2 0x28ee07f83811476 0x1ebe1c185fb0f5d 0x290a5d3c5fd1455)) (q (w 0x1732521c5f90b36 0x19ac3d74ba98afa 0x2eae33589c28f5f 0x1d2251dc66f1475) (w 0xdf41de4bad8572 0x19b44734baf93f6 0x2ece33683bc9763 0x10125daca250a1d)))))) (q (q (q (q (q (w 0x1bfc1ea4bb788ce 0x19b43314bb98ce6 0x2ef644b86669777 0x2efe13285fd0399) (w 0xef25e0c08b0179 0x17ac5de4bc38cde 0x2f161a683b8977b 0x2f1e2bf81990a15)) (q (w 0x4225e4c4f10a15 0x19025e5c0e700ea 0x292c50b4bcd8af6 0x732525c1c70b52) (w 0x98419e4bcf80b2 0x55c1c483bd0cc6 0x96c0e64bd19306 0x3b60768a3097a7))) (q (q (w 0x2f561978abd0759 0xbaa5ebc4950909 0xbba5ecc16702d2 0x168c3314bdb8356) (w 0x198c136814897bb 0x2f7e104872e84db 0x14ca57fc5f915fd 0x17e42d38be187d6)) (q (w 0x288e2fc8a2297c7 0x17525f2c3091521 0x79c29a4be78552 0x286e2f88a1a97d3) (w 0xc5e18b8349023d 0x24aa5f5c3510c7d 0xa7c4734bed853e 0x18f25f8c66d17df)))) (q (q (q (w 0x2fce33585f106a2 0x2fd62d084d90cc5 0x2e225fbc5ff0ba9 0xd9c1d24bf98c1a) (w 0x2ff60ad83bc97f7 0x2ffe0ac807f0211 0x251a600c27f0755 0x13345aa49478356)) (q (w 0x300e1c283b896ab 0x198c54d85b1077d 0x30160c982da9537 0x7ec0fb8289039d) (w 0x30263088b6a980f 0x143a5a9c57b16a5 0xd9c1764c0b89e2 0x303e19682c8981b))) (q (q (w 0x304623c808d0179 0x304e30683571435 0x171260ac46f0b95 0x2fe260bc5cd08ae) (w 0x16942e24bf98cd2 0x306e25a84829833 0xeb260ec35f0749 0x15fc2864c1f829e)) (q (w 0x15ec33486389843 0x1662611c5f10c1a 0x17ec4dc4c2584a6 0x30a61c182f6984f) (w 0xbda615c1c105f9 0x17b417e4c1d983a 0x2ab62fd8aac985b 0xb6a617c4ab0c81))))) (q (q (q (q (w 0x30ce15a8c318bea 0xb6a61ac3ff0211 0x30de2fa819301c6 0x6da61cc30f0749) (w 0x8ec0ce4c3b8d9a 0x30fe2bf850a987b 0x1d42620c1931865 0x212c00c8013003a)) (q (w 0x29861c78a609887 0xa3c10e89811356 0x3ac3a84c458536 0x39c3a84c4781c6) (w 0x3044a54c4981c2 0xbac5cb82ef06c2 0x64c15b82d69897 0x313e1f0893a989b))) (q (q (w 0x1712142c28511a1 0x18fc4af859f0512 0x6f414481f891a3 0x314e2fe82f898a3) (w 0x14ca01ec03d07b9 0x12542084c558bf2 0x17f44b34c57885e 0x166c2fc853a92cf)) (q (w 0xdac1b686a898b3 0xfe01f819c98b7 0x7da62ec3570f0d 0xb4c62fc1fb04b6) (w 0x257c59e4c61929a 0x3643424b3d843a 0x24345d14c6381ae 0x3196189821c9747)))) (q (q (q (w 0x319e31e86390482 0x2744634c0ff05ed 0xdc01881f098d7 0x20ce41982ca8063) (w 0x422636c3310c49 0x11143914c6f8102 0x12342708603084e 0x31c625a86250c52)) (q (w 0xaa4156802d0cf1 0x19e624082cb059e 0x1b040798a79030d 0x31ce36e86d90d02) (w 0x318c63ac4990e61 0x147c2ea82cb091e 0x31e6115862898ef 0x1a0420886dd0972))) (q (q (w 0xb2406c80d718c6 0x12642258c770596 0x123c248851f0baa 0xcac1968bde98ef) (w 0x147c2ea849918ee 0xb225efc48f0922 0x124263bc33118f2 0x31e607982ef009a)) (q (w 0x303a63dc44507d1 0x182a607c16502d2 0x13342474c7d8e2e 0x303e60787a098ff) (w 0x1cb2640c1530ef9 0x20fe0378079107e 0x15043ce8c410f71 0x32c3964c838a8a))))))) (q (q (q (q (q (q (w 0x3ac5184c8585b2 0x321e1c087a89463 0x1752644c5bd0a19 0x5a40b58c8b8c02) (w 0x323e4d88a3c991b 0x19c2cc87350d11 0x1494293827f089a 0x1ef439aca6303c2)) (q (w 0x2400281670aa2 0x14fc101816b02ca 0x15743ce4c91991a 0x28446424c919922) (w 0x324e1a4877c990b 0x73264acc910f52 0x19b450b867d0a5a 0x16464a8c850bb2))) (q (q (w 0x1ea452082b5142e 0x321664687d11922 0x7ac4d4866d0775 0xe0c50b8c850372) (w 0x32343e88c910f52 0x321615a87c302c6 0x19c2bc87370d15 0x1ee454385050856)) (q (w 0x298c0f0827f0aae 0x594004800502ce 0x1e7464281ff02d6 0x1df20ffc53f0aba) (w 0x32363d487378c86 0x1f342f982b503fe 0x3ec39641ff990a 0xe2c2c64c858202)))) (q (q (q (w 0x1bc17b81f903ee 0x38c075872d037e 0x2412648c1ff0f86 0x424202814d08ce) (w 0x149c1e683df010a 0x5ac0b281670a0a 0x1ed42fd87d103fe 0x1ee42fe87bd1906)) (q (w 0x24163e48c911882 0x241464280eb132d 0x3192482c2b50bae 0x1e416a81fb0466) (w 0x265e3e181630322 0xd6c119808503f5 0x17cc4d489ab0626 0x1f0c0b182db05aa))) (q (q (w 0x3fc17f8a3503fe 0x34a1adc905056a 0xc744b28c418bba 0x1cb41ad818b043a) (w 0x7fc3e18163132e 0xbf40df82ff146a 0xc7648282b501fe 0xd6e07180eb0e59)) (q (w 0x3fc17e81bf063a 0xbda18ec2b5120a 0xb62482c1b90722 0x265e15a85d71926) (w 0x9fc2c78a0d0ec1 0x1ea4531852504e2 0x1e740b58167132e 0x17f43de8c83063a))))) (q (q (q (q (w 0xdc5134a0d8f92 0x11ec0af80b70b8e 0x9fc03087610212 0x265c3d48a6303c2) (w 0x99c132825b05ea 0x1e740ff816502ce 0x175c16d820b063a 0x17f43de8c83056a)) (q (w 0x123a05bca0d0f92 0x28d217ac667098a 0x284a05bc0b701fe 0x283615a89978bfa) (w 0x149c03083df00bd 0x1cb417b826903c2 0x59c07180eb190a 0x151405b816b02ca))) (q (q (w 0x1e743e48a0d0f7a 0x7141ad472d863a 0x1f4205bc0b70e5a 0x322c3e841c58c02) (w 0x1cb60b581690b36 0x28360b5816917ed 0x180426289b90fa1 0xf7c50685d5091a)) (q (w 0x5ac0b4872d0a66 0x15143de84f10bfa 0x1e742a387b90f6a 0x1cb63e481ff063a) (w 0x18444dccc2f0905 0x6641e6821d0f62 0x25342bd850b0a12 0x1f0c0b1872d0f9a)))) (q (q (q (w 0x13c40ff85f5016e 0x15143de85470f72 0x2de3e4831d0f3a 0x1df2396c0e90ef9) (w 0x9fc6434a0d82be 0x1cb40848a0d0ec2 0x7840308a6305fe 0x1e7405b816502ce)) (q (w 0xad439b4a0d863a 0x1ee239bca0d0bae 0x15c456486710af6 0x1d8423d85cb0b8e) (w 0x163c39b87a904fe 0x17ec2fe87bd0a4a 0x9c40ff816b141a 0x2dc0b2816714c6))) (q (q (w 0x2de07f831d0f3a 0x1e920ffc5811181 0xbba18ec0b716f6 0x318239bc16902ce) (w 0x142c5128a21010a 0x17cc3e181630af6 0x2472506c7b90326 0x17e44e14a138332)) (q (w 0x1a440334a278b36 0x59c2a2873494c7 0x5ac0b28009000a 0x53c3b040098406) (w 0x1cd6233847b09ce 0x170c2b8857b150d 0x163c245855d0e6a 0x5ac0b385250a4e)))))) (q (q (q (q (q (w 0x14fc2a08a0c8e6b 0x1ed4004879d0e6a 0x2dc3d287c905de 0x2dc239ac16902ce) (w 0xd2c1dd8a1b053e 0x28362f987c302c6 0xd7c50687350f51 0x1e945ec87d10c1a)) (q (w 0xd7c5ec4735816e 0x1cd43de8a2716e3 0x1cd605b87a50fa2 0x58c5068c090775) (w 0x1ea45b8834b0f86 0x1cd405b87a516f6 0x28360c581f28e6b 0x1cd218ec31d0fa1))) (q (q (w 0x19a418e4b718cde 0xc7639a8b710f52 0x175239ac5450f79 0x19325b8c16b02d2) (w 0x30be3008c09899a 0x1ec4630c4b50909 0x2fdc3334c8381aa 0x2fde0b58169098a)) (q (w 0x1f3427284b50f61 0x14ac3de4c85863a 0x122c5fb858f0b36 0x59c177816b190a) (w 0xd7c5bd87d102d2 0x14ae05b87a517b2 0x1df43b080e918dd 0x3bc295814d029e)))) (q (q (q (w 0x1e940b3816905de 0x243de452b816e 0x2dec3e8852b0bf2 0x2605b87a50f92) (w 0x3bc0428c810211 0x1e740b3816905de 0x320c05b87a50012 0x1982004c31d0f9a)) (q (w 0x243da452b8bf2 0x1d861ad883e8013 0x32323dac1bd16ad 0x20fe2f685db0012) (w 0x56c042835b0211 0x59c48082ef01de 0xa7c05b87a502d2 0x7121adc0090f52))) (q (q (w 0x1c45bc8b710bf2 0x56c396810907f2 0x5a40b382ef01de 0x2dc3d2831d0f9a) (w 0x154441f80090f52 0x166c4c641c586b6 0x56c601435b8cda 0x17d419d8c4c907f)) (q (w 0x17d40378760931b 0x2634142855903f6 0x1ea43e181630326 0x1cb448a47618012) (w 0x18407780090f52 0x2dc3d287371576 0x1ef43b0879d0a8a 0x26a2004c7c9038a))))) (q (q (q (q (w 0x2de5d789fb143e 0x1804301893d0b31 0x2a1c2b987c10406 0x1494226831d0f9a) (w 0x1ee42a0816b0a4e 0x1f240e287bd0012 0x248a004cb7102ce 0x1bc08441c58706)) (q (w 0x24607431d8202 0x1cde2d08c148e5b 0xa7c52187350f39 0x149452187bc8e6b) (w 0xf542038599153a 0x1bcc37b87010e7e 0x1f441b984830a06 0xc8c30f861d0efa))) (q (q (w 0x1cb416486010f52 0x58c0b4816716e2 0x5ac0b280050f86 0x243d082070406) (w 0x1cd454e40058f62 0x18043d483230fa2 0x1df45b8872d0592 0x5943e1816302d2)) (q (w 0x2f6400280090f42 0x2ecc3e840058f92 0x5845b886010702 0xb243d483230efa) (w 0x1e840b281690e5a 0x1600287a50012 0x27520b1c4ab137d 0x214084416b810a)))) (q (q (q (w 0x1e9417780ef0407 0x5ae0b4816702d6 0x9c41ce83b90f51 0x3bc084806103ba) (w 0x59c5ec82ef06be 0x81e191816502d2 0x15ec27883ff0a11 0x15143dc87bd0be2)) (q (w 0x1840f0853f0a8e 0x1e944ea816502ce 0x5ac3ce82c9040e 0x143e6816502d2) (w 0x163e480090f42 0x10ec1ee85f11799 0x120c25581370072 0x5a41664167879a))) (q (q (w 0x35400487a102ca 0x163be8153000a 0xcd41ea87050dd9 0x5962d18a448013) (w 0x24ea0b4c6070ba9 0xaec50a416b888a 0xffe23384e6840f 0x240a396c3231221)) (q (w 0x10dc01e473586a2 0x1cfe3348a26807b 0x28fa39ac66f0e69 0x150451b47618a82) (w 0x1e762a08aec8efb 0x2d4a3d0c5f913d9 0x19a460947a58be2 0x1ec62a98c508f53))))))))) (q (q (q (q (q (q (q (q (w 0x31323dcc56118ad 0x154c3da47bd8bea 0x1f062a08ac88f6b 0x23b23e1c4b9157d) (w 0x17ec58847c98cd6 0x1f462fc8b4a8f9b 0x296a476c5d715ed 0x19b405b49118be6)) (q (w 0x24562fe8a4a816f 0x4324f6c5f316b1 0x150c59f410d8a86 0x23462a988d093f7) (w 0x14de29b85e30a75 0x1f4229dc2b9186d 0x109458547d1882a 0x24561c98914943f))) (q (q (w 0x2c2a4d3c425134d 0x151c4304a278972 0x15043b94a3f8a8a 0x5f446a4a4b8ee2) (w 0x10dc21d813294b7 0x12b425984108877 0x25862768960950f 0x258255dc01d16b5)) (q (w 0x2b144a54aed8a82 0xb2412583050182 0x257417781df059a 0x252e00281ab0552) (w 0x252c0ef82230591 0x77a4a5c1ab0552 0x8c1664af7958e 0x7844a5c2a91296)))) (q (q (q (w 0x5f427681ab0a86 0x2c4608685631617 0x78408685631295 0x252e27681ab0a86) (w 0xcca5a5c71d0ba9 0x60c1664b5381b2 0x2d660028bb896af 0x2d6e30784bd11e9)) (q (w 0x18fa5b8c0e91145 0x17ec55544398872 0xc1418382ea9557 0x92c4d1852496f7) (w 0x19ac29549a3849a 0x219457d452b8c1a 0x2ebe3358bea95f7 0x200c40c8955110d))) (q (q (w 0x1bc0df81f69767 0x2f362a387ec9773 0x5240a58153023d 0x1044258848297b3) (w 0x143428b5917d7 0x3c415882ee97ef 0x12e44ca84829807 0x18940158b1c932b)) (q (w 0x2c7600284850906 0x14339869901b5 0x304e1108188981f 0x199a60ac6bd0311) (w 0x15ac4fa4c378b52 0x31362fc853d13eb 0x314607880f3181d 0x29262bc32f0c49))))) (q (q (q (q (w 0x8fc63240a5872e 0x234c097813104d2 0x12407b4c65828a 0x1932640c2ed05d6) (w 0xfa2641c60709a2 0x134c3544c858e2a 0x1392643c00509a2 0x264a212c4e7084a)) (q (w 0x144fe4993800a 0x20d6002883493fb 0x224a52bc00514ad 0x143394893800a) (w 0x2e002800a8ce7 0x1a1233bc0050ced 0x1433d4685800a 0x1a0600286808cf7))) (q (q (w 0x1b7a36ec0050db9 0x1436c46df800a 0x19fe002867e8db3 0x82236ac0050da9) (w 0x1459c4209800a 0x1aa600286a89673 0xa0a591c0051645 0x145384283800a)) (q (w 0x2a960028aa494e3 0x2a3256dc00515b5 0x145ef4a8d800a 0x312e0028c4a97bf) (w 0x19e262dc00518b5 0x144194679800a 0x318e0028c629067 0x7e2002c00518e5)))) (q (q (q (w 0x20f2639c06f037e 0x6d2645c0e101ce 0x2042646c6810da2 0x1ca2648c80f0a82) (w 0x1a0436e47298dca 0x325613e86a89927 0x325e27384250e46 0x171a64cc42b0af1)) (q (w 0x1a2211ec23d0462 0x1a043624c9b8ce6 0x134c3294c9d830e 0x121424b8c7c993f) (w 0x13343294c7d8baa 0x328e2ea872f1943 0x32962c084750b85 0x2c8a653c6850821))) (q (q (w 0x32a61d383ad06c2 0x10e2655c57b0b99 0x183c2614437886e 0xb3221cc63b0c7e) (w 0x5945d54cad82fa 0x180c2b986a882cb 0x32be31286290c0a 0x32c60fc803503e5)) (q (w 0x32ce1218241026d 0x14dc4cdc16f1335 0xb2c0148c9c996b 0x19dc4644c9d8592) (w 0xdde10483769193 0x303a65bc1810591 0x131c38d4cb98182 0x9342cb4cbb8996)))))) (q (q (q (q (q (w 0x21040dc896e997b 0x2434333496f85ee 0x30ae2fe8c2a997f 0x33062f485ed0641) (w 0x14f2661c3811029 0xa7c3f34cc58382 0x21f2664c547198f 0x15a425584b50c7e)) (q (w 0x3336266888c9997 0x333e1af83891102 0xfd428485d70a65 0x332443285c307f6) (w 0x15b42b4856b0a7e 0x5f4286886499a3 0x68c1f981df02ea 0x15a42b585350a66))) (q (q (w 0x333c43e43f38ada 0x21641f985d70c76 0x1f9c2a885690ade 0x33441d78271053e) (w 0x27aa1f9c3b310f2 0x35446a49eb8bfa 0x257407781d50212 0x333e03082a905da)) (q (w 0x2fa2668c54d0a69 0x7be2b6856b03de 0x15ac29a805d0a65 0x334e2a88be98ada) (w 0x154429a829f0395 0xb842b682170ad6 0x14d41fb853c99ab 0x330c6698cd499af)))) (q (q (q (w 0x1c6c38783e899a7 0x3366074879499ab 0x334c2eb8cdb85b2 0x334e1f987ff075e) (w 0x337610881ef033d 0x337466fccd905a9 0x265438d871909ea 0x14542af84d10baa)) (q (w 0x18043278451001a 0x106420a8b2d111a 0x220266ec35f083a 0x212c66e8ce18712) (w 0x21f41f987ff054e 0x15bc1d785df0c76 0x334c2f385690766 0x7bc0e58cd699bb))) (q (q (w 0x337437e80eb05aa 0x334c2f382b9056a 0x85c2b583f30ffe 0x2db21f9c3af0ada) (w 0x2db624784c5099a 0x2db42eb85e71421 0x3ac08480ef165a 0x107420c84150066)) (q (w 0x15bc2f9863a9423 0x14741754cd38ad2 0x338430085d50c9e 0x205416c82a706be) (w 0xfcc4378cd911fa 0xebc1d98cd310fa 0x33760d582ea8a3b 0x67c5b681ed13b1))))) (q (q (q (q (w 0x175c2fa8cd905aa 0x284410888590a3a 0x67e1d983af0762 0x33720f6c1ab03c5) (w 0xd7c66183af8552 0x1ffc1f9886f198e 0x40437e419f833e 0x151466343b181f6)) (q (w 0x14241fd85c28767 0x155c2b685690ad6 0xfee5be881487e7 0x12d424480d511fa) (w 0xf340ba803f1096 0xedc43e85090a16 0x9c41f9866f0b7e 0x1f9c2b685690422))) (q (q (w 0x2cb21dbc8790766 0x119c25a84e1099a 0x10542b585570b86 0xfce2b4841d0832) (w 0x6ac28ec2f91029 0xfcc44049d98346 0xfce2b5856f0cbe 0x5d4163898f0a19)) (q (w 0x12d449889d903be 0xfcc33685bf1102 0x17c43ff884b10fa 0xedc2eb85df0bea) (w 0x15a413888790766 0xece43287e7033e 0x5f43ff8cd905b5 0xede13881df02ea)))) (q (q (q (w 0x179c2fd88150356 0x1f9c2a1865f0bae 0xecc2b7856b033e 0x107459643f38cda) (w 0x2eda4c7c4150832 0x6ac4b649d987be 0x1b643048a909423 0x149c2c983e50cf6)) (q (w 0x5fc0bc8c03146e 0x13b42af81ab03be 0x190c3ca4b6d8a86 0xad450285d716fb) (w 0x67c1388b6d102a 0x22043f383b30a2a 0xbe21f9c98f07e6 0x263e15a82ff179e))) (q (q (w 0x9c40ef81a318d1 0xecc0be8543033e 0xfec1f987ff0fce 0x9c41f987ff02fa) (w 0xa7c3f383b30a86 0xfce2fc865e8767 0xfee2f385d705b5 0x2c625b6c6851909)) (q (w 0x27dc6694bb78dbe 0x142a5e7c87d042e 0x5f429a88650bae 0x78c0f281a302ea) (w 0x330e2b685690ad6 0xfe285803f0a11 0x331e2b685690422 0x1f9c66782e9138d))))))) (q (q (q (q (q (q (w 0xedc1ef8859053e 0x22040ad8cc715f6 0x175c2fe85f9102a 0xb0429a88990a6e) (w 0x106420e856d1986 0xa7c3f3856b082a 0xede13883b310de 0x1bf40e580fb05f5)) (q (w 0x175c2ef83db17d2 0x5f4432850b0a1a 0xedc0d181df02ea 0x67c2b4821704e2) (w 0xecc437829f0fce 0x283c24843b78ada 0x14cc5f483df0396 0x331c2eb85df0a6a))) (q (q (w 0x21641db8cc910ca 0xb040cf8217053e 0x15b41d9886f10f2 0x35c42543b78ad6) (w 0xecc2a8886e938f 0x330e0738108941f 0x23be37e83b111dd 0x123a1dbca0f076d)) (q (w 0x17e45d54a0f81e2 0x17f407f82fe9993 0xecc437819f199f 0x123266ec3b70ffe) (w 0x3154670c4c507be 0x15ac2b785f90cce 0x272c2464ce38ada 0xf7c0e5829d13a2)))) (q (q (q (w 0x85c29a853317d2 0x15ac20c856d02b6 0x67c1d9886f19ba 0x16c02b8bd89397) (w 0x1545ec4057802a 0xc5a5ecc01500b2 0xfec16b814701c6 0x72c14e81e713a2)) (q (w 0x106410d821717b2 0xedc3ff819f083a 0x179c2eb815b19ba 0xfee1ef893a862f) (w 0x22042b583170a6e 0x67c1d9886f19c6 0x17e442c84db1396 0x107420c856b0a6a))) (q (q (w 0x67e1d9886f0ada 0x67c29889cb10b1 0x47a0cfc3b310de 0x67a18bc0e901c6) (w 0x179c5be419f87ee 0x12ac320887c87ef 0xfde2eb83f68a63 0x21f42f984c30c81)) (q (w 0x15a420e84150ade 0xedc66c87fe9397 0x4241da82d496fb 0x1f9c0ef817516fa) (w 0x72c02c80510a7e 0x14f429981a303d6 0xedc66e87ff07ee 0x9c42b682170ad6))))) (q (q (q (q (w 0x67e0cf83b310de 0x22041ef893b10b1 0x15ac2b789ba8767 0xede2468858876b) (w 0x2fa40e583b3076a 0x85c2b6856b0a6a 0x17e41d943f787be 0x55408f43b387ee)) (q (w 0x16402a81490296 0xe640e584db002a 0x14cc29b8c550bfa 0x107420c821b0ad6) (w 0x85c10882a50ada 0x21f208fc3b3033e 0x2324248414b86ae 0x47e2a8811e8767))) (q (q (w 0x133442c43f78aa6 0x17e447c86668a7b 0x9c42b7853d1102 0x14f60cf88290ad6) (w 0x23e60a782a10ee9 0x47c0cf88290a7a 0x2194461850a8a7b 0x15b42b4821b042e)) (q (w 0x15b42b589ea9187 0x14dc1ef83b69377 0xede2b583f70a7a 0x68c4f5c9b705d5) (w 0x14f44408367076e 0xfdc08f89bb102a 0x1ffa1dbc19f1052 0xe944ae832319be)))) (q (q (q (w 0x7bc29a835f0346 0x20541db85f90cce 0x15ac2b783f71376 0x67c41482710ada) (w 0x17e433341ef823e 0x15bc1af83671102 0x251444043b78ad6 0x15ac2fe8cc48a7b)) (q (w 0xfdc29b49458ada 0x315429e43f78ad6 0x20541fb81a303d6 0x20a42b6856b128a) (w 0x7bc262811f033e 0x7bc6708858823f 0x23e4414411f823e 0xfde1d581ef833e))) (q (q (w 0x20a429ec27106ce 0x22342984945833e 0xc8c0f784cd09ca 0x21642eb85690ade) (w 0x67c4148271074a 0x7bc1af8c6883df 0x336a0f7c945102a 0x170420245318646)) (q (w 0x7dc0ba8505079a 0xf7c26280850cc6 0x15042b58491091e 0xd7c08f886f09da) (w 0x7bc44088591186 0x336408449458bae 0x2f66077808516fb 0x14c41d6814d128a)))))) (q (q (q (q (q (w 0x67c41485e704e2 0x14c41d249458bae 0x179c138894517d3 0x25160cf88290bae) (w 0x126439784dd195d 0x124424785d507c2 0x33162af820909da 0x331407982e91895)) (q (w 0xb2c1b081810306 0x157c1d283ad0592 0x21bc1548b9704e2 0x33160cf8829023e) (w 0x120c01580d70cf5 0x19042558c79090a 0xc9436c887d1096 0x3314191832b065a))) (q (q (w 0x2e5c2b4855f0ade 0x20a408f886f0552 0x26e44254cdb833e 0xb24191832d10fa) (w 0x142c2848175079a 0x1ffc1548cdb10ca 0x17ec42c8815128a 0x15bc2eb81ef1102)) (q (w 0x67c414856d0ad2 0x14240b1864083df 0xcb443e884b0be2 0x15b42b4856f0646) (w 0xa9c154851c82c7 0x21f228ec1750592 0xf3442589459836 0x1474285850d0be2)))) (q (q (q (w 0x15a40b183a506be 0x20a40f782710ada 0x119c4ab451d833e 0x15ac15085c30eea) (w 0x336e0cf88290ad2 0xd9c66ecc691029 0x337e1af819f1052 0x1b6433d80d916ad)) (q (w 0x1e7407882a9172e 0x15bc63482f5102a 0x67c414855f0ad6 0xfda17ac11f10de) (w 0xfde0cf882904e2 0xcac19282f51095 0x337c440819f1052 0x219442c83f706be))) (q (q (w 0x337217ac1ef0a3a 0xd7c66f82f5198a 0x1474432885907ee 0x3e40c886fc85eb) (w 0x2ffc0fb80fd07ef 0x1e543ba80e900fe 0x20a413883ad029e 0x147617a87ff033e)) (q (w 0x230a662c2b505f1 0xec2461c8650bea 0x321a66ec2fd1116 0xd9c4628a4f0b26) (w 0x157c3008cdd102a 0x47c437819f1052 0x337e24582f0990f 0x12d458e4ce38ec2))))) (q (q (q (q (w 0x20a42af85d50562 0x21bc0d881af033e 0xf440c24b1d823e 0x187430f84830a06) (w 0x6bc36c86c1163a 0x1504276855f19c6 0xc9c197811f10de 0x123a0c2c19f1052)) (q (w 0xeac0a6818517b2 0x20a43ff81d104e2 0x13145b34185833e 0x6141af839f0cce) (w 0x67c414856b0ade 0x321c66e88151102 0xcbc19387c30f2a 0x177c2f9887d1096))) (q (q (w 0xc8c3ff819f1052 0xad44f282fc830b 0x27960ba81f68c3b 0x220433384c509cd) (w 0x15bc1af8367073e 0xb440fb4b1d8ad6 0xbb40a680ef0212 0x67c41482710756)) (q (w 0x187440a8531054e 0x2164461851d030a 0xb460f782f50ffe 0x119c3338ce10809) (w 0xd7c1b38b1d1102 0x279428283cd05a2 0x2054276856b0ade 0x150428e81850c3a)))) (q (q (q (w 0x1ffc08f886f1186 0x67c41481ef05ea 0x1cc37e42d190b2 0x14c415c82d10066) (w 0x230c28e81850646 0xbd43ff81ef10b2 0x89c117850280e7 0x1ce0398878830b)) (q (w 0x1b7a0f7c39518d1 0xbf2168c3250656 0x150c50842f581fe 0x6ac55a89328a3b) (w 0x187604084048a63 0x318c0b383570ffd 0x1e5406a8a8702aa 0x313c243848307ca))) (q (q (w 0x15bc1e6884b1276 0x11ec2e186710abe 0x15a410b8211054a 0x47c43786450ad6) (w 0x18724f2c19f00e6 0x85c10882a508f6 0x21644f2819f00e6 0x233230ec85907f6)) (q (w 0x5ec0f248cd8cee 0x284664d806693cb 0x124255ac2f101e6 0x28445ecc3e501e6) (w 0x21bc05488591806 0x2052643c025023e 0x78c64381ef83de 0x1f9c2a2827103be)))))))) (q (q (q (q (q (q (q (w 0x1874440811f10de 0x85c1088073054a 0x6ac0f74c9b833e 0x1f9c08f886f1936) (w 0x21e4039861d1102 0x7b464381de80e7 0x17ec0f7c8150356 0x85c10882a504e2)) (q (w 0x67c0e8811f10de 0x197c1ca81ee8c3b 0x8440e882a50c3a 0x9c410b856b0ade) (w 0x14fc08f886f033e 0x157403941ef80e6 0x2ffa0f7c1ef0fce 0x234a108c0e101f2))) (q (q (w 0x42409081410cb6 0x48604e80fd016a 0x7be03985bf03dd 0x188230ec6c10db1) (w 0x287232dc6030962 0x15a42b78323065a 0x20a41388be891a7 0xbf41af85d7033e)) (q (w 0x232250ec0ff05ee 0x234c60e4be981ae 0x16fc07f82f50bae 0x1cc50e87ff04e2) (w 0x205217ac19f1052 0x7bc44082f50a7a 0x27aa29ec19f1052 0x6ac1b3853119be)))) (q (q (q (w 0x30762ab8864943b 0x205429e8a1d0fcd 0x21bc039853f05ea 0x22040cf8829023e) (w 0x307217ac85903de 0x234c29ec2c902fa 0x287440a82b50ffe 0x1cc29f87e70b7e)) (q (w 0x67c414811f10de 0xa9c42c81ef1102 0x1cc2ae82f50bbe 0x1440f481cc80e7) (w 0x7ac0f3850a83d3 0x7be039856d0ad2 0xbd60f581e70a19 0x1c0a469c1750591))) (q (q (w 0x180c5ac852707c6 0xac06b842b0b9e 0x24e460d86250c52 0x1cc0d1855f065a) (w 0x20a427a811f10de 0xf8e42584b5033e 0x17d43f389410a15 0x9c42b685691186)) (q (w 0x149e27a80730346 0x21f42f881ef198d 0x155c29387ff07c6 0x17c41e6894487c7) (w 0x15143f381ef05ea 0x21bc039856907c6 0x121a0f7c84b023e 0x13b44258505058e))))) (q (q (q (q (w 0x21bc0f788650a82 0x332c66d42f5823e 0xf34202884b0b82 0x7a419182f507c7) (w 0x21943b083df042e 0x1cc0d1811f10de 0x23e41d642f583de 0x67c414827105ea)) (q (w 0x9c44b687e703d6 0x21942a080730346 0xbd608f886f03de 0x10410180590df9) (w 0x1e54058821101d2 0x10140a6814f0eea 0x20a43b083df03ce 0x21bc0f78865033e))) (q (q (w 0x1cc0f481eb0346 0x149e1e68217023e 0xf7c10b81e907c5 0x21bc0f788650ec2) (w 0x1cc0f581a3023e 0xb5406a884b090e 0x1cc0f382f50ffe 0x1e5460d814a83d7)) (q (w 0x7ac19183ad0a4e 0x67c414884b04e2 0x2df20a5c2f50ffe 0x47c03981e9029a) (w 0x192c27241e9842e 0x1b7c3a78a870b32 0xeb41d58257060a 0x77c02c817903d2)))) (q (q (q (w 0x1ffc0a587e7039a 0x9c42af821705ea 0x1d8451b844d1096 0x21940cf88290a82) (w 0x68c08f886f03de 0x188a039c87900e6 0xd9c329411f8c02 0x67e25789fc8297)) (q (w 0x1e520f4c17d0591 0x133427041eb8692 0xbd615582c883df 0xf8e26785910c99) (w 0x1cf2293c79d0d01 0x9e40f2456d8cfe 0xf44282464b82f2 0xf943b048c382fe))) (q (q (w 0x19dc37148f9835a 0x250612986de8dc7 0x251636c81a90cf5 0x25fa5bec3230c7d) (w 0x22042fd856b0ade 0x22042fd83b492ff 0xc3408743b5899a 0x6d436a86ca861b)) (q (w 0xda41b186dc990f 0x331e4e881489937 0x1242665c93d1979 0x9433d479d8f3a) (w 0x300c0ef81e301e6 0x32f412982f119b7 0x1c6c36d87470b2e 0x1bc0534cdd8abe)))))) (q (q (q (q (q (w 0x106410b8bff0212 0x10744b18145062e 0xc5e10b821b0732 0x104266fc5fd0601) (w 0x15742e24ce1889a 0x100c467879499cb 0x53c3ba48cf81fe 0x339e233847b09ce)) (q (w 0x15ac67388cf0b8d 0x220426680730ad2 0x33a667385c8919f 0x8404e81110df9) (w 0x258c0a287950eea 0x1d1c0a6814f0cee 0x113466e8597084a 0x194c48981a51276))) (q (q (w 0x3bc07980f113d6 0xe6450e894306ce 0x85c1cd88cf102a 0x107420c84db0436) (w 0x33763f38881099a 0x1cc44681eb14bd 0x21f43378bce83d7 0x3374414815b03d6)) (q (w 0x171a5e7c881099a 0x32543ba4cdd99ce 0x56422684250756 0xc5c129893b029a) (w 0x3bc4f586531226 0x233c40a894306ce 0x136c2af839b15c2 0x2204266841d0832)))) (q (q (q (w 0x5345b34317979e 0x7ae26681eb119f 0x58464ac0e90405 0x3bc0f589f71396) (w 0xc5c414884b091e 0x22042668217179e 0xab40158a1083d7 0xe8416482cf03ca)) (q (w 0x2a7a18bc14f073e 0x272e195884b14d6 0x272c1d6827915b5 0x2b841b483171596) (w 0x1f0421588f909da 0x155c4328aed02fa 0x339c2e3855110de 0x15a42b58073099a))) (q (q (w 0xcac54f431790f2 0x26dc48988890592 0x2bb43e0842b062e 0x155c437886502fa) (w 0x15ac67385c70aa2 0x133443c80730ad2 0x7ac3ff88810c32 0x19c467443178fce)) (q (w 0x1cc2b4856b062e 0xc5e1cd8881099a 0x15a42b5855d19b9 0xc5c26689cb80e6) (w 0x2f2c45243179102 0x7342fe82fb11de 0x51417b8c6b00aa 0x85c1c080ff0292))))) (q (q (q (q (w 0x22960ad841d0832 0x5f40bb89c70009 0x157c49682c90052 0x6ac60148ef8552) (w 0x2f2e4378005138f 0x2f3e1b6836b11dd 0x29c4e880570a6d 0x15ac2a885c708f6)) (q (w 0x107420c821b042e 0x212a02bc0730ad2 0x1a040bd88d516a6 0x86e0d58bd91806) (w 0x15c22686750291 0x136c10d886f0b2e 0x30bc266841d0832 0x1b9c36f874f0dba))) (q (q (w 0x19bc43e83310cfe 0x56c0398323077e 0x2f3c18b882906be 0xdb42af81eb0ffe) (w 0x14da02bc88106d6 0x24ec43783df0aa2 0x15c4ae83af0346 0x136c2b588a5102a)) (q (w 0x1ffc440841d0832 0x1f9c18b882903d6 0x24c425a884a80af 0xf04191866f10fa) (w 0x56c1c080730772 0xd7c0778cc68437 0x171c4ae82ef08f6 0x214494855d0346)))) (q (q (q (w 0x1cc2b484190ad6 0x86c40a82a902b6 0x220420e841909b6 0x20a402b81eb0ffe) (w 0xac4644057862e 0xb2416782ad091e 0x219447c817d15da 0x171c2a8855710de)) (q (w 0x1cc2b4856b19ce 0xcb443c83b505c2 0x25fc3f3866910fa 0x15c4aa87ff0c8a) (w 0xed441489cb1052 0x86e03c8cc283d7 0x19144bf866d03d5 0x2dfc43741eb80ae))) (q (q (w 0xc5e2f385f905ba 0x19a466983570f29 0xc5a20cc7ff00ae 0x7ac40a80570bae) (w 0x15ac6738ac2862f 0x212a26dc0730ad2 0x157c0a7867598e2 0x22945b3884a914b)) (q (w 0x941158c92914b 0x13740f681df0c52 0xd941b0855f0742 0x13141db886f0356) (w 0x13a4213862892ff 0x25fc6548717096e 0x21bc0d58bd91806 0x131426584c7076e))))))) (q (q (q (q (q (q (w 0x7ac40a855f114a 0x9fc2af8674914b 0x19d63f388a5074a 0x74c0ec802f0d01) (w 0x31e40788c1b01be 0x10ac218869f05d6 0x2c8c35485d11136 0x137456086250c52)) (q (w 0x21f42af84cb098e 0xe9413982790832 0x19d40f58815074e 0x1f9c20c887d114a) (w 0x1dd404080ba805f 0x1aa40988469027a 0x139421284ab095e 0x2c743338467098a))) (q (q (w 0xd941ce839f062e 0x157c2b5856f06be 0x7ac40a805700e6 0xcbc193832319b2) (w 0x2ad206fc79502a6 0x7b460181df004a 0xe8c26d886f0356 0x37c0f58815029e)) (q (w 0x111424641d98fce 0x109413984af0d52 0x7641d584e709ca 0x37c19783270abe) (w 0x4ec05d41d98fce 0x1304098808108f6 0x54c039841d082a 0x15a42b58aea882b)))) (q (q (q (w 0x1054333441d80e6 0x53c1d18775062e 0x336402b856b0ade 0x13143f387950646) (w 0x171a18bc87d03b2 0x13a423389a7183a 0xeac13986a9096e 0x76426584c7062e)) (q (w 0xbc193832f01be 0x1cc2b4855f0ad6 0x1f9c20c887d0ffe 0x15ac3348ce4805f) (w 0x73a06fc0730ad2 0x6440fd81f10aa6 0x8440ecc0fd0dfa 0x1e543ba807f17fe))) (q (q (w 0xc5e0398217029e 0x1fc5ff80f903b1 0x11aa0ecc073042e 0xd843544217896e) (w 0xeb41d3824b04fa 0x9f60f588150abe 0xcbc36f82771665 0x85c208827d064e)) (q (w 0x1dd44e584cb098e 0x21f466c831703b2 0x157c414802f01be 0x1ffc0f5881500ae) (w 0x37e0398bb0805f 0x23ba017c057005e 0x20541d2836106ca 0x19ea0ecc02f03d6))))) (q (q (q (q (w 0x300c247827781e6 0xc5e1b086d884fb 0x9cc0e9827d12ba 0xb240ec817b02ee) (w 0x7ac40a82a90abe 0x10042e441d9805e 0xcb443e86690b8a 0x15a42b5882903b2)) (q (w 0x15c01787e700e6 0x1714191853c83b3 0x15ac0ad866d1506 0x1f9c15480730ad2) (w 0x15c0f58815005e 0xd941db8bca84fb 0x2572200c55f06c2 0x10661d2841583a6))) (q (q (w 0x5ec0be81770802 0x18ea200c2a90592 0x21f4334865d0bae 0x1004218c323065a) (w 0x9f441481d9098a 0x15a42b5856f0fce 0xbc0f5881500ae 0x20a213ec9cb03b3)) (q (w 0x37e02b827d01be 0x12dc3608caf030d 0x9f62af86a90db2 0x88463b84dd0759) (w 0x198c334887d04fa 0x15ac1af836106ca 0xa0213ec4c50552 0x53c07980f10dc6)))) (q (q (q (w 0x257417682490442 0xa413e83a5074e 0xaa402b82cb0592 0x74401781eb102a) (w 0x37c26384cb03b2 0x15bc41484311052 0xbc02b85690ad6 0x1492017c0df098a)) (q (w 0x2eea0ecc24f04ae 0x37c262802f0712 0xb22017c56b00ae 0xe9402bc95d03a6) (w 0x2c35340df8552 0xaf44e741eb9902 0xa062ac81a084fb 0x142a200c14f1801))) (q (q (w 0x68c4ae44318be2 0xbc42c446b86be 0xed41db8814805f 0x9fc1d58ce7098a) (w 0x10743ba8859029e 0x1f9c2a2886f0b8e 0x14fc03985690ad6 0x21621dbc879005e)) (q (w 0x1dd40a784e7076a 0x15ac2e3846708f6 0xbc29f80730ad2 0x13f40b18864876b) (w 0x1ffc15488d50596 0x14fc06a80e9090e 0x20540a98203005e 0x19ea0b1c3b7076a)))))) (q (q (q (q (q (w 0x58c3ca43b581b2 0x220425a81ee82c7 0x119c337866d10fa 0x15a42b585c70b8a) (w 0x1076017853f00e6 0x216226dc17511a9 0x58e0b18829083a 0xede1db841d1051)) (q (w 0x7e40fd805907ed 0x58c017853f00e6 0x150443243f7876e 0x26ec1d8886f032a) (w 0xec6017853f10f2 0x1ffc1d889c51029 0x7e40fd81a307ee 0x3bc017853f00e6))) (q (q (w 0xedc04283b702c6 0x78a017c84b10b2 0x1ce1f48047009a 0x12340b1c04b1971) (w 0x30424843b1891e 0x1a8438780db00e6 0x7921dbc4110e36 0xc821fbc02302fe)) (q (w 0xb40f2441d8716 0x157e1f284908a7b 0x10441ea84950905 0x11424845698e12) (w 0x6b60d683e503c6 0x1c0c3838c9b193d 0xc1c1d2456b87aa 0x120a159c2b30616)))) (q (q (q (w 0x1662183c3cf15ce 0x74c51b8761089a 0x1d0c3a78aa30f82 0xf545f5456f958e) (w 0x5e44fe465d8e12 0x2e0233aca3703be 0x134c24686e3889a 0x1dd61f2879c8dfb)) (q (w 0x2ec22e809d07dd 0x17e44a443ef880a 0xe5439f445d8b36 0x1e762588b1e8f2b) (w 0x139422284ad0e35 0x1f9e273848d084a 0x10423ffca1f09d1 0x20a65438815957e))) (q (q (w 0x158c653484b8d0a 0x21660d5810d1806 0x1e1a432c34b18b9 0x21be3cd87851482) (w 0xbfa43ccb07105d 0x206441685fd0702 0x9240db487d90e6 0x228a440c1e103ca)) (q (w 0x285c17c879b0692 0x23be02681e0914b 0x14aa4bfc6f306e5 0x17fc326452b8712) (w 0x1ea440d49a78c82 0x188a4ddc80f0f0a 0x7f40db49cb8c0a 0x2204609818903c6))))) (q (q (q (q (w 0x287e2f08538939f 0x2e941ab860d0f35 0x182c2ea4ab591ae 0x1f343d4877e9587) (w 0x22d440d4ac7805e 0x304c0f14ae79032 0x19ac54d4aeb83c2 0x21a40ab83890be6)) (q (w 0x2a6e566878f10d6 0x2d6258ec25706e5 0x22ec4024b1f804e 0x17f42fd88749667) (w 0x2e744134b5385fa 0x1bb25bfc5610ace 0x88c104c3350412 0x2ec611785788ddb))) (q (q (w 0xd345284bbb859e 0x26542084bcb962e 0x2f3e26884d30c02 0x2fae1958181059d) (w 0x1944329849719c1 0x30763408c019936 0x95c20886fb06dd 0xfa43898b4298bb)) (q (w 0x31ae0bc81de9687 0x1b446008b23036e 0x15bc1594c0195c2 0x175406386810d0a) (w 0xcdc1d242b389da 0x6dc10281fd049e 0x2204033827f03be 0x1ba4369869109f2)))) (q (q (q (w 0x31c38687150baa 0x12c1598b6d07d2 0x16a41cb89c28567 0x74c51b43378bf2) (w 0x329e55085990f82 0xad45a9816f1479 0x2922657c785005e 0x2e92663c0e90692)) (q (w 0x3a44844cd38c1a 0x337635280f499b3 0x1c82670c68301e9 0x153c62c4ce58e26) (w 0x3a415a8c8e99cf 0x20bc43788070bea 0xbc3f887ab1046 0x6ac4a78b58991f))) (q (q (w 0x1b1c4e7494f963e 0xf5437f87090d92 0x1b1438383d48d8f 0x30763428c1c939f) (w 0x20b43c38cd9100d 0x139c1d08c9e99d3 0x9cc3548445089a 0x69c3544ceb95c2)) (w 0x30ec36c4ced87c2 0x113464f83691877 0x33ac0f18ced19aa 0x33be6748ae10c96)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689138473143709463432919091658756),(4,2515266401832800720248480370884612),(5,220453289377796),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,85771705958532),(23,235),(24,792726454290980997),(25,103366240837765),(30,125359158239381),(31,604186074354943536044875022504),(43,18740564061042717273497641),(57,98531291680769657035685929),(59,7674638256169058181253),(76,887303695062114436),(82,9408839390520346411162),(89,53199119357155448965939336),(91,9408893426019696132256),(98,155037179535383),(111,2398355985748178935849),(118,1031423832416821381),(134,495452590638030889),(140,9224371956933029240979),(143,69827377856572),(144,636378256888252090832984801415),(154,7564052382712138514580),(165,572017632124346423),(174,1026926828717899792),(177,319784162389303300),(178,631425893670486598187381924002),(179,626473225010992263165352509525),(180,69825565777970),(181,69824827498575),(194,468429893160902701),(195,10773348923201055662084),(196,10773348927599370608644),(206,810742502202318980),(207,314474553005990653243618181164),(208,1026919682631049348),(214,3837386685925183266823),(217,10846928735012546469894),(218,10847144907794660253702),(219,10847144912193109417990),(226,9445881489759424290976),(229,819750800968704134),(230,1035923583082487942),(231,1035927981531652230),(236,468430992672546863),(244,454896551270432809),(245,25994192765705135744663556),(246,3837386668332997222408),(247,69825163092048),(255,9445881522748867059900),(257,92919471194260),(259,9224227824150620070045),(260,37480611406061045989883948),(264,92919269843089),(267,68724644380689),(268,9003038032051945513128),(269,761196308493156485),(286,1071984268623061157),(290,76471494859125663271723153),(296,30239925592079),(310,77380661294717441678770326),(315,14647106637931078631428),(318,7748456756011550802067),(320,8596993480850920480900),(321,32038895664264827462058000),(322,8633945523490613698722),(331,8633945523490613641361),(345,6328078758360335730966293676055739398369357128508670822506500),(360,15089914069593136472110),(362,103366241058964),(367,77380587377131808972079252),(378,32989308690468),(379,104465886920854),(383,1107989974220185750),(387,468429893161099341),(390,155037179830299),(395,119687567144360528807575596),(398,824251651279978631),(411,1153061709319823535),(414,8633945525139679756445),(429,5172638441441696566927977390407852),(430,1135011022027219100),(440,1432213955031851062),(442,106115690905654),(443,38085074311363111413989420),(446,9408893426020367302818),(450,1053948428495978658),(454,9408893446910551335048),(471,463904850171043881),(472,423386197218467844),(473,3210048750487399874564),(474,14647097629632178044934),(475,1182081069936244715449343555426715923443261444),(482,887298196832829572),(483,896305396087570564),(484,14631461010),(485,124804368744580),(494,125358017388676),(497,69827176489039),(503,574473699137772625688639185032),(505,9445881521099197178046),(507,3837377657284981858309),(509,13355704407),(511,14026522656),(512,35738288988177),(520,1837526928123871308),(521,923326993851793540),(522,2287643992259836583973),(523,932334193106534532),(524,19647332235249081842475045),(525,986377388634980484),(526,9224218816401341038746),(527,119860593524899),(530,6308864032),(536,9335115478367811158180),(538,1153052362061488304),(539,1153060606586691772),(540,77380587606845629356540060),(541,7564052382712339865754),(558,1153061709319823582),(565,105014568083509),(575,1135037413527748780),(591,74357940935342691024781490),(594,139652943691931),(618,38085074455495893823635532),(621,90713400713236),(631,213861857525859),(633,15436906723),(640,58830852235332),(646,1062977070777794724),(648,604183958513249628683049336892),(649,172881056695165467609009314812748277792772),(654,3800484172986658979881),(659,122408203811973330150506500),(661,1148557008704356545),(662,633902378359536635932738773170),(664,38387232159441056772317225),(667,1071984270166769830),(669,125906229469331),(670,3837233542096905895941),(687,56630687481863),(692,1010191112280866795431804895236),(693,172881721430961815231621886025296653942788),(694,1643872141999194156),(695,67793183675686473214771921759121055785),(699,1639370194458083372),(700,1639378441399271468),(710,1053947328648847525),(714,1648386740300070990),(715,1648378493358686254),(716,1648386740299874350),(773,14905536733288342437946),(782,1319612968828518444),(799,1153060608667254972),(801,1098984424098644125),(805,3837377666631099293704),(813,68726725238869),(814,1010196854899893411803036221444),(817,1153061708313116862),(818,125355601207437),(825,213856219611140),(826,21103604058730496046561872340423352358),(827,216055242866692),(828,28110661563314022130049030),(829,218254266122244),(830,1153027620096827559),(831,1751958533056086060),(832,222652312633348),(833,3318039),(834,224851335888900),(835,81919790981188),(838,3252489),(839,3318025),(840,3350793),(845,3252501),(847,3318037),(848,3350805),(850,3252503),(852,32039854985043497118449708),(853,3350807),(854,3186971),(856,3318043),(857,3350811),(861,3318049),(863,3219749),(864,3252517),(865,3285285),(867,141574414324485806585244651350178989654020),(868,3186983),(870,3252519),(871,3285287),(873,3350823),(874,1769972931565568044),(875,1751958535203831884),(876,1783483730447679532),(877,1769972933713313868),(878,1819512527466643500),(879,1842030525603495980),(880,3984965149810598518789),(881,572025878461669447),(882,1806001730732277836),(884,3219773),(886,37480611406061045989908526),(888,3350845),(893,3350847),(894,69827377684559),(896,3219781),(897,32040223973969267557703684),(898,3285317),(899,3318085),(901,3187015),(903,3252551),(904,3285319),(905,3318087),(907,1824016129241759820),(908,218259904036963),(909,1783483732595425356),(910,224307217989731),(911,216060880781411),(912,222108194734179),(913,3911115112128344326160),(914,3318097),(916,1571814550109012044),(917,936835043887792261),(918,1153060600143388733),(919,14757962780698666025018),(920,15053110685878018850874),(921,14499708363666732302394),(922,139101979811997),(923,1153061707910340784),(927,140204712976574),(930,80273342496875),(932,756685010740740136),(933,1026900988382969956),(936,80273342496852),(937,864771401797632064),(938,1134987379439861884),(939,1143994578694602878),(940,80273342496854),(941,819735405523927094),(942,1035908187637710950),(944,544992186539229222),(945,657604719426961424),(949,5192923326925279062997258722361504),(954,544992186539368455),(958,544996034964398118),(964,810728206269186100),(970,140204712976567),(974,68725584339004),(976,1148544913740587177),(978,1153060608197230779),(980,1148557008569802909),(982,8634116662475879710870),(983,77078356106882334879662240),(984,127005338443912),(986,1108012515215138985),(988,1837528577726980174),(990,1031427681311695017),(992,544994935452770340),(993,68726255427661),(995,631425893227742222419611631776),(996,631425893227580086235621040293),(998,77078356106898277798420642),(1000,1148544912331382946),(1005,42540468506035234244706733728592011414),(1011,14610298739621351825440),(1017,3984965149811403989012),(1023,50583239761952),(1028,864791743903596608),(1034,123314344765349948184764494),(1038,3984965149812410720297),(1044,15053020601238873088078),(1048,3837377668281373466665),(1049,262461424171356899302904479748),(1050,262461424171356899304313880582),(1051,119860593524856),(1052,100615448461432),(1053,8560329705973257527465),(1054,80273342496888),(1055,8633945524590058242210),(1056,77077654900915705845399702),(1061,262473817026242669783482941444),(1068,17115859191956264768328781549573029892),(1074,139100905971776),(1079,6678423998696555806774),(1084,76472675522812222198759488),(1086,76169005032684441536299062),(1088,727940178934492589958258294790),(1092,6912925775),(1093,846776247090651269),(1094,69827377741886),(1095,6383316631413488566420),(1096,8523332619641111781512),(1097,2109620692289712716710386317246500),(1098,58337681405923517195878537),(1099,131401304367238),(1100,1071984270166614182),(1101,67624126308374),(1102,34088551882774),(1103,6936791011218812985484),(1104,10134519892),(1105,135802303979668),(1106,477902285892912061374786601086),(1107,1067452076055625780),(1108,130300450209876),(1109,495453140528439366),(1110,9408979022452780179644),(1111,9408695258289840373902),(1112,1148553160883421371),(1113,1148524018187550862),(1114,1148557007965921461),(1115,77380661348783180349800610),(1116,140200014823574),(1117,140200014921878),(1118,1049444273005002792),(1119,9335151507164830122180),(1120,9445881522748867313852),(1121,3837377684775725506565),(1122,572024229194113079),(1123,12886220864),(1124,243207025469734916),(1125,855770251199168654),(1126,387322213545590788),(1127,88519075414101),(1128,5192923327529963504891684208263325),(1129,90713736257586),(1130,30240126828564),(1131,1153060608197492924),(1132,9408915966558156980386),(1133,139104663568436),(1134,1098981675319402643),(1135,69824827482127),(1136,1153027620231151785),(1137,846776247359185044),(1138,9445881513402212679855),(1139,140754602696880),(1140,9445881513402213130416),(1141,855784545856962695),(1142,77380587620352029118341288),(1143,3837242545447534395399),(1144,59848580340445931772117127),(1145,9445881513402145570985),(1146,9445872513898734067869),(1147,5192923329947815094563755007525026),(1148,4464575992130506661895),(1149,9999908916),(1150,1098981675453816980),(1151,1842001935952134150),(1152,127005405552775),(1153,1153060606586618013),(1154,100617059377302),(1155,8781695141206178586793),(1156,1139511323186667668),(1157,855784546259771542),(1158,9408893424920318804130),(1159,127554691555464),(1160,77380587534779238151790760),(1161,8523571262),(1162,9445881510650816422063),(1163,11342733448),(1164,9445872507302470000816),(1165,1148518522240155798),(1166,9335097462319832473764),(1167,1044930232648499336),(1168,8560158544446727987336),(1169,1153027620230996128),(1170,10134519894),(1171,1153052358101770376),(1172,106114214838408),(1173,1153060605781213341),(1174,32989040254996),(1175,88515048603696),(1176,69827377725500),(1177,571992890495352870),(1178,9371842310234642235534),(1179,74357940935341590908985522),(1180,563000534983155732),(1181,8523538502),(1182,1652879343401680972),(1183,33551602663466231273193518),(1184,15089936610131060293671),(1185,572008834085085206),(1186,2150079035656061487387155575750660),(1187,4685936913316963606569),(1188,9445881522749001547998),(1189,3800484172986658922532),(1190,9335106447525834768546),(1191,2109625644653816218670690182774790),(1192,51682415845445),(1193,32989040255012),(1194,17114259637),(1195,50582904119313),(1196,76473561146694288360972484),(1197,1098977826827305021),(1198,34088551882790),(1199,9335106447525364908189),(1200,3837386693623106936873),(1201,628940642424331266672850813070),(1202,609140252437304072374580330644),(1203,75566866777478066511241399),(1204,73753182904656193364131925),(1205,138001528119390),(1206,3837377660034230853670),(1207,631420149206578397316054794390),(1208,571992890495377446),(1209,69822679752751),(1210,69827377668156),(1211,90713266470932),(1212,563017029335392309),(1213,77379886400858107520745629),(1214,77380034150470326601253037),(1215,14462814842529937571886),(1216,1148555905367113890),(1217,9445786914166779691165),(1218,14026506272),(1219,69827377856604),(1220,572025877857574965),(1221,1153027620231151773),(1222,1031430430090764457),(1223,74357424264358147300638888),(1224,8191210155471317213334),(1225,314473646127153998484904353836),(1226,68727664713805),(1227,127005875388591),(1228,1098981675453816996),(1229,8634116660276118233255),(1230,9003042535651304448173),(1231,67623992074260),(1232,869299194305052705),(1233,3837386668333064380454),(1234,68726725247027),(1235,626471413061253009550160543838),(1236,8633945525140149616802),(1237,8633927506343123763357),(1238,1148538865957093533),(1239,9335151507164830122148),(1240,1098977826827509908),(1241,810733703222796349),(1242,13221142548),(1243,69825297104947),(1244,76473782561670214143615044),(1245,9334872255943473397814),(1246,1148553160883396798),(1247,13221199957),(1248,9224227824150620070042),(1249,9445881522749001547966),(1250,30240126844950),(1251,463918594066292755),(1252,69825163092000),(1253,68726724984891),(1254,139649251794984),(1255,1319609671501783044),(1256,113260906021007),(1257,8523260544995784310824),(1258,100616052572296),(1259,130300517253180),(1260,1044942874816946247),(1261,936841641964216462),(1262,8117553784115428565140),(1263,7010483410271739207822),(1264,68727664713788),(1265,292766963879641105),(1266,3837161484502867968005),(1267,633902377658542324192136994978),(1268,38387453524891684802445374),(1269,572008833883758630),(1270,633901773896631307477961785506),(1271,1153027620231045280),(1272,7674638264415596716168),(1273,66497856833787026402869393),(1274,9408915964908889538722),(1275,869298644079460476),(1276,1098981675319574549),(1277,463926291520102436),(1278,38387490413869084560539692),(1279,1107994922022486151),(1280,9445872479811255574596),(1281,9445786914167584997536),(1282,74357424264358147099336872),(1283,9076838540034976899143),(1284,103366241058973),(1285,9445602264932722991264),(1286,8560104498502420471974),(1287,51682885427219),(1288,81073589989720068),(1289,9335097462319832539309),(1290,9224227824150620029085),(1291,1148524020133937318),(1292,9076843046387409870919),(1293,1153060609606852796),(1294,38387232159450402621153321),(1295,9261310487124506099878),(1296,124807187701924),(1297,1153061709118496990),(1298,124806717800596),(1299,68725181653069),(1300,9408911461862038323366),(1301,9076838516396282527879),(1302,8191210148874247389329),(1303,8412508017467434606692),(1304,125906229543045),(1305,9445881521099733713007),(1306,1107986125795221654),(1307,495453140528439334),(1308,1040435979809628310),(1309,9335106449724992143520),(1310,77077654900917355112841366),(1311,1035953266741813289),(1312,1148524020133961878),(1313,9408893446911222489250),(1314,9335106449725394895010),(1315,609136625549358389139277070407),(1316,564567155771003225575670390932),(1317,8486529173794392449040),(1318,106115154362518),(1319,69827377872958),(1320,77380661402821425928437922),(1321,633902378211967181993612247202),(1322,4612172464368527310884),(1323,262474420308376188456381071364),(1324,9445881522749001416894),(1325,454893802491289620),(1326,752191854459879465),(1327,869298093987987519),(1328,9408965480865357799581),(1329,1841981044291584004),(1330,34088551628819),(1331,549499084701474866),(1332,6107603012),(1333,69825095966752),(1334,5963285945831363328468749115490310),(1335,14831829024),(1336,37480611392548597437677612),(1337,8191210140627239051399),(1338,1026918033095172228),(1339,981897982156210240),(1340,247725470047715335),(1341,1144034165945630846),(1342,67405289081771745413832844),(1343,9408979023552426025150),(1344,14831755284),(1345,1148524020469465248),(1346,869298094457880736),(1347,1837526928325255246),(1348,16912310332),(1349,14314961665113761153068),(1350,38085074315869460290191404),(1351,8389484636),(1352,67076786446391),(1353,68725651243067),(1354,7674638254519052542072),(1355,792721505884708997),(1356,69827176046639),(1357,68916962941696832340721764),(1358,1148524020469465245),(1359,4575283472122610548780),(1360,4575283472122610548785),(1361,1639378441399271473),(1362,3099395315889445421062),(1363,1148557009711120606),(1364,1148557009711063262),(1365,1153061709319749815),(1366,140204712902839),(1367,58830852235300),(1368,1139542110049312935),(1369,9408839382824302059682),(1370,9445872502353861976190),(1371,30239858483222),(1372,247725470584791078),(1373,8634058124478226407589),(1374,68725651152941),(1375,55531511914573),(1376,68725651284027),(1377,122106156919084357356306482),(1378,468430992672219143),(1379,9408979014206577107125),(1380,486445941273698340),(1381,468430992672677920),(1382,106115557138556),(1383,1139516820879220884),(1384,11732696752056584101934),(1385,9445881511203122577584),(1386,1157525168114368566),(1387,468429892825489444),(1388,77380587498732848476881044),(1389,37480722140567033904218156),(1390,8523702366),(1391,69825297104955),(1392,69825297129531),(1393,8117382613242311696448),(1394,141295700901952),(1395,66498041341771702936240182),(1396,1153061707843354814),(1397,722988418703555085364703068164),(1398,4464575992129231691817),(1399,1044943978355630216),(1400,69827176292384),(1401,572025876515348512),(1402,108312969494662),(1403,31435871794148946349441060),(1404,3837107435808439205893),(1405,1026940575633997924),(1406,15053034114786534211653),(1407,1148555359436914878),(1408,1040445876421034120),(1409,1040440378728259720),(1410,1148557009576755388),(1411,1148557007965880501),(1412,105011884277854),(1413,3911173669917072728105),(1414,69826370846779),(1415,9445881522748866920621),(1416,463926290647785513),(1417,932341890627543180),(1418,9076653868811560337447),(1419,77078097798422107753037981),(1420,1837529677708247086),(1421,8412697195593711370340),(1422,11732696745459514335290),(1423,3689691126247949672454),(1424,1148553160413692070),(1425,14905446628855839596585),(1426,571992890025566240),(1427,9076843046387410460847),(1428,1148557007965823133),(1429,140204712566957),(1430,119860593524822),(1431,1153027620096893104),(1432,103912372674652),(1433,6752319076777224814644),(1434,562985691509088288),(1435,9408947493957323702462),(1436,2576128491365168170659189591752748),(1437,1139532215585316984),(1438,5132053815798301307210009802981533),(1439,468430992873914404),(1440,3837386668332527419400),(1441,4095636594411230838790),(1442,563017029805285453),(1443,463926292258414633),(1444,1153061707843215536),(1445,1837535725022380082),(1446,348491185552484632519179147932068046405794),(1447,14631444600),(1448,9261364528668149719208),(1449,6752310062980900307046),(1450,572025877991792695),(1451,454892702778163205),(1452,3689691126247949647876),(1453,1153060607526084765),(1454,1824027675187732556),(1455,292764215503298592),(1456,572024777003687974),(1457,131400163115070),(1458,34088820334630),(1459,68725785665568),(1460,46734411825169),(1461,1053948428160475298),(1462,3763487110841554223108),(1463,134153036538019),(1464,135802303979677),(1465,1135007167897313334),(1466,134153372082339),(1467,68726725247067),(1468,609136625549358428175966994566),(1469,33539064520742),(1470,1153060608667254845),(1471,105561505751093),(1472,69827377872990),(1473,66498484090639526938181777),(1474,9445881521099733713071),(1475,936844940499099788),(1476,1153061709118619823),(1477,562985690770808864),(1478,490950090522591317),(1479,31435871794158843363450912),(1480,1468220762757849127),(1481,4021840609817492029444),(1482,32946918347691286984171581),(1483,463906499438460975),(1484,1148553160413692102),(1485,42374132388109497791028127430919815206),(1486,563017030878896181),(1487,9335151485721131761812),(1488,756685010942066728),(1489,633902378470239620021729198242),(1490,1153060609606852828),(1491,1040432131183132807),(1492,9445777926760882086064),(1493,9408979023553499766974),(1494,6678527591384127406120),(1495,9408979018054733668509),(1496,1639378441399271485),(1497,1134976383651856436),(1498,73753035317174659844440212),(1499,33551602663459632861003820),(1500,1044935730206638215),(1501,110016824868395679249367060),(1502,631423777164660390964994629766),(1503,9113515823514512384134),(1504,62870636653085369849487496),(1505,1139516821349040288),(1506,7121298993149721706653),(1507,9003056068993060610221),(1508,9003074085041173471396),(1509,633902378211913122856238858397),(1510,9371702663459204046949),(1511,123315119636695131959779413),(1512,77380661348778230601236637),(1513,1035925232349929606),(1514,563000535318634528),(1515,52232909922324),(1516,56630687752199),(1517,463901001544704022),(1518,1153061707239112879),(1519,11510507473687174853927093404616396267081582166022),(1520,9076870068535266394319),(1521,1148545463832297679),(1522,53880163885111),(1523,67076786413621),(1524,25691666153874256637771780),(1525,454899300049461268),(1526,1153060605781155997),(1527,140754602696873),(1528,17114341545),(1529,77078356178959722610172061),(1530,140754602811582),(1531,2535563673971069091792498601279492),(1532,140204713099439),(1533,571992890830938160),(1534,140750441922748),(1535,92918800089233),(1536,20490936672138531363484674663961569876435225330057990973497350),(1537,47832447107091),(1538,9003042531802678108308),(1539,70126183859670450447646854),(1540,69827176546391),(1541,9003056070092773687460),(1542,571992890495352854),(1543,234198726703366148),(1544,7563957791726800871560),(1545,10773348927599706152964),(1546,14315123789751604518916),(1547,1153051262549876912),(1548,9445795942808591663279),(1549,8389304388),(1550,172881056573557672137484679695647142625284),(1551,35738154827793),(1552,1044961020786090148),(1553,140204712960220),(1554,1648386740299874343),(1555,1148555359906676919),(1556,1148524020133838998),(1557,1040432131183288470),(1558,1108010315185176726),(1559,69827377872983),(1560,1031423832416878740),(1561,1031424932129833108),(1562,108312633983124),(1563,77078245480481981489201327),(1564,553978492321488944),(1565,262474118076966323544475885574),(1566,810740302977540228),(1567,9003056068993060544676),(1568,9039706321523815121043),(1569,119860593524820),(1570,77077654891907956163715217),(1571,99515802632276),(1572,86321663098964),(1573,17614360193288141120020833650325110788),(1574,631419243840446821342454792354),(1575,69825901289551),(1576,3209981195393813356548),(1577,1040435979809603750),(1578,9408911461862038323398),(1579,563017029805154349),(1580,1148545463832068262),(1581,314468809833471633321831620652),(1582,2251609936497372893389838908604470),(1583,1044931332160127112),(1584,8389304340),(1585,1842018980395655174),(1586,4746633559128831132592460893700244),(1587,5192923331761572821935160869372066),(1588,12752183462),(1589,3837377657285250457638),(1590,563017029805056045),(1591,87970997764241),(1592,37782842996086987567890448),(1593,1044935730676441223),(1594,15053110685878018891834),(1595,563000534513369133),(1596,47832447205383),(1597,1468229559052197894),(1598,20937856214876187952746522438862782484),(1599,8523538454),(1600,10256777048639016419346),(1601,69826371084375),(1602,1837524728295251974),(1603,262474118076930293647676858374),(1604,9482671414907495653540),(1605,86321663099000),(1606,30829305680793252013326340),(1607,58033973932232846176862260),(1608,8486529194685113376822),(1609,32038674249289996760563716),(1610,815244452025311382),(1611,2150168177918171642600609697611808),(1612,1639378441399214124),(1613,14905541226988472623148),(1614,247606143699950350403966746630),(1615,572017631654699070),(1616,69826371051582),(1617,8113270883839486950499624254128178),(1618,1153060608801571021),(1619,33433255069692072359014576985611849241701506203689),(1620,122105418783588137889505312),(1621,9445872504003733618864),(1622,454892702778335252),(1623,631404130275264107538492997686),(1624,1044931881915957381),(1625,8744747577974843482260),(1626,589330189420618157237992784041),(1627,454896551270432813),(1628,234199826416320516),(1629,1783483732931043404),(1630,1648378493358686257),(1631,5172633493308538258687149508755618),(1632,1022421581635739802),(1633,720662262109503621),(1634,1107989974220185766),(1635,68916889154720540321382557),(1636,9408979019154983493822),(1637,33551602663466231273193521),(1638,69827377684542),(1639,127006345191605),(1640,9076870067985376362662),(1641,1153061709319807196),(1642,32040297760945562395926534),(1643,1108016365720846502),(1644,139100503318685),(1645,982955826473883111824445194263),(1646,1787958740423688198),(1647,8523251546600273920150),(1648,1823987537442652166),(1649,299612623073587295913683378214),(1650,179776997064803),(1651,1148544913942036646),(1652,864790642579472438),(1653,172881056573550247821979465828109790838825),(1654,17614360255194815450199064448174727207),(1655,9642737887369538842360239618359466603983293080752995497476102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba436e817903c1 0x113464f836d06d6 0x3c43428681150e 0x123c246804b19de) (w 0x33aa677c4b5095a 0x307c0334ceb84f2 0x2a1c6768691030a 0x12b427683e10cea)) (q (w 0x1a443478c0099e3 0x327c0a7836900ce 0x3354222844d09ce 0x33a45708ceb19e2) (w 0x12b4247848d0096 0x1b62348ccef096a 0xdb41b582e918d6 0x11342738c9f0156))) (q (q (w 0x1a1433d8a87088a 0x33bc34880f11422 0x2ae247848d0096 0x14e41af85ed0601) (w 0x11342fe8551193e 0x3c466a87fb0fde 0x78c60e81a319da 0xf7c21480ef0c96)) (q (w 0x1a46570848d0096 0x139c0a78b030ecd 0x33c466a87fb088a 0x2b84675869100c2) (w 0x10a41e680ab0fe2 0x123c246804b07be 0x329a055c3d1095a 0x9cc38b8cd50e9a)))) (q (q (q (w 0x1e6c66c881a8d23 0x2cac47a8cae8e9b 0x1834581c74d0cd2 0x30064448bb30e9a) (w 0xc2461c4ca78d22 0x1c5c1598c398c16 0x33a46538c010567 0x21e2600c04b01de)) (q (w 0x140a43cc82d10ca 0xc4417585cf03a6 0x2c8c1d083a3055e 0xe9418485d4994f) (w 0xba417384f90dba 0x329c0f181e5034a 0x28442bcc64b0af2 0x31443c87e7029e))) (q (q (w 0x19ec34087430d5e 0x12ac60080f10d0a 0x123c246804b0852 0x2ac1e884b5095a) (w 0x11ec58087fa8c97 0x1a443b388890102 0x1fea580c3df04fe 0x1fbc15988890f2a)) (q (w 0x15e2159c8051006 0x1a2c062814f00ce 0x1a043a186af0fce 0x3c4342867b0cee) (w 0x192c3f88b010566 0x10a41e683d10156 0x12b4247848d0096 0xc07a40ab896a))))) (q (q (q (q (w 0xace54387030d56 0x11340f082e9193d 0x2c7c5ac8cd5005a 0x15e602580f1129e) (w 0xace25684290565 0xf543638a630e11 0x14f6013853c8c97 0x1114273814f0c96)) (q (w 0x12c67582b31112 0x123421484ad0af2 0x33a43f8464b891e 0x10a42bc864b0d5f) (w 0x123c24684b5095a 0x1e1c3d4882e8c97 0x1b1e3f88823105a 0x2ecc4dd89550e99))) (q (q (w 0x153c2024a63896a 0x1dec43a808108f6 0x23d43c74b0190d6 0x3006306866919a6) (w 0x329e4348ce710e5 0x9fc0d18b011802 0x2d6401681e503c2 0x298c078894f163e)) (q (w 0xf7c21483cd0956 0x1422531c4b50096 0x1fec278854f114e 0x200c3fc85f11112) (w 0xacc001894e995f 0x298c657870319aa 0xf34055864b0d8e 0x123c246804b0852)))) (q (q (q (w 0x3352055c4b5095a 0x5e4449464b889a 0x14842c989fd0cea 0x69c1b7467589da) (w 0x182433a8a370ca6 0x1a1427680c70baa 0x12c5438cd50df6 0x28e43c84675895a)) (q (w 0x5341af8cc70f0a 0x111422684e7193e 0x123407786751112 0x1b1e27a839b0956) (w 0xee436c827118d5 0xd7c1b5836d05d2 0x11342738c9f029a 0x1a1433d8a87088a))) (q (q (w 0x12c56686c701e2 0x269a363c4b5091a 0xee43d685df046e 0x327c2fe835f05f6) (w 0x19d4444844d0ff6 0x12ac24680ef0fde 0x1e0c1a881610736 0x8de01784b51006)) (q (w 0x1b640bc827b03bd 0x5441b5836d05d2 0x111422684e7193e 0x1a1433d8a870d72) (w 0x12c363823701e2 0x8de1cd848f091a 0xbea33ac161198d 0x16c45d546c78706)))))) (q (q (q (q (q (w 0x175c1c48a9d1127 0x298e5d783510c7a 0x19d43cc88b50f35 0x18343358a628ceb) (w 0x19d440188050f06 0x12ac27a83d1046e 0x8de05584b50852 0x327c0a6835f1785)) (q (w 0x1114226887d09ce 0xe6c07787031112 0x1e1243ec48d0af2 0x298e1dc82f702c2) (w 0x194c226852119a9 0x9c40d18a6306be 0x9c01681e503c2 0x15e40778acd10fa))) (q (q (w 0x1eb243ec48d0096 0x1fec4d383810b12 0x3bc3818889089a 0xbc3fc85f1091a) (w 0x9c4337892a94c7 0x298c013802d03ca 0x200c3c187ef06a2 0x15e6246857910fa)) (q (w 0x21bc57382b50c85 0x2b941e1486f8736 0x79413884e7029a 0x2d6466a802d088a) (w 0x21bc078894f163e 0x3bc56686750bea 0x123402584290956 0xe6c25a84ad091e)))) (q (q (q (w 0x21f63068bf290df 0x200c40287f90f06 0x2ac11b857910de 0x12b421484ab091e) (w 0x2c7c0f040ab896a 0xb741738175155e 0xd5c15380c71026 0x17542f98cd901d2)) (q (w 0x15943fe887b0f26 0x12c25a80ab0ace 0x1214243848d0852 0x11344d340ab891e) (w 0x15e63428a86846f 0x14e2437c67519d1 0x25ac1de4a638392 0x2c2417d496b8c7a))) (q (q (w 0x25aa573c5e10bfe 0x8c57c496b8cde 0x8c01481e495f3 0x2eae6708b229613) (w 0x221c5e1c2b51235 0x15942ea4bf39032 0x154462c4c6b8ace 0x44c2788c4c995f)) (q (w 0x1b840988cb31046 0x1904412857102a6 0x18342f988650356 0x20bc4168ce90f0e) (w 0x12341ef80d50f56 0x15bc5814c4d8346 0x3bc07a86ab1802 0x12c060874d0c1a))))) (q (q (q (q (w 0x23222b7c0ef17e6 0x2fce2468b038096 0x123a663c1ab16d9 0x9d436c4bf397e6) (w 0x58e015816284eb 0x33862478483091a 0xcac1674ce78156 0xe744db4ce982ee)) (q (w 0xb416682cf03ca 0x3645f449b7804e 0x10a44db8c1c97d3 0x2db24dbc48719d2) (w 0x33ae2268c1d8056 0x33be0bb8223059d 0x194422686070821 0x5f45ac4cf18ca6))) (q (q (w 0x123402580f111aa 0x12142438429091e 0x33d6226859699e7 0x182417586550356) (w 0x1956102836b055e 0x2eee0be8bbb0fe5 0x33ce46a817b19e5 0x120c40e872d1061)) (q (w 0xaa40bb85128e5b 0xb341568bf28a27 0x33de243817d07a2 0xcd2289c17d0a25) (w 0x1b9c44085211702 0x33bc36c867f0d9a 0x7840f282ab0492 0x5ec01382cd059e)))) (q (q (q (w 0x121c247848d0096 0xcc41b686d88dcf 0x27402f4cf9911a 0x1b3c444888099f7) (w 0x1b3e35186a70db6 0x1b6467686cd1101 0x1b3c07a488183c2 0xa42418a690966)) (q (w 0x2b741d880230056 0x123c060848d0096 0x194c2268cca8d9f 0x29a417481ab0966) (w 0xa458481e10906 0x1b3c1d880230056 0x2b74246848f0156 0x332e44487028d9f))) (q (q (w 0x33f630483050ca1 0x12cc2568add19a9 0x11342b5800899ff 0xb2c6658cfd19fe) (w 0x5ec0bb8bf3055a 0x121c247848d0096 0x12d467b84b3095a 0x2fca004cadd090a)) (q (w 0xb3415689b70dce 0x12c56e84850012 0x12c5f4848f091a 0x77a004c48f091a) (w 0xd9c17483350446 0x194c0d28cf48ad7 0x33e42b583af12ba 0x1bac32a85130592))))))) (q (q (q (q (q (q (w 0x364631867b0e9e 0x2415480f119e6 0x12340258add0d9e 0x13c462a4009891e) (w 0x19562a6859b0ad7 0x1b3e025817b1191 0x2c0c0138bab03c9 0x12c36782cd0556)) (q (w 0x1b9e2fd86c68d9f 0xc024dbcbb11061 0xd444034bab8bf6 0x12c438d4bb18f0a) (w 0x9ec13a4bf38972 0x15ec2ab850c84eb 0x92450881e084f7 0x33ce33d86d904ea))) (q (q (w 0x77a17ac32905e9 0x77a52bca5719e6 0x1cc411185d50a3e 0x1bac52b8331066a) (w 0x30446446eb8cf6 0x77c0d286d899e7 0x121c2148b5899eb 0x6ac6254cf7890a)) (q (w 0x125c184873099f3 0x33fe0d281de892f 0x340606c817b11a9 0x340e6808a5b19ed) (w 0xcac1928b2319e9 0x26a67ac2a90592 0x10ac314425584aa 0x2fcc5fb84831a0b)))) (q (q (q (w 0x16640864d078cf6 0xbac18785d49a13 0x2b8e57187fc9a17 0x21ea686c9a505d5) (w 0x343e43f88631846 0x34464168cd31045 0x209c431887d10f5 0x328a43ec87f0f26)) (q (w 0x1c14192839f09de 0xf5416584e70dfe 0xab44448445089a 0x12c36782b30006) (w 0x12cc256848f091a 0x3c468144ef8902 0x343c27746cf8096 0x12ac246848f0d9e))) (q (q (w 0x2c7c4f244ef8902 0x332c39046cf96b2 0xcd41848c6b0baa 0x1c2438381770de2) (w 0xab41ea82cb059a 0xe0c5d543358006 0x220443f88271026 0xa9c15581a30492)) (q (w 0x340467782cd03c2 0x2d6458f86cf02f6 0x3bc24084ef066a 0x12b4247848d0096) (w 0xba41d243358966 0x284467a81e3058e 0x19ec3f3814f1192 0x12c06080d90d02))))) (q (q (q (q (w 0x2322277c48f091a 0x12c2778c6b0552 0x36424780c1091a 0xb2420a88c889df) (w 0x1f9c15583250742 0x364340867b1646 0x343c246804b0182 0x121c255848f09de)) (q (w 0x5442734415866a 0x257404381d5015a 0x125c18782010592 0x33cc15485d50e62) (w 0x2224222844f0e42 0x19ec35c86930d02 0x21e246804b0182 0x1cc424b830f00ad))) (q (q (w 0x1c8467982a90baa 0x21f45438889010e 0x3646318681082a 0x12cc19a84870182) (w 0x123402584ab095a 0x136458d4057891e 0x4c40a282bf097a 0xefc5b581130642)) (q (w 0x1e3c411860d06a2 0x21e017886b0f76 0x3645ac842309c1 0x15c24284830182) (w 0x24247848d0096 0x1114211865c80af 0x2a3c27080d918c6 0x15c25a84850906)))) (q (q (q (w 0x15e247848d0096 0x20143fc8c231005 0x13c450f8166866b 0x21d458083570a9e) (w 0x1056600879b10d6 0x53420a8ca7110d 0x31ac66a844509ce 0xcd42b782e70356)) (q (w 0x123413f81a307be 0x8c01481e503c2 0x2424783b10002 0x12cc25684ab01aa) (w 0x105602b80ab096a 0xf0c50081610f31 0x2b9419a8c4d159a 0xa40f2827103c2))) (q (q (w 0x2ac24083b10046 0x12d4255841500ae 0x15c67344158012 0x2b3c40d4057882a) (w 0x1d0c5dd4415900a 0x113e1e882ad0d0a 0x121c16684b3096a 0x2322277c17d090a)) (q (w 0x12c340867b19ea 0x20722b7c48f091a 0x1d0c2598481136e 0x123c02584ef18c6) (w 0x5844bd465d891a 0xbc3e9879b1036 0x1c45c481ca8d27 0x4242fc855118b2)))))) (q (q (q (q (q (w 0x20bc41688250c1a 0x3404a470595ca 0x44c465812d014e 0xa6414687bf043a) (w 0x1e441c48a9d0e6a 0x9d240ec02f195e 0x277243ec1df16f6 0x1e6c39a8a7b097a)) (q (w 0x32bc439481d903a 0x21f40d1881d110e 0x5340a880a90e0a 0x31ec191844309c6) (w 0xaa44a582c916da 0x3bc0048b0305c2 0x318c38a80d507be 0x35c2b7867b0d72))) (q (q (w 0x123c02584ef01b2 0x19740be8aaf091a 0xca43ce400980ae 0x111463d8a570822) (w 0x1f0c52a84e10aea 0x35c38a8009096a 0x12c27780d918c6 0x5f42478aaf091a)) (q (w 0xe8c273400980ae 0xba406283110672 0x1ab436486f1036e 0x2b6c222873d0e86) (w 0x9240258aa11546 0x174c2e784ed044a 0xfdc46186e103c2 0x12cc1d880230052)))) (q (q (q (w 0x240558057095a 0x138202bc48d091e 0x15c67040c598f6 0x338202bc0090156) (w 0x2ac02b81b7896a 0x105444340098012 0x2ae1558b2280af 0x308c188caad101d)) (q (w 0x2eac02a81cc8673 0x198c2f585a30b36 0xb321d8c5fb0cc2 0x40bd86cf0156) (w 0x2ae38b87030006 0x1314265833910f6 0x121421484ab17ae 0x132c0554415890e))) (q (q (w 0x2f5c214841510fe 0xce2055c485090e 0x236220ac4c50956 0x178c52889490626) (w 0x9ec284816d0472 0x286c2bd85f10aae 0x138e334802f0c1a 0x199a277c3cd098a)) (q (w 0xc422b7c14908c6 0x131420a848309de 0xe541d88148882b 0x4c3aa43b181fe) (w 0x53c3bc80a1013a 0x1c0c210842309d2 0x13be017887b0902 0x101443985b50ad5))))) (q (q (q (q (w 0x15ae2ab83df07ca 0x9c413f8a970ef1 0x1244024804503c6 0x1d541ed807b0ad6) (w 0x120c5438c630086 0xec408a811109de 0xe540a981450292 0x1e6426584c701fe)) (q (w 0x105443d88691032 0x2405580d9098a 0x12440d688c889df 0x10141f783df04e2) (w 0x21d43bd808108f6 0x142427484f1029e 0x120438185570846 0x132c435887f079a))) (q (q (w 0x2b142af456b898e 0x142427584f110ea 0x10c3ab855707b6 0x2a1c6328c630222) (w 0x54c2b584830956 0x17c42bd84cb01fe 0x221c40d886b0f36 0x35c277887f0fa6)) (q (w 0x131405580d501b2 0x2a7a055c02f0012 0x2f5c6748ad70996 0x13ae0be84850fe6) (w 0x2042277c04711dd 0x19ec47c8aab08ba 0x19a439683cf1976 0x3640be8aaf098a)))) (q (q (q (w 0x1140f0445d81ae 0x13be27784910092 0x35c26584c71096 0x5f455784eb01b2) (w 0x22055c0090156 0x2afa055c0ab099a 0xec2275c41115ae 0x15ae416881902b6)) (q (w 0x15aa2dac693105d 0x131457285b5082a 0x2b5c2274415899a 0x5f42428487059a) (w 0x16d422e856a889f 0x13bc22784c515ca 0x24055841502fa 0x134426984ea88bb))) (q (q (w 0x13bc2278c6308ba 0x2ac20a817d155e 0xdc61e40ab8012 0x5c40b782f8806f) (w 0x113e03081e2882b 0xf443dc82ad0d09 0x121424387f3059a 0x112c1d9445d82fa)) (q (w 0x11741e882ad0767 0x11760be8487059a 0x322269c2ab14ad 0x132c38144eb81e2) (w 0x121c5eb84290ad7 0xaa46358d01090a 0x197666382ee8b6b 0xebc29482570b31)))))))) (q (q (q (q (q (q (q (w 0x10242b446938356 0x15a61548c6b081a 0x1c742ea830f0e61 0x1b26154895d0a52) (w 0xbb40d586491695 0x74c1d246cf85de 0x165424886c905d2 0x5dc1638cf907d2)) (q (w 0x1d3c38a868119ea 0x318c26584c7099a 0x16d406b867b18d6 0x16561548c791a02) (w 0x208a32ec48b0cb9 0xe2404346c984f6 0x1b2413d886b02ba 0x166c1f9408781de))) (q (q (w 0x20b4439838902bb 0x2b45728087110e 0x25740ba81d503a6 0xc24187809b0592) (w 0x17542ff8731040a 0x124434982a90e3a 0x108c21685950cba 0x2a1c2108483079a)) (q (w 0x132c26684c71976 0x19dc33d874f0d2a 0x16d406a80d718c6 0x31e46358d010012) (w 0x2afa043c0ab0552 0x19ec2658cbb150e 0x5f446a80d718c6 0x34046358c79010e)))) (q (q (q (w 0x21e00480ab0552 0x1204313842b16b1 0xb1427782c30ba2 0x2fca055c0d701b2) (w 0x364277867b0766 0x2ac2418a8901ae 0x318430c82c50586 0x18a421585768157)) (q (w 0x1d0c1968c7703a7 0x13c42cd8cd083ab 0xe0c33042058bf2 0x1bac5b642c38bf6) (w 0x341c24882c70652 0xf5420384091192 0x318c3848bcf03aa 0x2ac63580d701b2))) (q (q (w 0x18a2055cc610902 0x1c1c3a082c58aee 0x5dc24080d907aa 0xb1c68284ef058e) (w 0x318424080ab09de 0x1242055c009010e 0x1044353844b01ea 0x35c06c8c630016)) (q (w 0x21c0558c1a8017 0x17542ba84d28157 0x12445b684ed0f82 0x2c464840d0932) (w 0x13bc22e80d901ae 0x2ac0be87c3155e 0x14a2055c0870012 0x34042b443098356))))) (q (q (q (q (w 0xaa463c8c6118c6 0x9d467f86dc8767 0x18a40a882c70652 0x108c21584e918ee) (w 0xb12206c2a90822 0x101c15482c902ee 0x257412581de858b 0xb1c19886dd034a)) (q (w 0x1c742ea8605058a 0x103422584510612 0x12d424181d50766 0x1a0433d87430d6a) (w 0x318406b8c630ce6 0x31ac68080870012 0x75605582a918f2 0x6944b6824b12b9))) (q (q (w 0xca419886810dba 0x5f446a82c901ae 0x34046358c7903aa 0x21e04380ab0552) (w 0x2baa055c7cd10fd 0x12440228049139e 0x438180010896 0x15602a8bbe83ab)) (q (w 0x204a162c1010ea9 0x2ae01787c50156 0x1fbc3f8860d0585 0xac3814309900a) (w 0x10362f485088767 0x11764028aad0fdd 0xc4224cc4cd098a 0x1334262874d158e)))) (q (q (q (w 0xc4624c84cd1376 0x20143f8866b0611 0x13341888bb28613 0x21fa188c0870012) (w 0x12664368863040a 0x2992269c54d0a11 0x9c0f0452981e2 0x9e6018685005a)) (q (w 0x1fe440282050ff5 0x6ac10288728ad3 0x11c57545958346 0x12422dac1a9008f) (w 0x19dc07981a9008e 0x68c10240478d7e 0x13c4269465d9806 0xdf6017837c89a7))) (q (q (w 0x1f6a10ec02f0439 0xbc1c24693805e 0x1a9e01787c8870b 0x259235ac02f0f59) (w 0xbc4c146bf805e 0x1bae017895e8d93 0x26a2382c02f1355 0xbc19e472d805e)) (q (w 0x1eb601787c6867b 0x22da3dcc02f1405 0xbc2c647c7805e 0x1f26017890c8b1b) (w 0x25323edc02f1489 0xbc52947f3805e 0x212e0178a3c903b 0xe32420c02f1081)))))) (q (q (q (q (q (w 0xbc009438d805e 0x1dae017876a8027 0xa5a43ec02f11ed 0xbc00c4297805e) (w 0x76017801c8033 0x2d323e6c02f0f99 0xbc4f64881805e 0x23260178b6a916f)) (q (w 0x290a05bc02f016d 0xbc51d48d9805e 0x1ebe01787ae91df 0x2f4247bc02f12f5) (w 0xbc633490d805e 0x25360178ba29297 0x2342142c02f0509 0xbc62248d1805e))) (q (q (w 0x25960178b3c92bf 0x20fa4bdc02f18c9 0xbc55d483f805e 0xd6e017835a9307) (w 0x32d24d4c02f197d 0xbc4cd49ab805e 0x59601781649337 0xa0a017c02f12dd)) (q (w 0x1b0455b82750442 0x13bc2da8073055e 0x11c3868c1d18f2 0x1c4c1f442758056) (w 0x16d662884908507 0x342a4b7caf9181d 0xac60749b7855e 0x273e0e880871377)))) (q (q (q (w 0x273c07982750921 0x132c30c8311010e 0x1eb213ac1d10012 0x218c43f882702b6) (w 0x2426682750f8a 0x14ac3fd427583a2 0x1752295c7f1100a 0x1c7c37d87ad95a2)) (q (w 0x6941f4870d0e2a 0x30c60185290922 0x14ac13a800701e2 0x186418884c5010e) (w 0x74400484cd0996 0x300c5ec8c0e84eb 0xc4401581ab010e 0x9d613a81d10c32))) (q (q (w 0x21e454d8ae51569 0x2be406d49cf8c32 0x273c29549e59806 0x1a644f289cf8356) (w 0x12ac2598ae30dae 0x131404382750906 0x133426586190622 0x9d60e88009098e)) (q (w 0x75454389cf004d 0x121c25584b315c6 0x13140438275090a 0x133426586190622) (w 0x9d60e88009098e 0x108c27483a100e5 0x6a40ea849105e2 0x11c38689bb01e6))))) (q (q (q (q (w 0x132c30c8311010e 0x9d40e88009098e 0x1752023c02b0902 0xfa236bc71f0e66) (w 0x12441b086d70e1a 0x1c07880c30a52 0x132c30c8311008e 0x74400484c7099a)) (q (w 0x17e4554404784ea 0x175236bc87f10da 0x2c8c30583ab05c6 0x32a44f282e397ca) (w 0x2a1c38b86a10e42 0x11c24184dd0966 0x1b5c26384cb010e 0x186418884cd04ea))) (q (q (w 0x11e0e88009098a 0x1c8465482e3004d 0x12cc543871703aa 0x11c242848709ba) (w 0xc4426280870dae 0x131c26684cb0c32 0x11e13a81d10012 0x121424384b3129d)) (q (w 0x6ac6018bd912de 0x21c30c8311008e 0x5b405b404783a2 0xf342a7850f04eb) (w 0x14a2171c4f10bea 0x1a140d280c30f5a 0x1c7e37d802b004e 0x104465d871903aa)))) (q (q (q (w 0x1c6626384cd0996 0x21cc443815b05c5 0xb8e4018869105a 0x314438f8c850921) (w 0x26542e885cf18f2 0x132c023808705c6 0xac0e88009099a 0x1c7e547887a85c7)) (q (w 0x21c00482e30e31 0x11c240871f03a2 0x2af41138a6c85c7 0x1ba4369833303fa) (w 0x12441f4870d0e2a 0x1b0c0c446e99972 0x13bc06d82270d3a 0x18a430286e9000e))) (q (q (w 0xc441d9842b132a 0x11c043871f05c6 0x74400484c70996 0x206a171c02b0902) (w 0x9d416a46e993aa 0x2b345ba8b1684eb 0x221c2fa85f90f32 0x200c434882d10e6)) (q (w 0x21c26682e31836 0x11c0e88009098a 0x1c661f4849085c7 0x1eec3e982050f7d) (w 0x3b4404473382de 0x201c3c382b5191e 0x1eb607c875481db 0x189c15385f512b5))))))) (q (q (q (q (q (q (w 0x159c3fe8c6b10c6 0x181454846278ac2 0x201433683b09013 0x3b441143b18fe2) (w 0x6b43618c1281db 0x36c607869d09de 0x77a0d6c1d1010e 0xee434ec17504e2)) (q (w 0xad445246c385aa 0x9d4361881b0346 0x1fba076c0ed06ea 0x271c0e880ed0762) (w 0x18a40a68323035a 0xecc211842b09d2 0x12d460d86270056 0xb8c06a84c5010e))) (q (q (w 0x2426384cd0996 0x84c05b40ed83a2 0x56c1c486c313ee 0x200c41688870356) (w 0x2426680ed0622 0x35402381d1010e 0x20b4076cc6105c6 0x4c3c44213808e)) (q (w 0x2b3457283bc84eb 0x200c443815b0712 0x11c0e8808701da 0x1540a440ed8426) (w 0x3fc1c082f705f6 0x17d43214055856a 0x2426680ec8427 0x25543cd40ed83a2)))) (q (q (q (w 0x69c03942e38f0a 0x1a2436a870b0763 0x33cc03384910d16 0x189e27781df03ca) (w 0x19c24883b103c5 0x1a7c06d80070182 0x1b14385867f0d1e 0xe8c31381890d7a)) (q (w 0x13a4314814f065e 0x21c1d984230856 0x1c7c00484c70996 0x74425a8ac1008e) (w 0x62660d802b01da 0x26ea0d6c9c70359 0xec629482f10352 0x18a22b5c4c70ad5))) (q (q (w 0x108c21584e9073e 0x62462883b10ad6 0x12d460d871f0056 0x74402380870012) (w 0xd9436e40ed81da 0x3b60768c608313 0x124443983df0ca9 0x120c0158c51035a)) (q (w 0x21a41888087090a 0x74400484cd110e 0x21a20d6c0ed008e 0x9a1d8c8870b2a) (w 0xec44f2848703aa 0x6b42598a870d42 0x21ec26584cd098e 0x2402380ed0622))))) (q (q (q (q (w 0x1d6a013c1d1010e 0x6141994047942e 0x33b457b86a881db 0x18a427f8575035b) (w 0x13b42ea860501da 0x304061849119aa 0x1a6c37880db000e 0xf441e78cbb0822)) (q (w 0x21c26584c71836 0x3b601381d10012 0x124422581ad19a9 0x13fc2ba84ef1972) (w 0x1e7431286290c0a 0x1f0c0e880870012 0x6b6013848307a2 0x293a076c0ed0909))) (q (q (w 0x299a0eac253049e 0x19fc54543118c36 0x3b625a80ec8763 0xd2416a8175155d) (w 0x1ff4413879301d2 0x9c0e8808701da 0x95c200806681db 0x1c0d38a3703c6)) (q (w 0xcbc06d83b70dbe 0x6b4346869b1646 0x104438b8ac107a2 0x12d460d8c611976) (w 0x21c00484cb098e 0x3b40e880270f86 0xc8c504879281db 0x1ff45578a8902ea)))) (q (q (q (w 0x9c0e8808701da 0x12d454740ed8c32 0x219433588ec834f 0xdd45d98a7f0612) (w 0x131426680570d5e 0x21c24280d50d5e 0x3b427a81d10012 0x216438c4057804e)) (q (w 0x1b720d6c00701e2 0xbc40bc80730496 0x13bc47c8491055e 0x19ec0798c790352) (w 0x32ec38b870f035a 0x200a039c4cb098e 0x2c7467141ad8a56 0x13b408681ab136e))) (q (q (w 0x14ae5b7876a876f 0x120c1e883cf00e5 0x74400480570ad7 0x21bc1844057804e) (w 0x12ac26284cd1766 0x13d40e88009010e 0xc2602b80ed004e 0xedc0d6867510f1)) (q (w 0x132c2668a870df6 0x3b427a84c5010e 0x74400480570956 0xb8a02bc0270612) (w 0x17520d6c74d1652 0x1a4466a84ed1872 0x33cc4dd84910186 0x1c06d43098e2e)))))) (q (q (q (q (q (w 0xf3c65d869b0612 0x21c242848307a2 0x133426580ed004e 0x15c0e88009098e) (w 0x12ac0d6845c80af 0x13140438bb300ae 0x74400484cd01da 0x9c2b5800880af)) (q (w 0x1ca0d6c05703a2 0x9c0e8800907a2 0xc260d684b300ae 0x1cc1fb8aa30dc1) (w 0x1c5c3a08309090e 0x131c02b81ad0966 0x3b401380090996 0x743ad405783a2))) (q (q (w 0x743aa40738026 0xc262d38aa6835b 0x4c00e80190eb9 0x1b5c08680aa876f) (w 0x158c0138009098a 0x21ec0e880870ffa 0x2426680ed00ae 0xe54629400983a2)) (q (w 0x1e04336890c804f 0x31e202bc0090f3e 0x2fc402b40878552 0x1c1404b4057898a) (w 0x8fc23a847b0512 0x10420282d503f6 0x12443a983df0322 0x80c07780f901fa)))) (q (q (q (w 0x21406a87ab118e 0x25e00487d90aba 0x54c04389d5100d 0x25c3f88c630f0e) (w 0xf3c06a8411010a 0x131c60d8c61079a 0x20b400487d90996 0x21c631405780ae)) (q (w 0x7ec0c88805012f 0x3f43ab829f0aba 0x214374810901f2 0x31841e780d50822) (w 0x1fb426584c71836 0x221c417815b0012 0xd341be405780ae 0x1212055c3c10786))) (q (q (w 0x17d45da40ed81aa 0x1cb211fc1930ab2 0x6413a43f78372 0xa441be4275803a) (w 0x30fa22ec3bd0786 0x14222b5c559031e 0xcf454185b10b66 0x198c2eb85e30b46)) (q (w 0x131433683891796 0x1e040b083cd0f3e 0x1fb42cac7e10906 0x1eea30dc0570012) (w 0x189e0b8816d1862 0x308233acbf10c35 0x1aa2346c559031e 0x1744302842b18ee))))) (q (q (q (q (w 0xcf43128629048e 0x1e6c346883f0646 0x306c1e6823f100a 0x1f4c06a84cb098e) (w 0x1442347c86b053e 0x221a288ca250646 0x186c02b86750d1e 0x5c0b780468c37)) (q (w 0x11e00d81710022 0xb5230dc61b0909 0x14460c985f50a22 0x3fc017c395005d) (w 0x4240778ab68ceb 0x9440a88085015a 0x10b436c84e900d2 0x1ae434483290846))) (q (q (w 0x19ec3398c9d0822 0xaa40438c7718c6 0xac3d58675100e 0x1fc43c3815301ae) (w 0x208c06a83cd0a22 0x17ac33046758fb2 0x17ec07f83951176 0xf3434686748d1f)) (q (w 0x1f6426584c71836 0x15c411882d0012 0x52202bc61b105e 0xe5445d8bff177a) (w 0xc762fd831d01fe 0x262a02bc0570909 0x186e3c283751762 0x19d60438c631029)))) (q (q (q (w 0xb7e2f98b7505bd 0x1f52348c2850771 0xf942088c6305be 0x120c3f188ab079e) (w 0x29fc33185f90b1e 0x1314004815b0712 0x35426384cb0cd6 0x1a9c15b828485bf)) (q (w 0xd2c5b782d505b2 0xcfc14246a78be6 0x56c22ec8e708ba 0x186a357c66b0f46) (w 0xb7c35386af0cea 0x19ac30682c301aa 0x131c26584c500ae 0x743a442c3890a))) (q (q (w 0xa141e042df8026 0x1176335845c8c37 0x2ff22cac0090b29 0x5c00f83510712) (w 0x56c22e801b0022 0x15c2ca86758cd6 0x6443ab42c38586 0x80c16a82b901fa)) (q (w 0xd2c076859585b2 0x56c00487ed0be6 0x1ba4043867a81db 0x120c1e780851976) (w 0x1a9e06b80d901aa 0xdd4374889518d1 0x7ea361c15b1036 0x2b236bc83f031e))))))))) (q (q (q (q (q (q (q (q (w 0xa74176877b04aa 0x1b5c21180ef04e2 0x1a4042855b0212 0x10443448695085a) (w 0x21c63186730cee 0x21ac24186c30552 0x35c3cd83510d4e 0x1fb43e980d501b2)) (q (w 0x56c26384cb0012 0xb0c24280ed100a 0x2e2440e40ed80ae 0xa761cb8bdc84ab) (w 0x179c16c82c38fe6 0x17cc3068b2b04aa 0x1eac30c8ae50d2b 0x6540fb46a7905e))) (q (q (w 0x3f417787530346 0x21408480ef01f2 0x10441e78823117a 0xaa40438c630906) (w 0x1e1c0a9831d100e 0x1f6406a86a70fe2 0x1a9e242882f0012 0x1a9a361c3970439)) (q (w 0x15c26284cb098e 0x2fe440e405781da 0xb6416a85e70316 0x3cc55b40ed8be6) (w 0xd9429483ab0cf6 0x2b045ea86dc8d4f 0x1744469850c8dc3 0x1b82374c6250ae2)))) (q (q (q (w 0x1fac3eb86f18d4e 0x124406080da8df7 0x2142ae840507be 0xac37d802b079a) (w 0x1c5c4aa869b0582 0x119c21184df1976 0x121426384cb0012 0x2a5c3a446fb8906)) (q (w 0x31bc4af80f901fa 0x1c3e3cf87810eca 0x1c6603f855d15dd 0x18a23a0c3cd0ed2) (w 0xecc2ea860b0aea 0xe7c0da851f0dba 0x14a4601836506c2 0x1b3406d80070562))) (q (q (w 0x132c65d87170d36 0x1dc2305c02b098e 0x1c661e683cf0e32 0x1c6430589550e81) (w 0x80c077849107be 0x5340a7870f047e 0x2416086fb09d2 0x121424183cd01aa)) (q (w 0x13fc0c346fb80ae 0xb2463b86c10e1f 0x189421585d11976 0x1fac3ea832d0c52) (w 0xeb412583a68e9b 0x20643b5c32d0dc2 0x1b8440148158fde 0xac40a80970d4e))))) (q (q (q (q (w 0x1fea353c4850906 0x26cc0d181c11736 0x3fc1ca81531172 0x1b862fd8803063a) (w 0x1dac3cc81530639 0x104438b86a70dc2 0x131421184df1976 0x1d3406a84c70996)) (q (w 0x2424184850056 0x10c54b875a8d4f 0x1e1463182110542 0x1242370c7ef0ed2) (w 0x25c305cc510c16 0x131c26584110dc2 0x53c0a684830056 0x1da619686288dc3))) (q (q (w 0x226a3b5c7ef1032 0x31444ca8629073e 0x120c215802b1006 0x48403b83c6902b) (w 0x245c20282110542 0x1de42ac808508f6 0x20543b488690f32 0x1b841e7842b0ed6)) (q (w 0x120c015874d079a 0x53418e814f029a 0x1bec3a686a709d2 0xac06a84c50012) (w 0x48602b84850906 0xb22305c60b0de1 0x1b843a646f18ba2 0x2f7a370c4830056)))) (q (q (q (w 0xbbc60e836506c2 0x2ffc0778491113a 0x21c15487690ef2 0x10ac3b5881501ae) (w 0x1a9c274814f0dc2 0x1bec3a680d50996 0x15c24184850056 0x484262868f0012)) (q (w 0x172c2cd83ee8243 0x32ec38b860a8d4f 0x182e01584c70996 0x182c1e7851110d5) (w 0x120c1e680d50582 0x1da2288c8870fda 0x1444402809715fa 0x2409088871036))) (q (q (w 0x132c2638483090a 0x54c3cd451180ae 0x1b8607f860b8406 0x35400481210fda) (w 0x1012090c511090a 0x53410145118aba 0x4c00c81ac8df7 0xd9428f81b4835b)) (q (w 0x147e24582ed05de 0x1d36192832b0db9 0x18923b5c9550fd9 0x216627f88158de2) (w 0x21be4558c250ec1 0x21e62ac857b0a19 0x124428f83611585 0x314400380c30a52)))))) (q (q (q (q (q (w 0x243eb80c381b6 0xac16081210c32 0x131c2658717090a 0xf3c65d86cd0d36) (w 0x1d6a28fc0570906 0x2fc445820301fa 0x1e1406d835702a6 0x1a5244ac0d50582)) (q (w 0xac44a46958cd2 0x30a44ac4850906 0x48416086190012 0x132c38b84850056) (w 0x32ec366869b098e 0x225402b8483079e 0xf3c65d869b0a3e 0x1e0228fc4830242))) (q (q (w 0x1f843f681210f52 0x203a44ac51f0012 0x1c62452c3cd047e 0x108c274814f047e) (w 0xf7c1e680d50e06 0xac1608c510922 0x225445284850906 0x121406a84830a3e)) (q (w 0x8fe02b84cb098e 0x147e0b8816d05b5 0x198a136c39704d9 0xe446344719872e) (w 0x147c3f9876b0372 0x2424280d505b2 0x48411f82b50be6 0x17e41cb8c36847f)))) (q (q (q (w 0x6c008875a8ed7 0x874047875a912b 0x4dc09881130222 0xc24039408f912a) (w 0x1bac04784bf097a 0x20442fc876b112a 0xf3c00580430eea 0x131c30680d5098a)) (q (w 0x1baa039c78502a6 0x178c0b98667072e 0x178c12a408f8c1a 0x1564346850902da) (w 0x17c4334857b10f2 0x1f5c3f78073101e 0xf3424284c50012 0x30a039c60d0906))) (q (q (w 0x104434d86cd012e 0x131c2658cbb0e2e 0x19a42ae86a68613 0x2143b8847b0542) (w 0x1f842748153029e 0x2418483cf0846 0x120c01583cd0c32 0x48411f8073090a)) (q (w 0xf3c18446a780ae 0xac09086190012 0x1e3c02b84850906 0x48411f80730d4e) (w 0xf3409084c509c6 0x14bc28440738906 0x15ec20283ef0b8e 0x156c3bd847b0542))))) (q (q (q (q (w 0x13a42f8814f010a 0xc241e7842310d6 0xac1e681210c32 0x54c00487ed0906) (w 0x15c242879b1036 0x5643af405780e6 0x31bc44b407382a6 0x64210800a847f)) (q (w 0xb8408a823f0086 0x2e23180ff01aa 0x199c005831d0f01 0x3fc1ca81450292) (w 0x131c2fd860d098a 0x2ab402b400b81aa 0x80a090c4c50242 0x118e07f823f82a6))) (q (q (w 0x1fb424280d50dc1 0x15e00480570242 0x222c1a480c31059 0x3e407e87550042) (w 0x1e6440c81530406 0x1e1a061c0d50fd6 0x1e02090c8b51652 0x147c34a452f82a6)) (q (w 0x35406186958be6 0x1c5c25a84c50012 0x1a8436984b3092a 0x30e2658057150e) (w 0x51c12f89d10061 0x48c0448397014a 0x64444580410e0a 0x3f43aa801100f2)))) (q (q (q (w 0x3a40a9820301f2 0x31f2018c7eb0f32 0x1a54018404186c2 0x131425a8487079a) (w 0x2c1a052c00900ae 0x5c091c6690586 0x29407180eb003e 0x121c1e680311652)) (q (w 0x12ac26280090186 0x2eca018c057096a 0xc417082e319b2 0x1d22018c057096a) (w 0x1c1447140a580f6 0x15a061c3930f92 0x10429442c3896a 0x1fec33d84ed0562))) (q (q (w 0xcd43348a2307a2 0x10624388030c1a 0x38407387890086 0x1c6c25584c501aa) (w 0x1e0c26584950966 0x243ea86af0fe2 0x15c01882c31006 0x288c3ba87fa85c7)) (q (w 0xcd41c9c0410cd2 0x3f43c480210612 0x183425584c501f2 0x132c24a84b30e36) (w 0x243ea86af0fe2 0xc402b82c31006 0x200c30683928d2b 0x8418484870e06))))))) (q (q (q (q (q (q (w 0x12cc38d84ab098a 0x1abc3f884cb092a 0xb0c40180090faa 0x1fea1c9c03100ae) (w 0x12041848029167e 0xcd402086691446 0x12cc265871b0c1a 0x1f5435787f1092a)) (q (w 0x10c16188030012 0x25ec08883930f12 0x54c25584c50d2a 0x15c3c187a305c6) (w 0x2ab440140418062 0x1fbc02b84c5096a 0x23aa018c0310082 0xa5410e40418202))) (q (q (w 0x15740fa82e38512 0x14a418684ea8613 0xb34243802d0cf6 0x1acc04382a9012e) (w 0x19a45118810861b 0x206430683390eea 0xc7618e87ea8727 0xe4c00481530016)) (q (w 0x1c6c18680d518c6 0x12542658a870966 0x15c25580310586 0x2ab43cc400b898a) (w 0x318c1c9800b0d2b 0xc3416184ab098a 0x132c54384b30e36 0x2e02b84950062)))) (q (q (q (w 0x13b4353c32518f9 0x288c15688110596 0xce41e886690cf6 0xce640c860d090e) (w 0x19ec15686a70595 0x1a9e24383d109da 0x22c357c1130439 0x1ace37581370262)) (q (w 0x2c25584c50671 0x243eb8675100e 0x1c6c18682c31032 0x12542658a870966) (w 0x13141c9803100ae 0x1c6c18682c30956 0xc42658a870966 0x1d52005c057092a))) (q (q (w 0xc7402082bd01ce 0x3fc0a983951176 0xb0c0058aad0fd6 0x2c34a8009098a) (w 0x1172005c2c3098a 0x1af40c3403182b6 0x8a411080ac863b 0x17d40c989988673)) (q (w 0xe441c5821c8727 0xd4408986908d2b 0x56c07f879b028a 0x206c3e984c506ea) (w 0x15746394375905e 0x1041af83ab04e2 0x118c07380e10eae 0xdd440d84dd0f36))))) (q (q (q (q (w 0x243f682c3110e 0x16521bac0570016 0x20142f9835701d2 0x1e6c65d8153061a) (w 0x125426584b3150e 0x221c00487ed00ae 0x2e1ba800b0586 0x2f1202bc0ef091d)) (q (w 0x2fa463042c38522 0xc36247848d0096 0x12121bac5df1429 0x5941dd446399c2) (w 0x1e642fd8383053e 0x21428841658f0a 0x165623383cd07be 0x58408480510149))) (q (q (w 0xaf424280d50f02 0x17ec1c186c705ee 0x29600487d70fb2 0x121406a86fb09c9) (w 0x1b1e25e8a768d23 0x123c07786910149 0x1e040b087ae814b 0x1e7c3eb87d90fd6)) (q (w 0xbc0b082c28dc3 0x11c40c87990706 0x11740b081648587 0x123c07782c30cd6) (w 0x11e00486e1008e 0x59633485830d25 0x15c3d5802f0f56 0x11c41688070f0e)))) (q (q (q (w 0x29425584b50dc2 0x97c05340478012 0x22cc0a288e708c2 0x1d243c081110cda) (w 0x424637807100f6 0x3543ec815b0712 0x175c44940a5890a 0xd445d783bf115a)) (q (w 0x12d43f587810cd6 0xe240ad80a50956 0x243ec848f01de 0x3bc34840a58016) (w 0x125c2ea40a7891e 0x33dc12fc68509f2 0x23544968487005a 0x21408480d50587))) (q (q (w 0x1e6464a88030552 0x3c4079867502b6 0x29c25a848f01de 0x11760058047014a) (w 0x325227cc59509c1 0x1a463c3867582a6 0x18ec2e682610fe5 0x17cc2c08475194a)) (q (w 0x135c26c8a7684c3 0xb8c2d185c88d27 0x18ec21983430fe6 0x17cc30685810c72) (w 0x12f408a897a8dc3 0x11bc23a8a770d26 0x1eac042855d080a 0x29400580a68df7)))))) (q (q (q (q (q (w 0xb0e15482c28eeb 0x59c2fc87b50dd5 0x2a1c44486fb104a 0x29416180d5012e) (w 0x3c4077860d0f56 0x12341ef848f02a6 0x1e1c09087f1010e 0x11c25584b5105a)) (q (w 0x11e22e87750016 0xb341658b5704bd 0x1c9c23640a5890e 0x53c6318423088a) (w 0x1214270848308c6 0x123c246804b09ca 0x3a406182fe8243 0x20643cc88030bf6))) (q (q (w 0x1f52061c7eb0f9e 0x97e3eb878119b2 0x3843c481bf1171 0x1fbc0a9820301ce) (w 0x266222ec0ef1652 0x212c2f983550316 0x11743c287830efe 0x30e07780c304be)) (q (w 0x1fac3cc86751005 0x2ca43ea435581de 0x23443fd445d8f02 0x141428384ed0ae2) (w 0x12ac2408c0f0052 0x11ec3b344638f46 0x1f9c283c405029e 0xf4433d80850aba)))) (q (q (q (w 0x19a42318487079a 0x123402583df066a 0xd5422e8b2901e2 0x12ac00484b50186) (w 0x11c005848f0242 0xcd665986408187 0x4c00e8019003d 0x1b8409184d709b2)) (q (w 0x1e0c231c77f0cd2 0x241aa845d0186 0x48425a84ab091e 0x21a2061c00b008e) (w 0x5d40c78a9f0f82 0xa5443981fb1112 0xbc10f838d0aba 0xd5604287cf1032))) (q (q (w 0x2244278808d07b9 0x11ec2998077017a 0x15542fc859b0542 0x22240a788730ef2) (w 0x54c33d8a870fce 0x3c416180d918c6 0x1fac3cc808506aa 0x12b41ef80ef0012)) (q (w 0x123c02584b3096a 0x11c09080c3091a 0xaec58a43558016 0x168c3f1821d146e) (w 0x1f244a6873f0b1e 0x19a466981650fc2 0x3bc3eb85fb0f3e 0x4843c084ab091e))))) (q (q (q (q (w 0x53c3f3445d8012 0x364637867b0eca 0x3c4161852f01aa 0x12d4077800908ba) (w 0x30c246848f0096 0xd5400580470242 0x10140a783fe88bb 0x157404283cd0e82)) (q (w 0x14be0258be887ff 0x59401746e1891a 0x121c1ff8085122e 0x12341ef80ef0dc2) (w 0x4dc14386ea87ff 0x1bee23b808d017a 0x11ae657846b0e7d 0x1c9e03b83dd07dd))) (q (q (w 0x1dcc150847b0df6 0x334c2ae846b0f7e 0x5340a780850cd2 0x19ec54387e71112) (w 0xb0c06a80d918c6 0x12ac1ef83ff01e2 0x1234247804b096a 0x2c02381210186)) (q (w 0x18fa1ffc45d06aa 0xa542c181fb0472 0xbc3a0c6690aba 0xd5425580ef0f0a) (w 0x123c1ff80850efe 0x117400580470242 0x2224235879088bb 0x3c41618c63150e)))) (q (q (q (w 0x30c1aa83ff08ba 0xf7c0258121096a 0x2c023848f091a 0x30e005848e808f) (w 0x80a161c1750a05 0x1e9a1aac48501aa 0xffe0b8816f1236 0x33da162c2c51031)) (q (w 0x121416680a5005a 0xcac65b40a5890e 0x327419286dc88bb 0x1ebe15e8c2a8eeb) (w 0x87216fc01905bd 0x12d4053484b86f2 0x56c64a879a9127 0x243f680c301de))) (q (q (w 0x30e0238805105e 0x225641781610f35 0x224c44387d311dd 0x243f6800b112a) (w 0x292452c047105e 0x206c154808701e2 0x225410180d5114a 0x2c449848f01de)) (q (w 0x30c02380090fda 0x17b42a9883a8187 0x182c3f648959856 0x2c24780ef0012) (w 0x229606a860b808e 0x11c30580e90f35 0x1c6c35382b28c17 0x121c214804b07c2)))))))) (q (q (q (q (q (w 0x22941868485095a 0xf7c40d889510ea 0x201424780ef091a 0x1fb400580c30c16) (w 0x292186c0470012 0xaa407882cb065a 0x123c246804b061a 0x30c023860b100a)) (q (w 0x2e7a005c8a50016 0xae40db87eb0be6 0x42403d80710e92 0x133424780ef02b6) (w 0x11e06a80090faa 0x190c03d80711759 0x17cc07481610212 0x123c3f5878101de))) (q (q (w 0x11c00484cd18c2 0x6d2023c0090faa 0x11c3ec40a5849e 0x1c82023c00b0012) (w 0xc2c18885d50a36 0x18043268cfd1396 0x175428d8cd48187 0x19342268c5c836f)) (q (w 0xb940db430b891a 0x113438b80c30616 0x121c246864d0096 0x121424784b90962) (w 0x6de0058601111a 0x26342ad828503f5 0xa441c2430b8326 0x2a148cbfd0786)))) (q (q (q (w 0xdfc425430d899a 0x1e642f9896a8623 0x12ac0778acd192a 0x2c0538893091e) (w 0x12e6023830d02b6 0x11c24780ef0d21 0x1e0a25cc4b9061a 0x80a305c7f102c2)) (q (w 0x11c186860b00ae 0xa040fc46918972 0x15642e2428183e2 0xa42353c7f9114e) (w 0x1e8c3c183510cde 0x200c023860b0fe2 0xc3434880d5036e 0x94c0da40478972))) (q (q (w 0x6d43698b18836f 0x94c36981b48973 0x194c4f58cf10a42 0x12d43f5825f06ce) (w 0x12c00481210966 0x2c023848f091a 0x148412984b88243 0xd9c32989eb089a)) (q (w 0x123c246804b0012 0xc3409041b58016 0x21cc48487908243 0x12e634a8c6884bf) (w 0x23fc54346918372 0x53466e87e68e37 0x12c07780c10406 0x484186848f091a))))) (q (q (q (w 0x325c0c283a88e93 0x13b4329859313fa 0x191c0d98a368753 0x13b42ea83a906d2) (w 0x10a407a82b3018e 0x1b3466a80c7895a 0x139c3f384450d4a 0x10a42568203029a)) (q (w 0x243a48485090e 0x123402580ef15c2 0x2c023830d091e 0x16ec28841b38242) (w 0x9a43f9894b0c82 0x17cc02088f115ce 0x1e6400f8085056a 0xf3444987850efe))) (q (q (w 0x3ac24284870956 0x6cc06a80e901c6 0xf7c24780ef0242 0x486005830d091a) (w 0x302a0d9c4ed060d 0x6d409042698326 0x682090c047061a 0x7d403b80bd0476)) (q (w 0x1fec627871a80ef 0x1fbc00487d5112a 0x123402583df01de 0x120c24784870182) (w 0xc1e090830d0016 0x243ea8481014d 0x14f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144296340689138473143709463432919091658756),(4,544992735355641897),(5,4649124500410815144021),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(19,1148544910854865062),(23,9408663730893022838934),(24,1148557006153785506),(25,103366240837765),(27,98967322140813),(30,125359158239381),(31,604186074354943536044875022504),(32,104465886945415),(35,36573917221508354666922036),(42,8191223664072585445536),(43,10134208599),(57,1318928),(59,315819923719697673369051389503997968785544),(67,47832447229959),(71,77078356124915427704283293),(75,15089828512194930057237),(76,887303695062114436),(82,10847144917140509089798),(83,3651133341582347428063148213960725),(85,77380661164105355031216285),(89,53199119357155448965939336),(91,1148524019999588512),(97,8194407954427653607581335641645115),(98,12027736554903840546822),(99,990892408962705055367586017387124928344039140887844433222548800593926),(111,2398355985748178935849),(118,5192928284427612464240964314349716),(134,495452590638030889),(140,9224371956933029240979),(143,69827377856572),(144,54708357927066548812030004),(145,9408979010358152175778),(154,7564052382712138514580),(165,572017632124346423),(174,1153061709118496958),(177,319793510184312853),(178,631425892711026211776493756566),(179,626473225010992263165352509525),(180,69825565777970),(181,69824827498575),(194,468429893160902701),(195,10773348923201055662084),(196,122105418783589787358388268),(206,810742502202318980),(207,314474553005990653243618181164),(208,1026919682631049348),(211,8389484629),(214,1135026966690889852),(217,468430992874053709),(218,299613529878627967729737932855),(219,10847185470977632165894),(226,9445881489759424290976),(229,819750800968704134),(230,1035923583082487942),(231,1035927981531652230),(233,110016861721360227189096492),(234,69827377356839),(236,468430992672546863),(244,454896551270432809),(245,25994192765705135744663556),(246,3837386668332997222408),(247,69825163092048),(255,9445881522748867059900),(257,92919471194260),(258,140203236565158),(259,9224227824150620070045),(260,37480611406061045989883948),(264,92919269843089),(265,1031430429688086685),(267,68724644380689),(268,9003038032051945513128),(269,761196308493156485),(270,102266259734690),(283,5132053815797784654234914101256263),(286,1071984268623061157),(287,92919269867668),(290,76471494859125663271723153),(296,30239925592079),(298,77380661420849020724936866),(303,8486326532153937985638),(304,77380587633865028164559010),(308,73753035326200002047811753),(310,9445881505701805949078),(314,981897982156111924),(315,14647106637931078631428),(317,139103590449316),(318,7748456756011550802067),(320,54408155911284314405404804),(321,1824013929413140486),(322,869296994543542434),(328,9445602263832808669344),(331,869296994543485073),(334,140754602934447),(345,2150183034105595744844755106979846),(353,743153319124181090),(354,9297839136966555172918),(360,15089914069593136472110),(362,103366241058964),(367,981897982156013608),(369,102266461036706),(378,68723436593188),(379,104465886920854),(383,1107989974220185750),(387,299613529878596441431693770804),(388,6862949995027451101320),(389,8449478080004202184840),(390,4464589504579193462869),(392,869299743725289634),(395,119687567144360528807575596),(398,14315123785353289572356),(410,5132068673496107718052764437422228),(411,1153061709319823535),(412,2951681734118866010120),(414,869298643609600157),(426,761196308022919253),(429,631425590922509368908993396908),(430,1135011022027219100),(440,1432213955031851062),(442,9224475523229704216733),(443,38085074311363111413989420),(446,1148524020670759074),(450,106115691282594),(454,1148544910854791304),(457,1031427681043259561),(471,463904850171043881),(472,32038895677780574549164076),(473,32040223973969267557703701),(474,14647097629632178044934),(475,1035947774888738918),(482,887298196832829572),(483,896305396087570564),(484,14631461010),(485,124804368744580),(494,125358017388676),(497,69827176489039),(503,574473699137772625688639185032),(505,9445881521099197178046),(507,58337644489923968843964578),(509,13355704407),(511,140198672515126),(512,35738288988177),(518,9261364533069216522436),(520,1837526928123871308),(521,923326993851793540),(522,135252682399907),(523,932334193106534532),(524,19647332235249081842475045),(525,986377388634980484),(526,9224218816401341038746),(527,119860593524899),(530,6308864032),(536,9335115478367811158180),(538,1153052362061488304),(539,1153060606586691772),(540,77380587606845629356540060),(541,7564052382712339865754),(551,617050326775963686),(558,454899300049502253),(561,9408979009256023203996),(565,9408979015304477073461),(575,1135037413527748780),(587,15053110685878018875453),(588,747666814557536356),(591,74357940935342691024781490),(594,139652943691931),(604,100616858026146),(617,1099008066954502340),(618,38085074455495893823635532),(621,90713400713236),(625,1148557008570138820),(629,3209981194294503047187),(631,468422192754098183),(633,15436906723),(636,761160020246716485),(640,58830852235332),(643,574464027288421771295565709345),(646,1062977070777794724),(649,21103644512121195802076228270145191940),(654,3800484172986658979881),(655,134152566628500),(659,122408203811973330150506500),(660,47832917008403),(661,5192923329947593612037680822288544),(662,633902378359536635932738773170),(663,3136266277794537988117),(664,38387232159441056772317225),(667,1071984270166769830),(669,125906229469331),(670,468412297619251205),(687,56630687481863),(692,6641575533349660557364),(693,1099004218327802025),(694,1643872141999194156),(695,631424986976067851716553605270),(699,1639370194458083372),(700,32039965697034233594298372),(710,105015844151461),(714,92914168946757),(715,1648378493358686254),(716,1648386740299874350),(730,3210048751039437512708),(773,98966851551284),(781,77378373754334914192621728),(782,1319612968828518444),(787,99516742271076),(799,1153060608667254972),(801,1098984424098644125),(805,33551602663466231138934790),(810,140203236565190),(813,68726725238869),(814,9408879935005714210835),(817,1153061708313116862),(818,125355601207437),(825,213856219611140),(826,99517144998038),(827,216055242866692),(828,28110661563314022130049030),(829,218254266122244),(830,1153027620096827559),(831,1751958533056086060),(832,222652312633348),(833,3318039),(834,224851335888900),(835,81919790981188),(838,125907236135081),(839,140754602934455),(840,824254950620340386),(841,1148540514217754688),(842,105015642783906),(845,3252501),(846,797227850733527078),(847,3318037),(848,3350805),(851,633897237842002364171157274676),(852,32039854985043497118449708),(853,3350807),(854,3186971),(855,783720904035377307),(856,3318043),(857,626464157218677832465591206033),(858,1040435979809554582),(861,3318049),(863,74357940741665912989597844),(864,3252517),(865,1148522920823586978),(867,76472712479359561232523328),(868,1153027619291414685),(871,1010197459141419755740418351126),(873,3350823),(874,1769972931565568044),(875,574473396352879371023644115080),(876,1783483730447679532),(877,1769972933713313868),(878,1819512527466643500),(879,1842030525603495980),(880,28412966877248269764976661),(881,572025878461669447),(882,1806001730732277836),(883,1148524020133937302),(884,574473396463276071850569334837),(885,1139514621251829917),(886,37480611406061045989908526),(888,67623992074276),(893,42041298004417267048426539611791171720),(894,69827377684559),(896,3219781),(897,32040223973969267557703684),(898,851279847053607069),(899,3318085),(901,3187015),(903,88255606532848564664836100),(904,3285319),(905,3318087),(907,1824016129241759820),(908,1153061708313116847),(910,224307217989731),(911,16912310364),(912,222108194734179),(913,3911115112128344326160),(914,3318097),(915,38552277396534929782225582266392912008),(916,1571814550109012044),(917,936835043887792261),(918,869298644079460514),(919,14757962780698666025018),(920,15053110685878018850874),(921,89618654216292),(922,139101979811997),(923,1153061707910340784),(927,140204712976574),(928,9408979009255486333064),(930,80273342496875),(933,1026900988382969956),(934,14905446628856040955950),(936,80273342496852),(937,864771401797632064),(938,1134987379439861884),(939,1143994578694602878),(940,80273342496854),(941,819735405523927094),(942,1035908187637710950),(944,544992186539229222),(945,657604719426961424),(948,563009333223759925),(949,1148555359436914863),(954,549913919243582615682515474374730478403590),(958,544996034964398118),(964,810728206269186100),(970,140204712976567),(974,68725584339004),(976,1148544913740587177),(978,1153060608197230779),(980,1148557008569802909),(982,1134990128218931324),(983,1040432130579153043),(984,127005338443912),(986,1108012515215138985),(988,1153027620096721056),(990,1031427681311695017),(992,544994935452770340),(993,68726255427661),(995,9445881510652762488994),(996,1148522920622260386),(998,9408979010355669147810),(1000,1148544912331382946),(1005,1139516821281816738),(1017,1139514621721690274),(1023,50583239761952),(1028,68726053888055),(1034,563000534983155748),(1038,77380661402821424854696098),(1044,15053020601238873088078),(1048,3837377668281373466665),(1049,262461424171356899302904479748),(1050,262461424171356899304313880582),(1051,119860593524856),(1052,100615448461432),(1053,8560329705973257527465),(1054,80273342496888),(1055,869298093988085922),(1056,9408663734191759048854),(1068,37782953708079374922121269),(1074,139100905971776),(1079,906210194384796718875747663942),(1084,1139536612960837796),(1086,633901773675207329297907171490),(1088,42540427923887284169272374888295268514),(1092,6912925775),(1093,846776247090651269),(1094,69827377741886),(1095,6383316631413488566420),(1096,8523332619641111781512),(1098,1040440377856041110),(1099,131401304367238),(1100,1071984270166614182),(1101,67624126308374),(1102,34088551882774),(1103,6936791011218812985484),(1104,10134519892),(1105,135802303979668),(1108,130300450209876),(1109,495453140528439366),(1111,9408695258289840373902),(1112,1148553160883421371),(1115,77380587633839737786450082),(1117,140200014921878),(1119,9335151507164830122180),(1120,9445881522748867313852),(1121,3837377684775725506565),(1122,572024229194113079),(1124,106115355779234),(1125,855770251199168654),(1126,387322213545590788),(1127,88519075414101),(1130,30240126828564),(1131,1153060608197492924),(1132,1148544911525945506),(1133,139104663568436),(1134,1098981675319402643),(1135,69824827482127),(1136,1153027620231151785),(1138,9445881513402212679855),(1140,9445881513402213130416),(1143,1139516820879065248),(1145,9445881513402145570985),(1146,9445872513898734067869),(1147,9445602261083559821469),(1149,9999908916),(1150,1098981675453816980),(1151,1842001935952134150),(1152,127005405552775),(1153,1153060606586618013),(1154,100617059377302),(1155,8781695141206178586793),(1157,855784546259771542),(1159,127554691555464),(1160,77380587534779238151790760),(1161,8523571262),(1162,9445881510650816422063),(1163,11342733448),(1164,9445872507302470000816),(1165,1148518522240155798),(1166,9335097462319832473764),(1167,1044930232648499336),(1168,8560158544446727987336),(1169,1153027620230996128),(1170,10134519894),(1171,1153052358101770376),(1172,106114214838408),(1173,1153060605781213341),(1174,32989040254996),(1175,88515048603696),(1176,69827377725500),(1177,571992890495352870),(1178,9371842310234642235534),(1179,74357940935341590908985522),(1180,563000534983155732),(1181,8523538502),(1182,1652879343401680972),(1183,33551602663466231273193518),(1184,15089936610131060293671),(1185,572008834085085206),(1186,2150079035656061487387155575750660),(1187,4685936913316963606569),(1188,9445881522749001547998),(1189,633901773896676362166604251298),(1190,77380661434355418943291554),(1192,51682415845445),(1193,32989040255012),(1194,17114259637),(1195,50582904119313),(1196,76473561146694288360972484),(1198,34088551882790),(1199,9408654726442077364369),(1200,3837386693623106936873),(1201,628940642424331266672850813070),(1202,626471413061253001856599474333),(1203,75566866777478066511241399),(1204,73753182904656193364131925),(1206,3837377660034230853670),(1208,571992890495377446),(1209,69822679752751),(1210,69827377668156),(1211,90713266470932),(1212,563017029335392309),(1214,77380034150470326601253037),(1215,14462814842529937571886),(1216,1148555905367113890),(1217,981897982156251301),(1218,14026506272),(1219,69827377856604),(1220,572025877857574965),(1222,1031430430090764457),(1223,74357424264358147300638888),(1224,8191210155471317213334),(1225,314473646127153998484904353836),(1226,68727664713805),(1227,127005875388591),(1229,1040433780048076967),(1230,9003042535651304448173),(1231,67623992074260),(1232,869299194305052705),(1233,3837386668333064380454),(1234,68726725247027),(1235,626471413061253009550160543838),(1236,631424986976139917556459077794),(1237,71939646596761015184359593),(1238,1148538865957093533),(1239,9335151507164830122148),(1240,1098977826827509908),(1242,13221142548),(1243,53880029634598),(1244,76473782561670214143615044),(1246,1148553160883396798),(1247,13221199957),(1248,9224227824150620070042),(1249,9445881522749001547966),(1250,30240126844950),(1252,69825163092000),(1254,139649251794984),(1256,113260906021007),(1257,8523260544995784310824),(1259,130300517253180),(1260,1044942874816946247),(1261,936841641964216462),(1262,8117553784115428565140),(1263,7010483410271739207822),(1264,68727664713788),(1265,292766963879641105),(1267,633902377658542324192136994978),(1268,38387453524891684802445374),(1269,572008833883758630),(1271,1153027620231045280),(1272,7674638264415596716168),(1273,66497856833787026402869393),(1274,9408915964908889538722),(1276,1098981675319574549),(1277,463926291520102436),(1278,38387490413869084560539692),(1279,1107994922022486151),(1282,74357424264358147099336872),(1283,9076838540034976899143),(1285,9445602264932722991264),(1286,8560104498502420471974),(1287,51682885427219),(1289,9335097462319832539309),(1290,9224227824150620029085),(1291,1148524020133937318),(1292,9076843046387409870919),(1293,1153060609606852796),(1294,38387232159450402621153321),(1296,124807187701924),(1297,1153061709118496990),(1299,68725181653069),(1300,9408911461862038323366),(1301,9076838516396282527879),(1302,8191210148874247389329),(1303,8412508017467434606692),(1304,125906229543045),(1305,9445881521099733713007),(1306,1107986125795221654),(1307,495453140528439334),(1308,1040435979809628310),(1311,1035953266741813289),(1312,1148524020133961878),(1315,609136625549358389139277070407),(1316,564567155771003225575670390932),(1317,8486529173794392449040),(1318,106115154362518),(1319,69827377872958),(1323,17614380569782094230370428678681182212),(1324,9445881522749001416894),(1325,454893802491289620),(1326,752191854459879465),(1327,869298093987987519),(1328,9408965480865357799581),(1329,74357498236005667501957255),(1332,6107603012),(1333,69825095966752),(1335,14831829024),(1336,37480611392548597437677612),(1337,8191210140627239051399),(1338,1026918033095172228),(1339,981897982156210240),(1340,247725470047715335),(1341,1144034165945630846),(1342,67405289081771745413832844),(1344,14831755284),(1345,1148524020469465248),(1346,869298094457880736),(1347,1837526928325255246),(1348,16912310332),(1350,38085074315869460290191404),(1351,8389484636),(1353,68725651243067),(1354,7674638254519052542072),(1356,69827176046639),(1358,1148524020469465245),(1362,3099395315889445421062),(1365,1153061709319749815),(1366,140204712902839),(1368,1139542110049312935),(1369,9408839382824302059682),(1372,247725470584791078),(1374,68725651152941),(1376,68725651284027),(1378,468430992672219143),(1380,486445941273698340),(1381,468430992672677920),(1385,9445881511203122577584),(1386,1157525168114368566),(1388,77380587498732848476881044),(1389,37480722140567033904218156),(1390,8523702366),(1391,69825297104955),(1392,69825297129531),(1394,141295700901952),(1395,9261089781600605954142),(1396,1153061707843354814),(1398,4464575992129231691817),(1399,1044943978355630216),(1400,69827176292384),(1401,572025876515348512),(1402,108312969494662),(1404,468396903785209861),(1405,1026940575633997924),(1407,1148555359436914878),(1409,319785261900906500),(1410,1148557009576755388),(1411,1148557007965880501),(1412,468400752277233669),(1413,3911173669917072728105),(1414,69826370846779),(1415,9445881522748866920621),(1416,463926290647785513),(1417,932341890627543180),(1424,1148553160413692070),(1425,14905446628855839596585),(1426,571992890025566240),(1427,9076843046387410460847),(1429,140204712566957),(1430,119860593524822),(1431,1153027620096893104),(1432,103912372674652),(1433,6752319076777224814644),(1434,562985691509088288),(1435,9408947493957323702462),(1436,2576128491365168170659189591752748),(1437,1139532215585316984),(1439,468430992873914404),(1440,3837386668332527419400),(1441,4095636594411230838790),(1442,563017029805285453),(1443,463926292258414633),(1444,1153061707843215536),(1447,14631444600),(1448,9261364528668149719208),(1449,6752310062980900307046),(1450,572025877991792695),(1451,454892702778163205),(1452,3689691126247949647876),(1453,1153060607526084765),(1454,1824027675187732556),(1455,292764215503298592),(1456,572024777003687974),(1457,131400163115070),(1458,34088820334630),(1459,68725785665568),(1460,46734411825169),(1462,3763487110841554223108),(1463,134153036538019),(1464,135802303979677),(1465,1135007167897313334),(1466,134153372082339),(1467,68726725247067),(1468,609136625549358428175966994566),(1469,33539064520742),(1470,1153060608667254845),(1471,105561505751093),(1472,69827377872990),(1473,66498484090639526938181777),(1474,9445881521099733713071),(1475,936844940499099788),(1476,1153061709118619823),(1477,562985690770808864),(1478,490950090522591317),(1479,31435871794158843363450912),(1480,1468220762757849127),(1481,4021840609817492029444),(1482,32946918347691286984171581),(1483,463906499438460975),(1484,1148553160413692102),(1486,563017030878896181),(1488,756685010942066728),(1490,1153060609606852828),(1491,1040432131183132807),(1492,9445777926760882086064),(1493,9408695262138332397718),(1499,33551602663459632861003820),(1500,1044935730206638215),(1504,62870636653085369849487496),(1505,1148518522441482390),(1507,9003056068993060610221),(1508,9003074085041173471396),(1510,9371702663459204046949),(1513,1035925232349929606),(1514,563000535318634528),(1515,52232909922324),(1516,56630687752199),(1517,463901001544704022),(1520,9076870068535266394319),(1521,1148545463832297679),(1523,67076786413621),(1524,3136189716049103593478),(1525,454899300049461268),(1526,1153060605781155997),(1527,140754602696873),(1528,17114341545),(1529,14610384314611744284750),(1530,140754602811582),(1531,2535563673971069091792498601279492),(1532,140204713099439),(1533,571992890830938160),(1534,140750441922748),(1537,47832447107091),(1538,9003042531802678108308),(1539,70126183859670450447646854),(1540,69827176546391),(1542,571992890495352854),(1543,234198726703366148),(1544,7563957791726800871560),(1546,14315123789751604518916),(1547,1153051262549876912),(1548,9445795942808591663279),(1549,8389304388),(1551,35738154827793),(1553,140204712960220),(1555,1148555359906676919),(1556,1148524020133838998),(1557,1040432131183288470),(1558,1108010315185176726),(1559,69827377872983),(1561,1031424932129833108),(1562,108312633983124),(1565,262474118076966323544475885574),(1568,9039706321523815121043),(1569,119860593524820),(1571,99515802632276),(1572,86321663098964),(1573,17614360193288141120020833650325110788),(1575,69825901289551),(1576,3209981195393813356548),(1577,1040435979809603750),(1578,9408911461862038323398),(1579,563017029805154349),(1581,314468809833471633321831620652),(1583,1044931332160127112),(1584,8389304340),(1585,1842018980395655174),(1588,12752183462),(1590,563017029805056045),(1591,87970997764241),(1592,37782842996086987567890448),(1593,1044935730676441223),(1594,15053110685878018891834),(1595,563000534513369133),(1596,47832447205383),(1597,1468229559052197894),(1599,8523538454),(1600,10256777048639016419346),(1601,69826371084375),(1603,262474118076930293647676858374),(1604,9482671414907495653540),(1605,86321663099000),(1606,30829305680793252013326340),(1608,8486529194685113376822),(1609,32038674249289996760563716),(1612,1639378441399214124),(1613,14905541226988472623148),(1615,572017631654699070),(1616,69826371051582),(1618,1153060608801571021),(1621,9445872504003733618864),(1622,454892702778335252),(1623,140203236311206),(1624,1044931881915957381),(1628,234199826416320516),(1629,1783483732931043404),(1630,1648378493358686257),(1632,1022421581635739802),(1633,720662262109503621),(1634,1107989974220185766),(1636,9408979019154983493822),(1638,69827377684542),(1639,127006345191605),(1642,32040297760945562395926534),(1643,1108016365720846502),(1644,139100503318685),(1645,982955826473883111824445194263),(1647,8523251546600273920150),(1650,179776997064803),(1652,292763115857453076),(1653,33551454949890504450523142),(1656,123315119551120140694773822),(1657,243207025671061508),(1659,3689731631706561101828),(1661,7305658333200229924999),(1662,69825297096763),(1664,382836208453361669),(1668,906210193720700407676339077161),(1670,4612172457768839995430),(1672,77380661285711338512613440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b842ae8507018d 0x1aac36980850096 0x1fec1f083cd150e 0x123c07783df112a) (w 0x1fbc24680a7090a 0xc3418380090faa 0x29e00580470242 0x11c05384cd0369)) (q (w 0x56c47740478016 0x193c65e83a4814f 0x1a544c8821c818f 0x8ac016870e8243) (w 0xc1e1968623059e 0xe4434a86eb0669 0x17a42ed85ed0602 0x36433d8bf2866b))) (q (q (w 0xea6243848301ae 0x1bcc061830706dd 0x2fcc36d87170d82 0x18044ca84810962) (w 0x2e0422683a904ae 0x324a061c48d0096 0x31b467e80d701b2 0x95c0618931090a)) (q (w 0x123c2468b810096 0x2c0048601111a 0x252a061c30d008e 0x1b8424343078f6a) (w 0xea61868047091e 0x15642bd85f10819 0x27f43294507974a 0xcac33c45119936)))) (q (q (q (w 0xf8421487170a22 0xe7c27345118096 0x193432985d10596 0x144466a8445089a) (w 0x10a42408ae1095a 0x58447745118096 0xe2e1c5858c8c8f 0x19e60208bb918e6)) (q (w 0x29dc07380e10836 0x53423784750406 0x16542ae84e7080a 0x245c1ef83cd0f0e) (w 0x3843aa4595810a 0x23bc01d87990d4b 0x119c273814d0406 0x15740fd8c73080a))) (q (q (w 0x21448b8085053e 0x3bc1ef83cd0b2a 0x2c247848d0a22 0xea4061830d008e) (w 0x206456a8bec8b2b 0x1e142468511100e 0xc34023800b091e 0x30e2ca83a90186)) (q (w 0x121418686e1091d 0x1212061c0470186 0x191c3ec459597d2 0x12d41d487eb0a22) (w 0x12343eb879f0016 0x11c3c0830d091e 0x11c2ca80090186 0xc34247848d0096))))) (q (q (q (q (w 0x25740db86528187 0x1b641b68cf0836f 0xb411386850cf6 0xb34165842919fa) (w 0x2b21d4c2a9090e 0xb22116c22d0446 0x1b640a8822d0672 0x237c1b6836b09ce)) (q (w 0x12cc5438cf1088a 0x1a435c848d0552 0x19ec3398689045b 0x3c41d480d9012e) (w 0xc3424681b5091e 0x11c00580870012 0x13b40b441b58186 0x108c63d83d50822))) (q (q (w 0xc3424684e1088a 0x36404b87090e2a 0xaa40da8483090a 0x30c023800b010e) (w 0x11e46483be8017 0x2c2b185671811 0x704292886c8187 0x5a62b285630346)) (q (w 0x5a40dac39505f1 0x21fc2fd80090fca 0x1ff440982b50186 0x5a417e42f98016) (w 0x2c3f2848f01de 0x69c005430d8012 0x218c06a8c048673 0x2d621d4c501090e)))) (q (q (q (w 0x35401582db0586 0x21fc3e281228587 0x1214214c4ab098a 0x21ec2f983a90586) (w 0x1f9420585610672 0xa9c06187fd0012 0x15942b385d50562 0x218a161c2f90016)) (q (w 0xea628083a90bea 0x1dac24287f313f1 0x21ec30685f30852 0x12441f2886d0672) (w 0x21fc3e282c301e6 0xa9c26282f90186 0x1ff42b285670baa 0x17cc13440c38016))) (q (q (w 0x69c1e8887b10c6 0xf344368b6d0aaa 0xb9c24683a90a4a 0x3c407985d5054e) (w 0x158c2078567091e 0x1ff417c80c30aca 0x30e004800b0fca 0x133443f85fb0369)) (q (w 0x204c00487e502d2 0x159c2ea82a70552 0x2600580c30aca 0x193418685fb10fd) (w 0x204c15385630012 0x15942b385d50552 0x1012004c00b0186 0x8bc1d8400b879a)))))) (q (q (q (q (q (w 0x27220b4c2570187 0x16dc29b41a7896a 0x9a60c7891c836b 0xb0e07c80fd1079) (w 0x14d2173c43b07b9 0x260453042f98b3e 0x157462f430d843a 0x64444587050673)) (q (w 0x243e580850586 0x44462082d88753 0x7e2205c2b901ca 0x19d2207c2890376) (w 0xea600487970752 0x1e5a214c4d7106d 0x7ea21dc4ab11ea 0x156428545018ab2))) (q (q (w 0x247410e45118af6 0x96c3f987bd1442 0x156c2cac1f703f6 0x1d6a366c193010a) (w 0x53c27246d381f2 0x1e403787548db7 0x1c3e07c874a8dc3 0x1c6e074870505a9)) (q (w 0x16560c9890f0b29 0x8723a4c04d16d9 0xb6416a82b70316 0x6d23dec7050f6b) (w 0x6d60e1890107da 0x124a3f3c3d1090d 0x2440043e187c2 0x26b441b43a98752)))) (q (q (q (w 0x1e403783ca9027 0x14ec2ac85950a22 0x288c43845958326 0x15f41eb850c9097) (w 0x10a626c84289127 0x168c0fc82630cc5 0x3b41a187f305c6 0x22561c782e281db)) (q (w 0x1bac17185a30d4d 0x1a9e30c87a3068a 0x1eb2452c2a91819 0x163c29b47ad81fa) (w 0xf6c64481fa914f 0x22b62ac807d032a 0x156c0ca83db0a19 0x22d601684869167))) (q (q (w 0x22e62eb85e30a1d 0x1da2369c0fd0da5 0xcb460d82c909fe 0x22f640b82a9096a) (w 0x11f45a748c781fe 0x195c32c85ef047a 0x63441e82bd05f6 0xe3463981fb09e6)) (q (w 0xbc14a80850aba 0x11b21c6c7cb0bf6 0x112c3a444f3829e 0x195e248848f05de) (w 0x32ec062c0c50919 0x231c1c688bc8cb3 0x19c416085f710ce 0x241d488830736))))) (q (q (q (q (w 0x17de45682c2871b 0x1d2606a823f0f2d 0xe342fb88ad9272 0x24441832d096a) (w 0x27fc1e3438d8752 0x22f60a9821a8bef 0xbba468c25b039d 0xc8c52f48d38346)) (q (w 0x238e1278a8c91bf 0x19b444248e785de 0xe3441580ef18fe 0x233c1aa48eb8012) (w 0x220c25a8885099a 0xe3441588eb0cda 0x15b42bb43558012 0x15b61c78990871b))) (q (q (w 0x231a467c9891109 0x301a463c3a90012 0x123c2bf84c50f8e 0x231c43388b3032a) (w 0x3f404287cb0aba 0x205c45288850586 0xea400480ef01fe 0x1f1e004888306aa)) (q (w 0x22b2463c9751109 0x220c25a83a9065a 0x2441587c70012 0x1f2c36487968f8f) (w 0x1f1c1aa8009053e 0x5b40b781f286ab 0x22b60d88c928f8f 0x2212453c3df114d)))) (q (q (q (w 0x19e441e48eb8cd2 0x54c101821b01c2 0x23b63cb867981fe 0xb9a478c55d0012) (w 0xb8c02e84050226 0x7ec0fb86eb0b82 0x20f44bb855d0672 0x80c10d80d501c2)) (q (w 0xaa463f80ef02a6 0xea43cb88f1102e 0x13d404287cb06aa 0x3bc63f42e78012) (w 0x120c5a7800a8673 0x19e2005c4ab097a 0x23c63cb855b8ab6 0x23e616688b519ed))) (q (q (w 0x3c40a9820301aa 0x205c1548c7f01e6 0xce4433879711e2 0xb9e00483a905ce) (w 0x314c15d89f51131 0x157c63182ca8673 0x1044372872f064a 0xd5430c81b30baa)) (q (w 0x6ce27683a90552 0x3c41b281af05e5 0xc9424b86850dbe 0x11741658b57090a) (w 0xaa41aa86190baa 0x1c0a179c4ed0752 0x1214001855f8966 0x1af2372c8f9090e))))))) (q (q (q (q (q (q (w 0x61c256810f0d5a 0x3c4064832b064a 0xb2c16684850006 0x23aa064c2a911f2) (w 0xb9e004835505ce 0xb2c166832b030d 0x318c3f386848d5b 0x6000855e8e5f)) (q (w 0xa1e14982870439 0x7442088c4f036d 0x1a141e783670752 0x121c1e886770d96) (w 0x6de63f80f101e6 0x6de0db84ad0909 0xa4e1b083651925 0x131c26581b31095))) (q (q (w 0x221455588170c1a 0x13141738355099a 0xc441541b38012 0x1cbc41440318f96) (w 0xc40d980f301e2 0x131c4428aab102e 0xea426284cd0996 0xc600482e706aa)) (q (w 0x160c10e41b3891e 0x157e25f86fa8753 0x24342c0ef0e91 0x19e40db88168df7) (w 0x2444287970aba 0x329421441b78df6 0x1834511859b0cf3 0x6261b081888e5f)))) (q (q (q (w 0xbc0428a810e81 0x1d0600487cb102e 0x157439782f310e1 0x241aa874101e6) (w 0x6dc32280ef05ce 0xe1430d41b78df6 0xa441a7833f05e7 0x1bee415861b82b6)) (q (w 0xd5401881b3036e 0xc600482e70f96 0x198c2f285ad1025 0x161c37583970cc2) (w 0x17c43e586390c7a 0x23c28841b38c1a 0x18342f885a11436 0x2302047c2c3032a))) (q (q (w 0x15b4375821d0b12 0x20dc04785f104da 0x54c0d984bf097a 0x131426688850f2e) (w 0x219c17387cb06aa 0x205a047c0090062 0xc443387970ab6 0x17fc46241b78012)) (q (w 0x219c1738355174a 0x6dc004808f0062 0x1bac1718c18811f 0xb8c60b41b7868a) (w 0x15642bd81b70f4a 0x156e25f84bd106e 0xb9c3e58355011e 0x243cb803110ce))))) (q (q (q (q (w 0x18e42c38428811f 0x156c30685f10366 0xd543cb808f110a 0xc443382e70f96) (w 0x1f2c1aa86fb0012 0x872018c2e70012 0x17b415d808f85f2 0x6ce2fe86950602)) (q (w 0x29ea173c5dd0951 0x12fc3634355897e 0x1b1e0b685108ab7 0x113a289c17b0a25) (w 0x140a227c10904e2 0x296237dc4ed02fa 0x117e306865f08be 0x14da3a0c111111d))) (q (q (w 0x160c1be47498b3a 0x204e50a821c8fcf 0x1f22414c1c70365 0x1f8a425c73f0b06) (w 0x1f9c460488f8c36 0x16742e148998e7e 0x18d4475c837169e 0x28544644635897a)) (q (w 0x28c10e48f1877e 0x2426079848e8147 0xd440b087cb0f71 0x245e004890d8f2e) (w 0x330a323c7cb0c8d 0xaf441e891d80f6 0x17f417b82fb0392 0x2db42038cf0929f)))) (q (q (q (w 0x422203c0d918c6 0x96c29b495b80e2 0x245e337891692d7 0x1712486c66f1219) (w 0x23642cd873f0fce 0x25be038883c8fcf 0x25d61ed819b0a1d 0x1c524bbc34f0709)) (q (w 0x25ee24280c518c6 0x16c42eb85db0a65 0x17fc0a683bf0c7a 0x327c32684e706be) (w 0x18fc66a844d088a 0x25ec25584b3095a 0x24ec24783df0096 0x305c4c145b1899a))) (q (q (w 0x142430788c907ae 0x167c48c49838a16 0x1dfc2a387db0f1e 0x24661a8853f0f02) (w 0x1eec4c5c5f1135d 0x5b40b9879f0a8e 0x14fc2d849918a7e 0x232448c45b1922e)) (q (w 0x245c4c885b1067e 0x56c1e145b1921a 0x68248cc29f0787 0x7cc65885c50af6) (w 0xcfc3ed899b0b3e 0xa7c3e38919069e 0xa140fc41a18582 0x6842d84919921e)))))) (q (q (q (q (q (w 0x260a0d0c9170a7e 0x17c450d87a50bd2 0xd443c845b18af6 0x14fc3f18a3f0b62) (w 0x6843df861b0f7e 0x21aa0d0c90d122e 0x16c43f38983979a 0x21aa4ccc53f1322)) (q (w 0x167c2a385c50af6 0x23243f387db0fda 0x26b619f853f1322 0x26624d7c5a91991) (w 0x1f1c30d4999935a 0x26ce29f89ad853e 0x14d2487c085121d 0x26cc4cc45a98b52))) (q (q (w 0x1f6c46488e49367 0x28fc2bd8a1b067e 0x239630687bf0a7e 0x26cc43a87bf111e) (w 0x68648689170342 0x26ce3fc85470fa9 0x24440a684ab1391 0x16c44d985f30a56)) (q (w 0x243448b853f1322 0x167c2e249118342 0x1f6c2bd89bb9192 0xcfc1a587a31366) (w 0x243448b853f1222 0x1f1c30d89118342 0x244448b853f053e 0x14fc2d88a3e9223)))) (q (q (q (w 0x1fec1a5888f0f7e 0x243448b89110f7e 0x23943f141a18342 0x6844d6899910ea) (w 0x68648689170a7e 0x80a447c99b1231 0x682472c0e101f6 0x16c443141a18cde)) (q (w 0x244629f87c50a8e 0x24443f287c50c35 0x19bc0d088770012 0x223e042888e9223) (w 0x218c2bd866f1375 0x1f6c44787e50a8e 0x1f14488834f067e 0x21dc004853f10da))) (q (q (w 0x147440b41a18342 0x1e5c495864704e2 0x147643b80310fd2 0x236c400815b0a55) (w 0x21dc018851d0a57 0x191e3e585b110ce 0x191c2ab851d10cd 0xc432385570a56)) (q (w 0x16c4433451d90ee 0x14ae29f87cb0a86 0x14ac3f487cb0c35 0x147633781a10a3a) (w 0x14ae3cf85b10fc1 0x235c21c84330b99 0x14aa21cc5f10af6 0x19bc004853f135a))))) (q (q (q (q (w 0x147400485450a82 0x99c2e2451d8342 0x2143ed857b1232 0x1e043bf878f050a) (w 0x1e7a295c351067e 0x14ac28e461b921e 0x242a085450a7e 0x68633781a1121a)) (q (w 0x286c25585e912d1 0x14762f8857b11ae 0x14ae08986111381 0x1f6c1a7837d135d) (w 0xc040e38812869f 0x11c454a46478bfa 0x454088808d106e 0x16c23bfc131026e))) (q (q (w 0x13f424345b18aae 0x204e00487c591aa 0x121c1e68a810a0d 0x17142cf87da911f) (w 0x243e3d288c8921b 0x1714307859d14ed 0x8e411884371436 0x13c4285803f0a12)) (q (w 0x208c41285f10af6 0x14fc0e885470a8a 0x25ec345822c886f 0x21c04b86770cf6) (w 0x8b606c80d7099a 0x1fc40048437104e 0x204c345c1a11056 0x147441185411223)))) (q (q (q (w 0x20ac3f880090a7e 0xa5425c49178342 0x150441281c103f2 0x214004853f0f56) (w 0x10e4237855a9233 0x15ec46b82e30b9a 0x1eac48c88230f4a 0x245c40387d90a7e)) (q (w 0x6844158009086e 0x1d261f587488873 0x242a089110fe1 0x314a46bc1a11056) (w 0x7e417183150626 0x21446b880713a6 0x10dc3ec853f0f56 0x242a088250872))) (q (q (w 0x141a46bc1a11056 0x156c6278a87137e 0x1e1c3458097036e 0x14fc3d58827111e) (w 0x2421b87d90fe2 0x208c2bd84391056 0xa02283c1a111ae 0x1bac1ac82890372)) (q (w 0x141c345c8070f0e 0x10e43d5857b1166 0x1f6404288d71046 0x6844158009086e) (w 0x166c65286928873 0x20bc306853f1446 0x68441580090872 0x1eac0db855a8a0f)))))))) (q (q (q (q (q (q (q (w 0x34442bd8a1b0f0e 0x141c41285411046 0x10dc3ec853f0c32 0x2421c882f0c1a) (w 0x16a20dbc1a11056 0x10de2fc821d1336 0x224221cc3d712b1 0x14dc2dc887d007a)) (q (w 0x1d4c1f681c31202 0x1ec43da80eb01c6 0x1f642f987ab010a 0x151c2a0882509ea) (w 0x20ac00481b70a7e 0xf60db88650342 0x29dc2cf846f0b85 0x286c3d2860f043a))) (q (q (w 0x25aa283c57b0f56 0x167c2e185c507e2 0x14241eb85070fe6 0x151441284f11426) (w 0x15ec2f9853f0f56 0x2ac41fe83088a0f 0xd0c14485c50b9a 0x142c2f48a1b0fe6)) (q (w 0x141c3ec819310f2 0x1eac01e88230af6 0x68441580090a7e 0x14d201ec1b70be6) (w 0x29dc10e899b0b56 0x1eac2f0860f0c22 0x1f643d586cc836f 0x151c116881287fb)))) (q (q (q (w 0x201a116c0090a82 0x1fc4413822d1232 0x20ac00485470fb2 0x68401e861915ca) (w 0x12c32589a6845b 0x24ec24784ab0966 0xf341ac848314d2 0x13c43c38509007e)) (q (w 0x209c0e88545104a 0x17c441580090a7e 0x68411688230af6 0x186401e8ae5099a) (w 0x171c1f889aa8a0f 0x1bac1a2859f0512 0x120c25586410f0e 0x14241e683d7036e))) (q (q (w 0x14fc3d584f104d2 0x15ec2f8882b0012 0x6de0d087d91046 0x269c25584f90905) (w 0x20ac004893b0a2e 0xf457284cd0342 0x208c2bd85f10c32 0x141c0db88250fb2)) (q (w 0x26fa1a2c1a1045a 0x5d404b8879150e 0xaa4164892d1112 0x6dc4128823104e) (w 0x141c3ec83450646 0x1a2c0d087f1045a 0x1eac4598085068a 0x1f6411688230af6))))) (q (q (q (q (w 0x291a0dbc1a10a0e 0x59c49d85e10bfe 0x1e1c43280d502a6 0xf457284cd090e) (w 0x15ec28483cd0c32 0x208c2a2882509e2 0x20ac004853f0a8e 0x8b60db85f30342)) (q (w 0x3ac07181b50ea5 0x1eac04287b10f6a 0x1504412853f0fb2 0x219441580091046) (w 0xf411681b70be6 0x8b40db83fd0342 0xfac440403d8342 0x1f2c307862d106e))) (q (q (w 0x18fc25e88ea8343 0x6de25e863c836b 0x167410e88370c22 0x8b648187cb0b3e) (w 0x1caa0d0c5e10341 0x20420283dd0142 0x1d241f5825b054a 0x12f45a788370b96)) (q (w 0x160c11681a10c7a 0x240c0da89030736 0x29ea0d0c03d0f2e 0x191a0dac59b0b3a) (w 0xe3c10e422d8d2a 0x1214203893a854b 0x3c4266890906ce 0x15440d0434598fe)))) (q (q (q (w 0xd6407f88288343 0xf763e587970dd6 0x205a1f8c28f13e1 0x5f41eec3dd12a6) (w 0x219c19185511002 0x1a544a741a18342 0x1e5c3e580ff02a6 0x454049883687fb)) (q (w 0x2cec203c131026e 0x4dc0a78a6e89f3 0x171c14d82350eee 0x54c27c846f0b3a) (w 0xf43cb84cd0b06 0x30b429c42358aa2 0x322c41c83ed0392 0x17f41fe823501ce))) (q (q (w 0x154433488850f2e 0x8d603d896e81cf 0x35409881090222 0x12ac1fec15311aa) (w 0x205c247834501de 0x5f443b851501ce 0x19a44428797099a 0x68401e880110ce)) (q (w 0x39c19183dc81cf 0x1544400886702fa 0x686334872e81cf 0x10721eec59d17c1) (w 0x18fc2c1821d0236 0x1e5c4818635106e 0xf743e585df0bb2 0x15442eb85db164e)))))) (q (q (q (q (q (w 0x20dc06a89dc8237 0x12ac481815311aa 0x46c40b83450f2e 0x5f401e88770a2a) (w 0x176c1ee888511b6 0x171208dc5510bae 0x167c17c834584b6 0x46c31b87970dd6)) (q (w 0x1f2c2ed85d70aa2 0x101c5158c8a8237 0x1f2c07f8153045a 0x176c1ee85df0bb2) (w 0xff2116c7970bae 0x8b440b8c7f01de 0x46c31786310f2e 0x219c0be81a1110a))) (q (q (w 0x39e2a880e711b6 0x107c08dc2070439 0x2aac1ca8bf909b2 0x1bea0d0c9030c1a) (w 0x150c56442078a86 0xff61b383ae845b 0x1bac1ac85a31299 0x10762d285c2880f)) (q (w 0x2aaa1a2c2670689 0x19a43cb89030852 0x107c2038796883f 0x107e44286690f96) (w 0xc9452b82ad0599 0x5f428283d10656 0x33ca237c54309da 0x12c2374505958a)))) (q (q (q (w 0x19a237c03d1276 0x11bc1674067829e 0x11be266848f02fa 0x11bc06c8505091d) (w 0x13b42a18877099a 0x219c40082e1083e 0x312a20fc0e710e2 0x2f6446a80d908ba)) (q (w 0x107c40b82a90356 0x2004433887102fa 0x39e01e80e710ee 0x1baa20fc2310b99) (w 0x17c430688c11712 0x107c285446f8af6 0x12f42f48b4f007e 0x15ec2f8863f0c76))) (q (q (w 0x8c4285441f8aae 0x107441b4505807e 0x2e9425f84bd169e 0xd64375803f0bd2) (w 0x1f2c2bd85f1083e 0x107607387970aae 0x107e30784bd0c81 0x17b410e86950641)) (q (w 0x1414147829b024a 0x28404080bb016a 0x20dc0a6814f0eee 0x12ac31584bf09ca) (w 0x107c5a785570f96 0x1422283c5f10af6 0x19042f4855b936a 0x155c2bd85f10a0e))))) (q (q (q (q (w 0x171c08a8b4e8a0f 0x96c13282671196 0x1a5407f830104cb 0x1bac01f85e30bda) (w 0x15ec2f8850706b2 0x1e5c26685570f96 0x99e01e8669110a 0x3fc2ab8c350a11)) (q (w 0x141e2f8857b02a6 0x8742d2825b0b8d 0x167634a8301142a 0x734038805d0015) (w 0x167e5b188848017 0x15ec11e81670a19 0x2c180835f0b3e 0x12fc41b859d0416))) (q (q (w 0x17a42f684f10c82 0x107c5a785070bc6 0x155c3e5857b0be2 0x54c07f80d5099a) (w 0x19a444282670f2e 0x178c13283348017 0xd64375803f0d2a 0x3fc0a9800b0c66)) (q (w 0x15ec2f8826701aa 0x2e3cb85570f96 0x672105c1a3114d 0x1c413d883d0e82) (w 0x54c0848c3500f6 0x3bc07888f901aa 0x205c1548c7f1212 0x221426687970016)))) (q (q (q (w 0x13d4400841d0cd2 0x27f2005c7e901ce 0x1ee328864d06c6 0x872073c38f0d85) (w 0x9962f48611164e 0x1e9c40d846f0f09 0xcd62a68bc884cf 0x1ad220ec4710169)) (q (w 0x11a4273446f8d2a 0x11c6340874c88d3 0x19042c486950235 0x121400084868237) (w 0x12fc31c40018dca 0x144c16445078b0e 0x8742c5863e8b13 0x234220458b8dd6))) (q (q (w 0x161c1eb84bf08ee 0x161e0bb82c888ef 0xf222cec39f09c9 0x259c19080d1094e) (w 0xe404c40d18576 0x26615a8a308073 0x1b4a1e4c61f092d 0x155c449449781fe)) (q (w 0x167e2a88748894f 0x14422d2c54312c1 0x5cc36345118be2 0x16ae2fa89748b53) (w 0xf722dcc5fd164d 0x17c428343dd8aa2 0x170e1128ada8a0f 0x26a20f6c54503d9))))))) (q (q (q (q (q (q (w 0xac4275461f8bf6 0xc36382830c89d7 0x1ef20e2c66d0389 0x19b43f3462b8a3e) (w 0x18be5b787b48c5b 0x1afa203c669080d 0x56c14846318a3e 0x59610681648523)) (q (w 0x2b9a106c1af1345 0xdac58646338bd6 0x157e041855e8c6b 0x1dfa31bc6690d4d) (w 0x17c408d463982aa 0x18ee56e89928237 0x191e2f9835711b9 0x16522d4c5f10b51))) (q (q (w 0x56c02a45958be2 0x18de1ab863680ab 0x46a325cadd19e1 0xd5c5b8411b8dd6) (w 0x1a4e1c788b68d17 0x18f431f86110751 0x9a410e43a98dd6 0x46e08d85e90c22)) (q (w 0x21dc018853f11d9 0x1f1440046118016 0x2c0188611102e 0x1bac587463d90ee) (w 0x19a42b6826d043a 0x1cdc44a866284db 0x17a4320463f8b42 0x12142bd85110956)))) (q (q (q (w 0xb2c166832302ea 0x18f443385f10552 0x184440b800b1002 0xf3420686408a23) (w 0x155c45f440d8956 0x18f666c87968c23 0x482353c8170a22 0x15e2090c695145a)) (q (w 0x20dc04a84430042 0x16f42c185810c72 0xb7456c85eb0c82 0x4dc0988665022a) (w 0xd5c2f988770956 0x3a40a98485012b 0x31fc07880f30f2e 0x1a9c27a88850a22))) (q (q (w 0x18bc207883c8af3 0x3a41ab888b11ba 0x15e42ae80850f2e 0x156a207c5110be6) (w 0x251c438455b89e2 0x1b343f4855b0af3 0x22142ab86a70f96 0x219c2bd85f3007a)) (q (w 0x9b2207c511081e 0x1e5c1ab89030852 0x19a42f987cb029a 0x183421d84e484db) (w 0x103c077826d0cd2 0x48a136c48f0a22 0x9b426287cb1502 0x1cfa091c511081e))))) (q (q (q (q (w 0x19a430683370d26 0x103e08a814484db 0x5fe1e8817f13f5 0x32e404a83d10905) (w 0x2c16080d502a6 0x123c07981230182 0x205c3cb8867099a 0x256442800b0c7a)) (q (w 0x1c2c22183e91275 0x152421c8739106e 0x155c27a851509e2 0x133424780f30af2) (w 0x15ec20f803d102e 0xf742f081668877 0x13c421c8509106e 0x107c2ab812301aa))) (q (q (w 0x2d0443841678af6 0xa4011843b02ce 0x48c1ab81531972 0x123c07985f30582) (w 0x1e5c31e8817099a 0x1fa4442800b012a 0x2562c7810c8047 0x1f2c18684290e31)) (q (w 0x240c5838b3b0b42 0x2c1ab86691656 0x198a005c7970046 0x1714261825d093a) (w 0x2e942bd855704c2 0x286c3f985a30f52 0x1072011c6690c1a 0x157c39341678142)))) (q (q (q (w 0x20e23d81550106 0x240c59d84290c7d 0x19a43e586eb0752 0xe5c33c866284c3) (w 0x9521d4c6690b46 0x175c214863f09f2 0xea437582611206 0x54c3e5860d0cd2)) (q (w 0x2c018853f01aa 0xc6091879710ee 0x22142668685091d 0x2e091800b0062) (w 0x1f8a018c7f30c5d 0x48e51f87e10a82 0x14fc243840d0909 0x1e3a12ac00b0012))) (q (q (w 0x98600487810a8e 0xea63f6854510e9 0x194c5f4839f133d 0x111422684e70c9a) (w 0x1334247893b0096 0x12cc2568cd4881b 0x1076247804b12f6 0x10ee266893b081a)) (q (w 0x24ec4f5820b0ca5 0x107c3cd420b899a 0x8e41ee843914f6 0x2c004853f007e) (w 0x17c42bd833509e2 0x269c226863a8987 0x17fc01e84cd1276 0xf7453d44f98c82)))))) (q (q (q (q (q (w 0x26e2288c5e10c1e 0x22a4c57b0be2 0x320c32685d117d2 0x1034247804b0a2e) (w 0x600484cd1276 0x17fc2a48ceb04a9 0x231407883570ca6 0x17c4408879106ce)) (q (w 0x123c49d804b0af6 0x10ea2adc03d099a 0x32e22afc4cd15ba 0x120c242897b0056) (w 0x98c2ed894b0956 0xf7c0258caf18aa 0x264429f848f091a 0x13142cd873f0a2a))) (q (q (w 0x48c30686691446 0x203a2bcc00b0012 0x82a2d0c7d70a8e 0x33644d9462f86ce) (w 0x2b74317843b0b42 0x145429f8261099a 0x2c01e80090246 0x2c00485791306)) (q (w 0x141447484c284c3 0x17c400580090a7e 0x141613084f10af6 0x284c3f982650a91) (w 0x15ec2f88509079a 0x15e627885b90bfa 0x130e26186690a09 0x130c11c85e10a91)))) (q (q (q (w 0x14241e68335007e 0x9842bd85f109e2 0x130e00580090a7e 0xd145d285e105f1) (w 0x147424187f30956 0x17c42788509079a 0x10e428843458af6 0x19a43cd83570a92)) (q (w 0x14241e684c3068a 0x244c8853f09e2 0x9842bd85f10016 0x12c2118b58868b) (w 0x123c24684e10182 0xac1e684e3098a 0x308c25584850906 0x2c00483450752))) (q (q (w 0x13e21a2c26109ea 0xcd428a821f0472 0x14241e684830956 0x9842bd85f109e2) (w 0x2c1a280090a7e 0x33541ab82368987 0x2b74247804b0f0a 0x24ec3178a690966)) (q (w 0x1454004853f099a 0x2c01e84830956 0x15e41a28509079a 0x17c427884c3007e) (w 0x14fc4c882610af6 0x1fea11bc00b0012 0x242268517083a 0x178c2f682fa883b))))) (q (q (q (q (w 0xf3411c85488987 0x130c284850b007e 0xfe2bd85f10c66 0xd9c40885450fad) (w 0x1074329835f007e 0x2b7449d82610a7e 0x8dc266848f01de 0x2c01e83450012)) (q (w 0x3541698254807f 0x9ec28485e30d7e 0x15ec2f889910a7e 0x133424780ef04c2) (w 0xfc00583450012 0x97c2a2878084f7 0x121c2a480d506ae 0x1864319827b079a))) (q (q (w 0x133424780ef04c2 0x2c1a28009046e 0x52c3eb425f807e 0x97c2ad85450a2e) (w 0x8dc266893b007e 0x2c01e8009068a 0x18bc2af403f84c2 0x4d20a5c0090a7e)) (q (w 0xf34088848701aa 0x24c22083d90826 0x4d62c18475097e 0x12f408a82e7083d) (w 0x160c09a8511036a 0x3bc26286eb0366 0xfb4248848d0f36 0x16e429a87d307be)))) (q (q (q (w 0x2429f87a11076 0xfc0e085fd0016 0x6d60e084b8826b 0xd6420f83550c81) (w 0xfc3cd81b50b06 0xfc0e0859f0f2a 0x4d42f485db02e6 0xa8423d8076826b)) (q (w 0x9241d5814f0ef6 0x6244ae81a3191a 0x11743408153010a 0xaa43cd80d701b2) (w 0x201440d8813010e 0x2429f886b10fe 0x25f421b407783a2 0xe3c62a84d705c6))) (q (q (w 0x19a439f859b1446 0x5bc29a41b58c1a 0x1dc2cd85f9036a 0x2c004853f007a) (w 0x8de09a8515007e 0xb8c10e858311e5 0x19a439f8bf9071e 0xfc005803d00ee)) (q (w 0x5cc2f181350a2a 0xf7c2484077846e 0x7040d9883b01de 0x21d209ac0090a7e) (w 0x2df20d9c86b0a82 0x13f41db82cf0b02 0x1eec20342378a82 0x8dc3c781650342))))))))) (q (q (q (q (q (q (q (q (w 0x2fa424384850956 0xe5422f82e10012 0x12c07784d70bf6 0x2aac262848f091a) (w 0x1fea0b2c00b0cd2 0x20a0d0c7f90a82 0x53c041ca4b0542 0x257464682490756)) (q (w 0x36422e86810312 0xaa406a879101ae 0x21b44088813010e 0x74429f85410f7e) (w 0xf400481a1007e 0x2b404142378016 0x2d6411082290846 0x120c04d82c900d2))) (q (q (w 0x1a5c3ba874d0d12 0x19ec3408673150e 0x35406b80d918c6 0x21c15480c9172e) (w 0x1eec407878f1112 0x59411b886110c6 0x6cc01f81d10a7e 0xf400480770342)) (q (w 0x14540a540778016 0xc041af86528107 0x14e429b85ed0b1e 0x24ec24783df01de) (w 0x2429f84cd0bfa 0x1fba064c1c10137 0x14fc041814b8c5e 0x1dc01f80c90012)))) (q (q (q (w 0x10ea041c00b007a 0x150411b886d05c2 0x1dc00480830342 0x25c20b2c00b007a) (w 0x218c000893b0a32 0x6840b2800910c2 0xf403b80090106 0xf245f340018016)) (q (w 0x25c24182c90e3a 0x121c09a881b0552 0x2c0c24740778a2a 0x364266862f1276) (w 0xf403b848701ae 0xcd40ba826909ea 0x17c42bd8509079a 0xfc27885a9036a))) (q (q (w 0x1de00580090a7e 0x1dc40281350295 0x9a42d4803d036a 0x14fc000803f09e2) (w 0x46a03bc00b0012 0x12ac611879b0d22 0x9a428483cd0906 0x15ec2f880090a7e)) (q (w 0x20e005803f0b52 0x152208dc0ff0985 0x1e6c34686eb079a 0x46c45d86950722) (w 0x20c2f485ed01fe 0x20e000803f0b52 0x206c4448097150d 0x12ac611887f10ea))))) (q (q (q (q (w 0x1dc00084870906 0x35c06c84708237 0x23540438b970592 0x21fc43a881b0552) (w 0xc8c4a98266826b 0x178c09a86691182 0xf3443c850902ea 0xfc004853f0236)) (q (w 0x1dc000857b0be2 0x20e041800b007a 0x173208dc085123d 0x4d61d68271130a) (w 0x19a446086370f05 0x17c427a8083100a 0x20e01f80010af6 0x2fa424282b3090d))) (q (q (w 0x103456e848f0096 0xf427a84cd1276 0xb3c0ba88788297 0x9542438323079a) (w 0x5962bd85f1007e 0x32320dac5170919 0x25c4329851904a6 0x52c4a1804b06ce)) (q (w 0x74400484cd1276 0x364005803d007e 0x20c000816501ae 0x54c47287888297) (w 0x1e0c329835f0082 0x1334004893b0a2e 0x1dc3fd88b30106 0x42bd814b0016)))) (q (q (q (w 0x146449d4001807e 0x43f7836713d6 0x20c0a587fb099a 0x1dc005803d0012) (w 0x1ec4074862a8003 0x20e042879b00ef 0x123425583df060d 0x42f9803f090a)) (q (w 0x288c26285f90e7e 0x14d20a5c60d0cd2 0x52c0b2c16f02e6 0x14fc041859b0bf2) (w 0x2401f80010be6 0x1ec401840838016 0x42f987d3010a 0x20e04180d5007e))) (q (q (w 0x2018c5f30061 0x166c2fc816504da 0x2c004853f0106 0x12ac47a84628107) (w 0x3b20a5c6690c1a 0x53c2628a4b00fe 0x172c23384e909c2 0x147c01882890b46)) (q (w 0x19a40a5848501aa 0x2429f80830366 0x17cc01f800b007a 0x26c00540318002) (w 0x20e018803f0382 0x18bc3c2808500ed 0x17cc01f80090a7e 0x2c01e80310002)))))) (q (q (q (q (q (w 0x15043c740778106 0x2466c80838f22 0x26e03b80010016 0x24ec28c86750f21) (w 0xd9c63f89eb01de 0x1dc266809b1922 0x2c01e80090062 0xfc2ca8001007e)) (q (w 0x166c51440018002 0x2e0b781730fa6 0x6400e80130795 0x17b415d84368063) (w 0x7043e48c53007b 0xb3c0c18832807f 0x5bc17e407797d6 0x9cc592409b82e2))) (q (q (w 0x17f404d846e81db 0x52e05081488137 0x2840a484550175 0x60e12e821c82cb) (w 0x20ea114c5c30a05 0x1da11bc3cb078e 0x181c24d40778e9a 0xaac165424989a2)) (q (w 0x9bc357814684ab 0x232212fc45708aa 0xd3c44c4261867e 0xbbc026849284cf) (w 0x5dc002426981e6 0xd8c591400582fa 0x1213dc3ad074e 0x101c48140058552)))) (q (q (q (w 0x19cc34c80dc8567 0xb9e0aa86b285a7 0x2572180ccf3091d 0x1232183c36d034a) (w 0x3ec3d7433f940e 0xcfe19f8652868b 0x1b7a05ac09d0169 0x14a450786cf049e)) (q (w 0x296c28980f11806 0x235449682270552 0xd3e0798a78844f 0x31a2113c2a9044e) (w 0x17c419a43558382 0xede15481e8866b 0xf2616782ad1549 0x2f6a206c09f115d))) (q (q (w 0x214494441d8552 0xa060dd82808877 0x5940a084a50291 0x234c29c4165813e) (w 0x118e26c829c88af 0x1b72238c38917e9 0x118c152449b86d6 0x1bb458442a597ea)) (q (w 0x2d1c2cc446385a6 0x1622252c747021a 0xaa41a78a0f06d6 0xd3c56f85128973) (w 0xaa450784b90592 0xa3c10e44b995ba 0x138e50782d289a3 0x1e8a27cc0ff1499))))) (q (q (q (q (w 0x1ca425d450396de 0x7a41e488308977 0x1ac08443c982fa 0x5ae0b584e68a0b) (w 0x5aa288cadd10fd 0x12c66a416b899a 0x592289c48d091e 0x3c413b428f851e)) (q (w 0x12ac191813484ef 0xd8436a41359436 0xf7c24584568a3b 0xd561ca835488af) (w 0x308a245c7130da1 0x4d6306857b026a 0x147e41285411045 0x15260e085fd1989))) (q (q (w 0x1d7a2adc0c105a5 0xdac328455f829e 0x128426045798c12 0x2f409b812d0866) (w 0x14cc4be821c8b07 0x17a430986150b72 0x19b42cd88d907e6 0x53c4f145898706)) (q (w 0x158c2a285248b2b 0x6944a245658aca 0xaa400282c88b43 0x170e223848c8b53) (w 0xdd22e5c1af146d 0x1740e543758bb2 0x2852304c5350a66 0x282a2f0c5e10bce)))) (q (q (q (w 0x9ac1cc462b84c6 0x1fd400087f684d7 0x1edc00087508733 0x6c00880170c67) (w 0x216c2a388528c6f 0x462146398fbe 0x9e45c5463b965a 0x11ec14d80bc8c7b)) (q (w 0x195402e82048c7f 0x161e198858680bb 0x1042180c4e30601 0x440544e3895e) (w 0x24410464d901a 0xc8c47d82d88cc7 0xc5429646658582 0xef4119821d1302))) (q (q (w 0xc561c189150782 0x8da296c2bb1191 0x7040fb8bb900f2 0x5cc29c4237868a) (w 0xa7c3e3467582de 0x1a164db86d48cf3 0x77a346c3e70e1a 0x5e60bc822d044a)) (q (w 0x1d1c17782af0da9 0x243468599158a 0x1a4619689528d1b 0x1cca19ac57b0669) (w 0x125c66f4693949e 0x1a5e1af83670eb6 0x1edc353c0090ea1 0x1abe00b80110036))))))) (q (q (q (q (q (q (w 0x1ace29f85470c35 0x440b8801b0d2d 0x1a4a0b8c16f002e 0x2a349c6af0d66) (w 0x1abc29f869302e2 0x5c008801b0ea6 0x18cc3e746938f7e 0x4400d858f0d26)) (q (w 0x5c3534633802e 0x1a4e29f80110036 0x14d42fe820b0eb5 0x4400d81710d26) (w 0x1edc0b9816f002e 0x17e466b41718f7e 0x1efc31981710eae 0x6c3a9817302de))) (q (q (w 0x186a0b8c0170022 0x1ecc004861b8a8a 0x5c63e5869302e2 0x286a30dc53f0c35) (w 0x7aa319c60d0cd2 0x7ae15480d701b2 0x1d621dac0d70769 0x5c008801b02e2)) (q (w 0x1a4e06b848482e3 0x5c008801b0eb1 0x1f2c30d80088d2f 0x140a30dc6970f66) (w 0x140e3d1834b0be6 0x148e2928b910a45 0x4b2292c4af16ed 0x6241d546978116)))) (q (q (q (w 0x290402c8a168d4f 0x3ac3ac46af856a 0x4043ac46b381c6 0x1ac3ac46b581f6) (w 0x1e43ac46bf80ea 0x7645c746c380de 0x1b405a41d989da 0x2d625a888680db)) (q (w 0x8941d646c78002 0xca42d04225845e 0x1394223846c8d9b 0x8ec01c446d89d2) (w 0x8ee47382ec8073 0x2322367c2191191 0xd2432183b9056e 0x59412d8cfa8da3))) (q (q (w 0x13a20b2c09d126a 0xeaa369c4b5144e 0x1682372c65309ba 0x58405546ed855e) (w 0xdac1b683b08157 0x1ee4146833c8763 0x123237dc6c902ae 0x1e0a385cb811432)) (q (w 0x1c360ad87a311ee 0x3cc226836d1685 0x123c2468b81111a 0x1c660008803099a) (w 0x9d41c386130cbd 0x2f8c5a4859b0396 0x15a42fc88d900ba 0x1c343f78719100a))))) (q (q (q (q (w 0x26cc2a287fb09e2 0x1e8c004853f0a8e 0x9d63fb81d11002 0x243a2b4c4751751) (w 0x34a386c28d0fb6 0x15f42694719857e 0x12340b1848e8e53 0x1cae3368a2282c7)) (q (w 0x1d9a1d8c3670761 0x1cbe233847b12ae 0x1c3239bc14f0755 0xecc242470d8cde) (w 0x24422047398906 0x5a45c0409187b2 0x223449883050c42 0xd3414041698c02))) (q (q (w 0x1bc006829f067a 0xd3626387388503 0x33f4354832f06dd 0x18043288b8104ae) (w 0xeaa1ecc7170df2 0xcf41dc42238446 0x1d0604e80b88e73 0x10023a4c66d15d1)) (q (w 0x56c101475f86ce 0x170e22285c28eeb 0x60e18982330305 0x8ce2ed85d71641) (w 0x1dee2fe83ed14c5 0x2f1a24fc47d093d 0x1dfe2a785f509e2 0xb623c1c47d126d)))) (q (q (q (w 0x28e2189c2b50626 0x17d40668313019e 0x23f40658a38819b 0x3342f78319063e) (w 0x17d415a84f10bfa 0x71c5e3821c819b 0x33400d85f509e2 0xad406582fc819f)) (q (w 0xb720e3c5fd019e 0x17d40cc850b0482 0x33406781c7011e 0xad427885fd0036) (w 0x1d6449d8756811f 0x33e0088017019b 0x33429c8059174d 0x13c42fe85ab0bee))) (q (q (w 0x33604780cf056a 0x1d5a067c16d0669 0x14e40e48759185e 0x13c42fe85ab0bee) (w 0x19d20e3c08f056a 0x17f406681c707be 0x33e06787ce819b 0x1fcc10e826501a1)) (q (w 0x17d415a85fd132e 0x3462788a130d2a 0x1dfc3aa810508dd 0x33406780d10b56) (w 0xf1a066c08f09e2 0x14cc0b781c90b56 0x23c27885fd0a6a 0x332067c59b011f)))))) (q (q (q (q (q (w 0x23e067808f0b1e 0x23a066c5f5178d 0x1cb44ce408f8a9a 0x1f7a067c5f50622) (w 0x1fda068c7dd0002 0x4163fa88010012 0x71e426800110b5 0x9342288495127d)) (q (w 0x2a241d286510c9e 0x18045ce842f0c32 0x16320e4c32d1262 0xbdc0fc824d8576) (w 0x155411b80851856 0x109c35442378382 0xeb41d386290496 0x30a132cbd51582))) (q (q (w 0x122c05240c3860a 0x10bc49e430587d2 0x18044988623018e 0x11443008625092a) (w 0x10da063ca4f111a 0x1412189c5e90c2a 0x155c218431981fa 0x5ce0b9816d0af6)) (q (w 0x29617680a505dd 0x109e44682571701 0x11c2218c113028d 0x17c421c44378cda) (w 0x11be2ab85688873 0x33a238c5d916a1 0x19ac13340cf86fe 0xdfe25f858a84cf)))) (q (q (q (w 0x1622245c66f0b61 0x158406145058bf6 0x13602683048187 0x482182c563176d) (w 0x150c0bc412182aa 0x97e22c825e82f3 0x9921eccadd07b1 0x15044344265951e)) (q (w 0xa14506453990e6 0x7042a483790622 0x33c0d943798cf2 0x14fc33c83790706) (w 0x1204374876886f3 0xeca240c32d079a 0xece2418485151e 0x1ca22b4c57109a5))) (q (q (w 0x1444289458987ae 0x196c5ca84828a23 0x102620484b10f3a 0x171c29a825b0c11) (w 0x265437e83b28b17 0xc8c2b8811e8b1b 0x6d60da8b808b63 0x1f2216fc43705bd)) (q (w 0xeca2f4c38902e2 0x2e3420445ef932a 0x102600484b10cb6 0xecc258cb8d130d) (w 0x21a42a387ea8bef 0x42e08582488c2b 0xcc408f822b12a5 0x180c24a86248493))))) (q (q (q (q (w 0x188e0008844892b 0x1614220466b90a6 0x3fc63744418126 0x19d655c81de8b0b) (w 0x1ba62a783db0a1d 0x195a394c0eb05a9 0x442346578a32 0x1b8e22586e28f43)) (q (w 0x112622484471701 0x242c2b5c56b0439 0xaec2b547a58986 0xaec3d2456b8bda) (w 0x16240d642fb85f6 0x103a3d2c5d90c26 0x1eae26b87a782a6 0x64c4c6828503e5))) (q (q (w 0x1ebe1878c74850b 0xbea31fc08b0c7d 0x32444142fb8bbe 0x5ac1cf88348193) (w 0x12cc650851106d2 0x1214674858f095a 0xf7c0258be90a66 0x23c401893b091e)) (q (w 0x3243f5861509e2 0x14fc43d85150bfa 0x220c44384cd0012 0x1a9410140c985c2) (w 0xd7c0a988bd0082 0x145c07787991942 0x1fac266893b091e 0x21cc44180090a8a)))) (q (q (q (w 0x1232020c8870192 0x18bc4f588730a32 0x14fc020881906ce 0x220c44384cd0012) (w 0xa7c36487988083 0x1f3c43985450fd6 0x200a064c8830012 0xc8c46484b90676)) (q (w 0x1fac3e783bd0782 0x82c1af815b1246 0x220c26680090a7e 0x23da064c8190192) (w 0x3243cc836982c2 0x221c3e78041105a 0x16dc52f8ca08083 0x58419e85330b1e))) (q (q (w 0x16e449d879907be 0x221c29f87cf0bfa 0x21cc27880410ce2 0x2430a87eb0a8a) (w 0x129c0d640c99106 0x4dc0988037022a 0x1c5422180c50956 0x364631832316da)) (q (w 0x200c11384b901aa 0x82c1b5861510f6 0x2429f854510e6 0x283c020867102b6) (w 0x2064247893b0096 0x221c26687eb0192 0x17d436840379106 0xd7c30a87cf006e)))))))) (q (q (q (q (q (q (w 0x14fc2a288730416 0x221c3f5815b0012 0x19c406488191106 0x14e201bc7990082) (w 0x7e40e182810dae 0x38407486e10eaa 0x123c077821b0406 0xdc14f879902c2)) (q (w 0x221c26680410ce2 0x220c004853f0f9e 0x200c26d81fa806f 0x35407080e90dc2) (w 0x220c004853f0f32 0xcac30e40419032 0xb41d683650d5a 0x121c0a7873709fa))) (q (q (w 0x20b43bc830311aa 0xaa414f82a105c6 0x220c00487cf10f6 0x1e62062c27103a2) (w 0x104062880301d2 0xba020c0d51032 0xb145dc8c730462 0x31617087cf0eaa)) (q (w 0x7ec14a8107005d 0x1f3c37080c50076 0xaf445d403b8a7e 0x24020803b01f6) (w 0x1c8201dc0371106 0x120c1e78be7172e 0x2a1c20887310db2 0xc94195867b0d02)))) (q (q (q (w 0x254c06b80d918c6 0x106154887b11aa 0x14a424885190099 0x13600480f11806) (w 0x62c40180870081 0x87417181fb02ea 0x1f3c26284c71162 0x166c2fc86450a7e)) (q (w 0x21429c87b1006e 0x1e62020c8830012 0x4de07780c9847e 0x4da0d6c03b091e) (w 0xec06441378076 0x65432a8c068193 0x3243d680fd00f2 0x10409b849107be))) (q (q (w 0x14fc17081ad0996 0x220c41680370012 0x22ec17d85388083 0x1f3c07f8355072a) (w 0x14fc08d40c98bf6 0x3141a285388237 0x14fc08d818d031e 0x10406488188237)) (q (w 0x10601b88830012 0x31414f819503f5 0xfc07d85390dc2 0x14fc3e7811b005e) (w 0x2ac1ae867c805f 0xa7c3368059039e 0x14e4042843b0616 0x279a017c02f0f9e))))) (q (q (q (q (w 0x1f3c14f866d0712 0x2401b8041005e 0x249c1ad403f9106 0xa7c336859b010a) (w 0x2429f802f007e 0x1dd402080371106 0x1822017c03b0082 0x13143d2876b184e)) (q (w 0x19545f183df091a 0x21cc2fc859b09e2 0xbc3f586150a8a 0x220c004853f006e) (w 0x184c26b8660805f 0xee08b812c806f 0x59201fc66d15a5 0x9c4280404189b2))) (q (q (w 0x3260ac8318818b 0x45e427802f10b9 0x46e121843f08fd 0x4de2ba8185023d) (w 0x59626684af02d1 0x1d3a0c2c4cd084d 0xa6c26841959282 0x10442bb865a835b)) (q (w 0x30c312421b8e86 0x15aa061c601130e 0x133438542278bbe 0x17f4278854f0fee) (w 0x8fe1cc8803100a 0x74411f89b30209 0x1e8c11b423f9002 0x8de07f823f0faa)))) (q (q (q (w 0x8dc15e81031235 0xfb4657423f8382 0xc22121c1c1046e 0x90c3c4818d00fa) (w 0x7043d1820f047e 0xf7c24987f680fb 0xc4c30f8907098a 0x155401e8bab01de)) (q (w 0x1e8c03e87c90382 0xf611b859b046e 0x20043ea85470209 0x17fc4ca403d807a) (w 0x13142658667069a 0xf7c3fa84b5091a 0x17f43fe859b0caa 0xe6440187f7046e))) (q (q (w 0x9d201ec03d0ff2 0xe5401e407d8cda 0x84457a403d846e 0x2f40fd83ef0072) (w 0x11ec4ed82a1013a 0x1fda01cc08502b2 0x53c1138b33034e 0x200c48280390ece)) (q (w 0x15140d083990faa 0x1e8c07f81050a7e 0x1fd401e87fb1002 0xf613284e88073) (w 0x63625b8b4509c1 0xe6440184b50fe9 0x83e01c860a8343 0x1a3a023c66f008d)))))) (q (q (q (q (q (w 0x1fc426688050cda 0xf62113c4c50072 0x18040c6862502ca 0xe417087fd0892) (w 0x59627083991006 0x7143ea807d0fe9 0x6841138165100a 0x1fdc10780390fe2)) (q (w 0x265420485128073 0x13342a286010dfa 0x1fdc1cc8105005e 0x1f543fe807d100a) (w 0x16d203ec8010fea 0xac32a816587be 0x121424187fb100a 0x15144d984b516aa))) (q (q (w 0x1fdc1cc8105005e 0x1f5440087ef0fea 0xd9433f41058072 0x1f408287f0838b) (w 0x17542588ce480fb 0x223407982e507d2 0x24ec0da848f0dfa 0xe43f78009099a)) (q (w 0x1fd425a86011002 0x4163fb83991006 0x248a107c57d0b8d 0x59420242278cda) (w 0x120c1e6802b0e5e 0xe43f787f5090a 0x1f42ae80850342 0xe45f887f08073)))) (q (q (q (w 0x1fdc082880500fa 0x17cc38686ce8073 0xf0c03ec29f0696 0x4163db834b0cde) (w 0x10ea0b2c7b70521 0x594396815b0c56 0x2cc441f41658f6e 0x1edc042855d1242)) (q (w 0x12d4336885f053e 0x59408281171086 0x17540d5871c82cb 0x19d20d0c0c105de) (w 0x2dc01c4237834a 0x129c34e846e847f 0x13c42a686088487 0x2812132c5f90b36))) (q (q (w 0xe213ac3c10a5a 0xd443c642818e5a 0xb1639f88548523 0x193a171c34b0071) (w 0xb961b381ab16c2 0xc3c32486df0f5d 0x17742f2863085f7 0x214c63c8b588607)) (q (w 0x12d424187690856 0xc2615480d701b2 0x6ac2ff8aff10c1 0x1b7c60184c50342) (w 0xd941b082d30602 0x10642c3834f06be 0x254c01482a910c6 0x6865aa886b125a))))) (q (q (q (w 0x3742948365062d 0x61c36286c10d3e 0x9a4180430b8052 0x8841d684dd04d3) (w 0xc240d0830b18ee 0x254c01482a910c6 0x6863118869125a 0x1d2a184c0fd0e1d)) (q (w 0x44410e8afb0082 0x232c0a48113022a 0x22c18481550f76 0x2d544354041811a) (w 0x1a540738823101e 0x21a2187c7bb070a 0x50a189c62316aa 0x2bc23243178612))) (w 0x9bc0588464815f 0x58c86b0b5a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,17614035657403322253988199937570127876),(4,66527433515093),(5,127558852305022),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,85771705958532),(17,1148557008569802914),(19,1148544910854865062),(23,138546787311701),(24,124809201172684),(25,103366240837765),(27,1153061708849963198),(28,1474612),(29,56826413324833400558870668),(30,37782326469233576046460960),(31,9408884439712974512304),(32,4624859854303197916408677621858404),(35,76471679389625042964070560),(38,36573216159660210968133651),(42,999905232430735528),(43,10134208599),(46,140203236565127),(51,9740173623036968222724),(54,936836693155217543),(57,1318928),(59,1000287592003342115796875902982),(61,314473646016437503046470606892),(62,1139516820744970402),(65,1035953269090754665),(67,47832447229959),(71,127008962437301),(72,8707854109071897763973),(74,1076416942568824873),(75,15089828512194930057237),(76,125906363785349),(77,127005875339414),(81,837764099563708551),(82,88859811125191751070040070),(83,139101174423714),(85,9445881489758954471581),(87,589326561720673461737276678281),(88,2542587157772107609996960159888038842751500388),(89,53199119357155448965939336),(90,1144052852273684565),(91,1148524019999588512),(97,38388006873149258003284014),(98,1031417234407358513),(99,38388006936220543641698364),(100,9933299847),(102,1044961022799421613),(103,8449478085502700003490),(104,16979918888),(111,2398355985748178935849),(115,140200551743650),(118,571992889958408224),(130,139101174407254),(133,85233956170207278378991634),(134,495452590638030889),(139,2064508),(140,9224371956933029240979),(141,138554371768461),(143,69827377856572),(144,67102135271651103778979985),(145,1035953269896061033),(154,77380661434352123494539296),(155,4686036001857030864941),(165,8191286718314249896081),(174,1153061709118496958),(177,423386198359572501),(178,106115020169302),(179,932333093527847048),(180,38388006936216147407142964),(181,69824827482144),(184,1573027),(185,16980418723),(188,463926289976598566),(191,463926292660953093),(193,105016045478050),(194,69827377684527),(195,10773348923201055662084),(196,14905446628856175190060),(198,68727664787533),(202,13540410107939457957927),(206,810742502202318980),(207,314474553005990653243618181164),(208,68912461458697510604693557),(211,572025877991956512),(214,102266460979345),(217,9371981942711529709673),(218,4686036002406920863831),(219,77380587633871626173907101),(226,117571946960034927953240108),(227,2072696),(228,4686036000755103023157),(229,819750800968704134),(230,1035923583082487942),(231,1035927981531652230),(233,110016861721360227189096492),(234,69827377356839),(236,3837386693622905561120),(244,454896551270432809),(245,25995041347460474903633926),(246,4464575966839121977352),(247,69825163092048),(255,9445881522748867059900),(257,92919471194260),(258,140203236565158),(259,486445391383273513),(260,37480611406061045989883948),(261,8560329651539981877303),(262,468430989786751023),(263,8781695140107338227888),(264,92919269843089),(265,1031430429688086685),(267,68724644380689),(268,9003038032051945513128),(269,1010196854899893411803036221484),(270,102266259734690),(273,292768064733552672),(274,59927746158624),(275,1148524020603625632),(276,2515276312909971341079932716826660),(278,486445391383175204),(281,140204176105638),(282,9799016568),(283,3837170492802037260324),(285,311992928795593608199726792726),(286,1071984268623061157),(287,1148524018724503604),(289,9445764402760879775782),(290,76471494859125663271723153),(292,572025875844210733),(294,860288146155643045),(296,30239925592079),(298,32989308690452),(303,4239536171769933726358021562695837),(304,1139516821281841314),(306,9408879935012090527912),(307,9408979022453518377122),(308,28412966872745219692077060),(309,9372022455321329352886),(310,1148557008704020642),(314,5192905994554511962463921920819360),(315,1787976884513071108),(317,122106193731489567527477280),(318,7748456756011550802067),(320,869298643609600052),(321,1824013929413140486),(322,70126147015728496335175842),(323,837766848812695697),(327,76773800096494868011032712),(328,139101174472790),(329,262462935697606831460076011524),(331,869296994543485073),(334,140754602934447),(338,1153061706232332450),(345,77380661434337277001351325),(353,10134519928),(354,1148557005951909974),(360,15089914069593136472110),(361,378313914779222020),(362,103366241058964),(367,9408821374473777512488),(369,139101174472756),(370,4685968447310448222249),(371,76472675441733133644497041),(377,77378373736312819101745312),(378,68723436593188),(379,104465886920854),(380,9076843046387410395302),(381,37481238784529428497416236),(383,1107989974220185750),(384,3468379745205874638852),(385,950360138837049492),(386,4095636594410358423596),(387,571987392802971689),(388,125354460086372),(389,17614299400537457159210365072647168021),(390,9408654724793481052317),(391,8412575579706772717655),(392,869299743725289634),(393,8412287309745651982391),(394,633902377732338309335967088800),(395,68916962793063202304327780),(398,14315123785353289572356),(410,139103724937380),(411,1153061709319823535),(412,631419546256333135290557579426),(414,869298643609600157),(415,609136323133165828765366542398),(423,391843407506776071),(436,1153027619761176733),(440,1432213955031851062),(442,1103486374928408733),(443,38085074311363111413989420),(444,477902588124366960081593376873),(446,1148524020670759074),(447,77380587431177754084917405),(450,106115691282594),(453,105015642824869),(454,32947139744644019507281964),(457,1031427681043259561),(468,9371981909726180876393),(471,463904850171043881),(472,38387305766268418042265644),(473,37782621626152553066119244),(474,1787975784867209222),(475,454896551404675113),(482,887298196832829572),(483,896305396087570564),(484,257522056647699677509469937670),(485,124804368744580),(492,314474552378742799696000426038),(494,135255434215631),(496,463922444504784918),(497,69827176489039),(503,574473699137772625688639185032),(504,936844940499099784),(505,9445881521099197178046),(507,58337644489923968843964578),(509,13355704407),(510,4685936901221664596009),(511,140198672515126),(512,35738288988177),(515,9408978992213727133853),(516,563016479982411861),(517,846776246285287571),(518,9408695258289840373905),(519,8191340761509778399382),(521,923326993851793540),(522,135252682399907),(523,932334193106534532),(525,986377388634980484),(526,463901001746030614),(527,9335151509363181977757),(530,6308864032),(532,140202699489400),(536,8191210155471317213326),(538,1153052362061488304),(539,17114456257),(540,1139538264443338957),(544,8117504253867792375965),(551,53500871151672242982952998),(555,4990047236500343779694526687797298),(558,454899300049502253),(559,9445881522749001294014),(561,1382790499314140938769099379110151792411951110),(564,51682348367889),(565,9408979015304477073461),(566,1513260057431900176),(568,1130528863346401448),(571,1139536613564719249),(576,574473393843658247406673633301),(581,1139536612759666850),(586,68725852823612),(587,10134519862),(588,747666814557536356),(589,122106193731488467680346156),(591,74357940935342691024519315),(594,118479379365666524575940649),(595,15369609380),(605,37480611536681379847323724),(609,124807321936022),(617,1099008066954502340),(618,38085074455495893823635532),(625,15053106172380773466188),(629,391843405895991315),(631,468422192754098183),(633,12396576851988689985569),(636,12953510054),(641,139101174259764),(642,9408884439711967797410),(643,9445872513899338244253),(646,1062977070777794724),(649,32040297778966558713430092),(654,118780872779649556926545964),(655,8486529200182671515712),(657,98531513050719486512644174),(658,8389492827),(659,122408203811973330150506500),(661,9334908288592877379741),(663,3136266277794537988117),(664,38387232159441056772317225),(667,1071984270166769830),(669,125906229469331),(670,468412297619251205),(676,1040435979809628329),(685,378315014492176388),(687,85771571175457),(690,544994385696464934),(692,1099005318040944749),(694,9408839379524223475862),(695,631424986976067851716553605270),(700,69825297080375),(705,5111632738773631978111855227928712),(706,100616052572305),(707,562979093835259945),(708,134155922612429),(709,4990062093292194452270971035762856),(710,314474553411805511517530153045),(714,35738154770449),(715,1648378493358686254),(716,1648386740299874350),(718,423388946870296637),(719,15503843494),(720,262460819782225059435908317188),(722,463926291520200745),(724,17614035662355989179312936250324959236),(725,1044961022799421573),(728,130304812507261),(732,1044962122311065775),(737,5839134799),(741,4058752127208975163439),(752,1112493574183149725),(756,140200551833772),(759,37783433318921693152583758),(763,314474552784580183114539188300),(776,1139544861513105604),(781,1335399),(787,99516742271076),(790,9408979015856448610466),(792,9076897063191639670932),(793,140204712960188),(794,69826370822199),(795,2072739),(796,125355600715862),(797,139102852333772),(798,562985690569449504),(799,779210707002597512),(801,1098984424098644125),(803,139100368904339),(805,15053115172981817532478),(806,16980033590),(810,140203236565190),(811,2129868431410723715891493056167940),(812,980547042479488931369635643398),(814,9408879935005714210835),(817,864757655888633920),(818,1098977826826780733),(821,16980410468),(825,213856219611140),(827,216055242866692),(828,127556302217379),(829,218254266122244),(831,1751958533056086060),(832,222652312633348),(833,3318039),(834,118780872928263945979265062),(835,81919790981188),(837,139104798285981),(838,94295447471459179536552369613503823436279214114177062),(839,140754602934455),(840,562985691240636452),(841,50583239565331),(842,105015642783906),(843,56825896815999337094086801),(845,3252501),(848,3350805),(851,122105418783585388640698400),(852,32039854985043497118449708),(853,3350807),(855,1148524020133961863),(856,3318043),(857,99515802632278),(858,100615448461398),(861,3318049),(863,80274080735318),(865,92918531563606),(867,1143983580826493013),(870,20771337520602607069576071153784602628),(873,68725181620256),(874,1769972931565568044),(876,1783483730447679532),(877,51683221053457),(878,1819512527466643500),(879,1842030525603495980),(881,69827377619015),(882,4685968441812890140720),(883,1148524020133937302),(884,9003051565393433100421),(885,1139514621251829917),(886,262459912940286395874350874628),(888,67623992074276),(893,140750441693341),(894,69827377684559),(896,3219781),(897,32040223973969267557703684),(898,851279847053607069),(899,3318085),(902,1139536612759576738),(904,3285319),(905,3318087),(907,1824016129241759820),(908,7748474768760792842387),(909,815247201072857245),(911,16912310364),(913,3911115112128344326160),(914,3318097),(915,38552277396534929782225582266392912008),(916,103366241058949),(917,1148555359436914881),(921,89618654216292),(922,139101979811997),(924,58337681351883070110957725),(927,140204712976574),(928,7674638256168252833927),(930,80273342496875),(932,1148544913472233662),(933,1026900988382969956),(934,14905446628856040955950),(936,80273342496852),(937,864771401797632064),(938,1134987379439861884),(939,1143994578694602878),(940,80273342496854),(941,819735405523927094),(942,1035908187637710950),(943,571992890495279121),(944,544992186539229222),(945,657604719426961424),(948,563009333223759925),(957,1044962122311065735),(958,544996034964398118),(959,127008962420909),(961,74357940935341589365407891),(970,140204712976567),(974,68725584339004),(976,139103656788055),(979,999919526551462038),(980,1148557008569802909),(981,1148538314254688406),(988,1153027620096721056),(992,544994935452770340),(993,68726255427661),(996,1148522920622260386),(998,9408979010355669147810),(1000,1148544912331382946),(1017,1139514621721690274),(1023,50583239761952),(1028,68726053888055),(1034,563000534983155748),(1038,77380661402821424854696098),(1048,3837377668281373466665),(1054,80273342496888),(1055,869298093988085922),(1056,9408663734191759048854),(1061,9408979018605227597986),(1068,37782953708079374922121269),(1079,906210194384796718875747663942),(1092,6912925775),(1094,69827377741886),(1099,131401304367238),(1101,67624126308374),(1102,34088551882774),(1103,6936791011218812985484),(1104,10134519892),(1105,135802303979668),(1106,571992890495377430),(1108,130300450209876),(1109,495453140528439366),(1110,2150190451166623586725043672072196),(1112,1148553160883421371),(1114,46731727372293),(1115,77380587633839737786450082),(1116,1112516666678870180),(1120,9445881522748867313852),(1121,3837377684775725506565),(1123,1143983032882602044),(1124,106115355779234),(1125,855770251199168654),(1126,387322213545590788),(1127,9371509005374275985461),(1128,1035927981732978822),(1129,91812912316438),(1130,30240126828564),(1132,1148544911525945506),(1135,869291495843684413),(1136,1153027620231151785),(1137,38085074315869460290175015),(1143,1139516820879065248),(1144,5192915886892151724596410553991325),(1147,9445602261083559821469),(1149,9999908916),(1151,1842001935952134150),(1153,1153060606586618013),(1156,51682885427207),(1158,5192923327529889717900547305373858),(1161,8523571262),(1165,1148518522240155798),(1166,87971467542661),(1170,10134519894),(1174,32989040254996),(1175,88515048603696),(1176,69827377725500),(1177,571992890495352870),(1180,563000534983155732),(1181,8523538502),(1183,33551602663466231273193518),(1185,572008834085085206),(1188,9445881522749001547998),(1192,51682415845445),(1193,32989040255012),(1194,17114259637),(1197,87970997764231),(1198,34088551882790),(1199,9408654726442077364369),(1201,628940642424331266672850813070),(1202,626471413061253001856599474333),(1206,3837377660034230853670),(1208,571992890495377446),(1209,69822679752751),(1211,1139516821416157346),(1212,563017029335392309),(1215,14462814842529937571886),(1216,1148555905367113890),(1217,9371972902526926135401),(1219,69827377856604),(1220,572025877857574965),(1221,1139538264443338916),(1223,74357424264358147300638888),(1226,68727664713805),(1232,869299194305052705),(1234,68726725247027),(1240,1098977826827509908),(1246,1148553160883396798),(1249,9445881522749001547966),(1250,30240126844950),(1252,69825163092000),(1254,139649251794984),(1256,113260906021007),(1259,130300517253180),(1260,1044942874816946247),(1263,7010483410271739207822),(1264,68727664713788),(1268,38387453524891684802445374),(1269,572008833883758630),(1271,1153027620231045280),(1273,66497856833787026402869393),(1278,38387490413869084560539692),(1287,51682885427219),(1290,9224227824150620029085),(1291,1148524020133937318),(1293,1153060609606852796),(1294,38387232159450402621153321),(1296,124807187701924),(1299,68725181653069),(1303,8412508017467434606692),(1305,9445881521099733713007),(1306,1107986125795221654),(1311,1035953266741813289),(1312,1148524020133961878),(1316,564567155771003225575670390932),(1319,69827377872958),(1325,454893802491289620),(1326,752191854459879465),(1332,6107603012),(1333,69825095966752),(1336,37480611392548597437677612),(1337,8191210140627239051399),(1338,1026918033095172228),(1342,67405289081771745413832844),(1345,1148524020469465248),(1346,869298094457880736),(1350,38085074315869460290191404),(1353,68725651243067),(1356,69827176046639),(1358,1148524020469465245),(1366,140204712902839),(1369,9408839382824302059682),(1374,68725651152941),(1376,68725651284027),(1378,468430992672219143),(1381,468430992672677920),(1390,8523702366),(1392,69825297129531),(1398,4464575992129231691817),(1399,1044943978355630216),(1400,69827176292384),(1401,572025876515348512),(1402,108312969494662),(1404,468396903785209861),(1405,1026940575633997924),(1407,1148555359436914878),(1410,1148557009576755388),(1412,468400752277233669),(1413,3911173669917072728105),(1416,463926290647785513),(1417,932341890627543180),(1425,14905446628855839596585),(1429,140204712566957),(1430,119860593524822),(1431,1153027620096893104),(1432,103912372674652),(1434,562985691509088288),(1435,9408947493957323702462),(1436,2576128491365168170659189591752748),(1439,468430992873914404),(1443,463926292258414633),(1447,14631444600),(1449,6752310062980900307046),(1450,572025877991792695),(1451,454892702778163205),(1452,3689691126247949647876),(1453,1153060607526084765),(1454,1824027675187732556),(1455,292764215503298592),(1458,34088820334630),(1459,68725785665568),(1460,46734411825169),(1462,3763487110841554223108),(1465,1135007167897313334),(1466,134153372082339),(1468,609136625549358428175966994566),(1469,33539064520742),(1471,105561505751093),(1472,69827377872990),(1473,66498484090639526938181777),(1474,9445881521099733713071),(1475,936844940499099788),(1481,4021840609817492029444),(1483,463906499438460975),(1484,1148553160413692102),(1486,563017030878896181),(1488,756685010942066728),(1504,62870636653085369849487496),(1505,1148518522441482390),(1513,1035925232349929606),(1514,563000535318634528),(1515,52232909922324),(1516,56630687752199),(1517,463901001544704022),(1521,1148545463832297679),(1527,140754602696873),(1530,140754602811582),(1531,2535563673971069091792498601279492),(1532,140204713099439),(1533,571992890830938160),(1534,140750441922748),(1537,47832447107091),(1542,571992890495352854),(1543,234198726703366148),(1544,7563957791726800871560),(1546,14315123789751604518916),(1549,8389304388),(1551,35738154827793),(1553,140204712960220),(1556,1148524020133838998),(1559,69827377872983),(1561,1031424932129833108),(1565,262474118076966323544475885574),(1571,99515802632276),(1572,86321663098964),(1576,3209981195393813356548),(1579,563017029805154349),(1581,314468809833471633321831620652),(1584,8389304340),(1588,12752183462),(1590,563017029805056045),(1591,87970997764241),(1592,37782842996086987567890448),(1595,563000534513369133),(1596,47832447205383),(1599,8523538454),(1600,10256777048639016419346),(1601,69826371084375),(1603,262474118076930293647676858374),(1608,8486529194685113376822),(1612,1639378441399214124),(1613,14905541226988472623148),(1616,69826371051582),(1618,1153060608801571021),(1621,9445872504003733618864),(1622,454892702778335252),(1628,234199826416320516),(1629,1783483732931043404),(1632,1022421581635739802),(1638,69827377684542),(1639,127006345191605),(1644,139100503318685),(1645,982955826473883111824445194263),(1664,382836208453361669),(1668,906210193720700407676339077161),(1670,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea029c053015d 0x1d2c027805904be 0x5540748584815f 0xe41968c7084bf) (w 0x21a4054886304be 0x97e42288530002 0x104088806b0e95 0x22418481550282)) (q (w 0x128c07087188083 0x4f457d821d0e96 0x1eec050809f013a 0x224184808d0116) (w 0x9bc187804084df 0x211400088690116 0x2bc57d404190a6 0x52408a8111052e))) (q (q (w 0x2340aa81470862 0x22c1c280410112 0xafc50a40af8f76 0x87419e874b0c2e) (w 0x28404f809d15f6 0x22c3dd8385015e 0x2852057c089011a 0x185c08c82bf0256)) (q (w 0x27457d821d0e96 0x22c3dd80a1013e 0x4660208089011a 0x1644298c7f0161) (w 0x3bc57d874b00b6 0x52408a8111043a 0x1eec08c81470862 0x224046808b02aa)))) (q (q (q (w 0xc2402f40598082 0x97402980bb08a6 0x1a5410e826b04c6 0x258a029c7bb01ce) (w 0x1a5402982150612 0xc5a029c7bb01ce 0x5540298afb022a 0x2bc0208089011a)) (q (w 0xc5a029c08b00b2 0x554029874b0222 0x12a2029c0410112 0xc7c18d80d30252) (w 0x2bec10e874b08fa 0x28404f809d0276 0x10402c8053027e 0x1eec045808d0112))) (q (q (w 0x203c0d088528083 0x21a4498886b072a 0x1bac25580391046 0x4bc1918705067a) (w 0x1eec04f80e1025a 0x14e088804102aa 0x2e4219845515f5 0x4b40978183093a)) (q (w 0x14c0a180e10f76 0xc24088804102aa 0xd841b285a880a7 0x1f8406f893901b2) (w 0x214c05f88630422 0x16412f880e80b3 0x131419184ab108a 0x21a43828039028a))))) (q (q (q (q (w 0x4440a0809f0dd6 0x4ba02cc7bb02aa 0x554184805901c2 0x16602981110082) (w 0x4bc24e843315f5 0x50405c80cb08aa 0xcf404f828b028e 0x5543dd80591046)) (q (w 0x14e02981110082 0x12ac06a84851089 0x4440298133025a 0x208a020c04102aa) (w 0x1bb2029c039011e 0x1bf428940598562 0x3184017405b899a 0x1764478405f8002))) (q (q (w 0x8dc54640af8bbe 0x81c1d7857503d2 0x2c6154817d0a86 0x316a05fc263039d) (w 0x1804124888d031a 0x6bc4b982588197 0x34e1b682510b26 0x2e4a08cc3291525)) (q (w 0x18a427f81298856 0x3642418c77102a 0x4ae15484b51272 0x2274177824f1159) (w 0x1b4c23641338552 0x50e1fb8284827f 0x5060a284610281 0xbda0d0c2ad0ba9)))) (q (q (q (w 0xc12027c051009e 0xa641dc41cf8dc6 0x26e1c080ff0136 0xe2103c3150a09) (w 0x1bcc1b74211916e 0x47c11582ce846f 0x4e4520424f8662 0xe4a05bc0b71566)) (q (w 0x55c54241398286 0x17844c741438692 0xd240a1828d1192 0x1e4c0b441438702) (w 0x23c2fa8b750286 0x1ca20a1c0390736 0x80c5244169832e 0x1e2c0b082130692))) (q (q (w 0xe425584b511f6 0x223446f8930832f 0x23240a182188407 0x24c41018323053e) (w 0xbdc0b782ff0bae 0x65c0ad80390702 0x1520a1c039056a 0x50c26284cd02ca)) (q (w 0x12d43c540558072 0x45c07f80548287 0x238446c8bd280ab 0x5bc05b41658776) (w 0x31a205bc3490f36 0x2dc50b87d30622 0x260a05bc2b5068e 0x33e3e980cf06f2)))))) (q (q (q (q (q (w 0x1f4c0d981390751 0x23c4c141398a7e 0x33e06781390a92 0x2144067800910bd) (w 0x285c20a8164819f 0x17ec1c1866d0d5e 0xad402a80b7019e 0x1f459740558072)) (q (w 0x154281866f0696 0x109425d40558072 0x2de3d0885480fb 0x67a053c637014d) (w 0x1b5411b40cf896e 0x3b43a6827a8273 0x65e3c1801c82cb 0x1b7a0cfc4d7081d))) (q (q (w 0x43c64203865e 0x119c0f742138f16 0x9660258b6c846f 0x1c5a12ec32d1259) (w 0x131c247425f8842 0x7ae02481ea84d7 0xd9c4528971059a 0x7ac175426f8552)) (q (w 0xbc20f5c2a905da 0x1b3202cc2ed00b2 0xa16164827b8662 0xa2e06b80d904f5) (w 0xa4a036c15900d9 0x37e15480df069e 0x51e04f8397028d 0x51c18687050d2d)))) (q (q (q (w 0xc32072c0e50222 0xa4e0a3812d0116 0xa5e40f80011041 0xbba0cbc2bf032d) (w 0x712142c2a9050a 0xd2401c41c586c2 0xadc1bd8a14857f 0x123c3ef42ff8692)) (q (w 0x2fdc2a08b6c8613 0x13840158a27088a 0x2460d805f091a 0x1f9407987dd096a) (w 0x3443f58309141e 0xeca079c7df0fd2 0xc264ca862109f6 0xc242e8865705dd))) (q (q (w 0x17c02684910056 0x13625a80091836 0x1f7216fc42105bd 0x1fa406887eb009a) (w 0x1f7c07984c70996 0x9dc16f8cba861f 0x1f7460d805f0056 0x3cc18780ef033e)) (q (w 0xe2406887eb0fca 0x1e043f687df02ae 0x247415e8ba081e7 0x3fc0b086e70212) (w 0x1f7c3eb805f01aa 0x15ba0cfc7dd0f02 0x232454e42df89b2 0xc5626c814a861f))))) (q (q (q (q (w 0x3ce3f680f3033d 0x18044ca84090bed 0x243ef419f896a 0xf0413083bc862f) (w 0x22345ae86ee84c3 0x67a18cc3b10666 0x2449d87eb0dc6 0x3cc3f487df01a2)) (q (w 0x223462d83d8833f 0xc7e0cf87dc8637 0x1c8a18bc3170fb9 0x1f640a78a271112) (w 0x1fac3f2831f0812 0xd163f483338002 0xac060844504b1 0x306c630848d091e))) (q (q (w 0x1f7406883450fd6 0x3a6074803884b3 0xe21a2c32d1271 0x12bc27242b98572) (w 0xd2e1ca80368693 0xd3665085211275 0xeb45ce82210de1 0xe2112c32b044a)) (q (w 0x62c01c435386a6 0xd5632180388317 0xe216bc2d70071 0xb6401c42db85b6) (w 0xcee19d803885b3 0xe21a3c3470071 0xb5401c42dd85ba 0xd6e44f803885ab)))) (q (q (q (w 0xe2071c0e30071 0x17cc01c40eb81d6 0xdbe2fa803886bb 0xe20c8c1910071) (w 0xadc01c42b5856a 0xd061a08038856f 0xe21a1c3430071 0x66401c41938326)) (q (w 0x66e0cd80388333 0xe20cec2c10339 0x18c401c42c186ae 0xde6382803886af) (w 0xe2019c0330071 0x26c401c437b92aa 0xea63f980388733 0xe21d8ca350071))) (q (q (w 0x86401c43bb9442 0xf0e3e680388433 0xe21eccb2b0071 0x1ea401c43f7988e) (w 0x10466198038881f 0xe220ac53b0071 0x257c01c44199146 0x10c65ad8038884f)) (q (w 0xe204cc0990071 0x2f0c01c443399b2 0xc3618680388877 0xe2205c40b0071) (w 0x189c01c43938726 0x111638d8038887f 0xe2224c68b0071 0x9b401c44538c8e))))))) (q (q (q (q (q (q (w 0x11562d5803884db 0xe2011c0230071 0x333c01c44618cca 0x11be238803888cb) (w 0xe2047c08f0071 0x1ca401c40cd819a 0x416082803888e3 0xe223ec6b30071)) (q (w 0x5a401c43038606 0x11fe3bf803882d3 0xe2072c0e50071 0xbfc01c42938526) (w 0x99613288548073 0x78217fc4f10dd1 0xc3a0f0c8d50516 0x113c1e044a38ada))) (q (q (w 0x36445a82ce889f 0x14d421a8030859f 0xde44f9830c8063 0xadc1a082dc886b) (w 0x80e19382028683 0x51e149814706f1 0xba149cb3f1089 0x179c16d402f8002)) (q (w 0x155c28444a98bae 0x1aa2256c3d70afa 0x25dc3dc44b195e2 0xc72130c66f04c2) (w 0x3640f58953038a 0x12e604c86b4863b 0x171225dc1530f19 0x306a268c9c30306)))) (q (q (q (w 0x120625a83450902 0xa9c15a8bdb1019 0x99431c44db8fbe 0x2572132c7df0a8a) (w 0x89a12bc25304ae 0x113a27ec85f0712 0x6ac06a89c501de 0xc8c1328855125a)) (q (w 0xf041de828d11b2 0xe2417087b70cda 0x13f442f885b0fbe 0x99642f87b7047e) (w 0xb62227c63310a5 0x3a43c644fd8572 0x1c425d81088a03 0x66c15c89250eb2))) (q (q (w 0xdbc28082d505b2 0x66c49244bb8646 0x105436180c48a07 0x234c0f840c58326) (w 0x307c3b741f1850e 0x12ec3db80ef03e2 0x104440684150d86 0x140416d82b7054e)) (q (w 0x7c6062819306de 0x3140f8892f0211 0x105436184bb0a02 0x360068924818b) (w 0xd9c0d1820510bd 0x136c17682ef10aa 0x11f416d82a701de 0xdbc062880d001a))))) (q (q (q (q (w 0x11f2006c4b90a06 0x20405d8109013a 0x9fc3b7815908f6 0x1f7c25d83ad04e2) (w 0x3220f8c00d018a 0x53463740c98a02 0x32423e400d801a 0x1dba006c1f1001a)) (q (w 0x1f7c25d800d0b2a 0x2494084400d818a 0x66c3ac8071018b 0xd5415f82b905aa) (w 0x34410836f01d2 0x34410815b0f1a 0x56c3228264801b 0x17ec103827480e3))) (q (q (w 0xe241138071101a 0x208433687b702b6 0x32626b8b2c80e3 0x14320f8c0d5049d) (w 0x2cda103c57f0332 0x99626c82278bc6 0x2e1213ac9d70a19 0xdf432f42878cda)) (q (w 0xdf60cc82dc86ab 0x22621380891625 0xd2220acaf30961 0x95c32743498992) (w 0x11f6192825484af 0x278425a859d0ca1 0x1f7a258c7dd0c02 0x12c63ee84b1005e)))) (q (q (q (w 0x12c40cfc19f0fb1 0xccc3ef44b18fba 0x1fac25a84e109ca 0x1f7425887ed1846) (w 0x8844a943338fd2 0x306c0b18c608963 0x1f743ef802f0902 0x1f8c2a7831f0fb2)) (q (w 0x111c10d41638666 0x88e11183a68437 0x6b4040847b07dd 0x5340a782150eca) (w 0xecc10386d3061a 0x12d427a879f0a2a 0xf3418b853f0902 0x1f7c3ee802f1836))) (q (q (w 0x269422b8490840f 0x14243eb857118a2 0x1f8c27885f9011e 0xf34015836f040e) (w 0x1f6460d805f0902 0x131c25a80f30f02 0x14fc26689cd0996 0x1f7c0178163062e)) (q (w 0x2272079c7e90fba 0xc720b1c95d0092 0xcb41a282a918ee 0xcce2e88c76840f) (w 0x9821f7c3cd0ad1 0x289c1c6426182b6 0x2b84498832f130e 0x2734017818503de)))))) (q (q (q (q (q (w 0x13d43ee87e50fbe 0x7be32280f30956 0xeca22bcb55005d 0x1fac36987df098e) (w 0x13d422384df01a2 0x12e63ee80f30956 0x12e427282590fbd 0xeca12cc0f30956)) (q (w 0x132c26384c10842 0x51c3ef87eb0942 0x13143b280d101d2 0x13a4270814d029e) (w 0x12ac27a879f04b2 0x1e040f787ed01e6 0x14fc24040d18fba 0x1f743ef8317005e))) (q (q (w 0x1a1c16e40d181a2 0x67c06887e881e7 0x17bc01740d18fba 0x1da442c8c1a833f) (w 0x148a0f7c4b5065a 0x132c02642598b32 0xbc02f8c51091e 0x1341bd87d6809b)) (q (w 0x16c0f783d10fda 0x10243e187d90906 0x1fa418b8541063e 0x1f943ef802f096a) (w 0x3463ee80d10fc2 0x227436583650a39 0xaa400380c1014a 0x95e1b68256814b)))) (q (q (q (w 0x8f218bc39301a1 0x72211ec55108f6 0x92424d431f86ce 0x2dcc405436d86da) (w 0xece0a187988727 0x126e428800110bd 0x54c0a089d11195 0x1db4000876e8943)) (q (w 0x52e0ac814a8973 0xc6225dc07110bd 0x8bc27b880d1012 0x215c498898700aa) (w 0xe6c60d87c3096a 0x210c006885310b6 0x217218cc39b0976 0x342082c319020a))) (q (q (w 0x23241e041fb83f6 0xd7417182d88633 0x12ee15b88c88783 0x13262ed85ed05b1) (w 0x34226dc29f01a1 0x186c3df41938326 0x38c15c82da89bf 0x5a61a3816885b7)) (q (w 0xae607182b90781 0x13f20cdc19b08e1 0xafc3cb43c181c6 0x13f660d802e88e3) (w 0xfc42138bc10619 0xb0c4ad883c8a03 0x3f44ad450382b6 0x1d442a380088a23))))) (q (q (q (q (w 0x34428885138e96 0x20fa28bc10502b6 0xb540b6818b053e 0xb6425d883e853f) (w 0x5b428b836f0332 0x21420ccc29f05aa 0xd7c0918009199a 0x100c1dc8a8516f2)) (q (w 0xdbc0848a7507f2 0xae41e080f9022e 0x4140ad8199002a 0xa7c264841905aa) (w 0x48c004878a802b 0x16dc2de858b06ea 0x41446485c10b7e 0x2322091c15b077a))) (q (q (w 0x42407f81230432 0x66c0198385107e 0x10640ad801502d2 0xb540b6829f0992) (w 0x23242378038802b 0x5a40cd883f0f2e 0x5416a816d053e 0xb0c20587968067)) (q (w 0x5600a80330a06 0x56c16a816d047d 0xe1418c4015802a 0xce0048547087e) (w 0x14fc068867905e5 0x41423880090066 0x56c00a833b068e 0xa041c289ee8067)))) (q (q (q (w 0xd1c0ad80330f66 0x50c5984033802a 0x541718117057e 0x19b415f879a8073) (w 0x5601c80150066 0x3182019c5450011 0x414017801501aa 0x1be03780d08073)) (q (w 0x5600a803911f5 0x34201ccbef01a1 0x9e436f410583ee 0xb441d383ad06c6) (w 0x1144182412381da 0x127421e8b2c8287 0x666014855a82d3 0x7de44e819b82c6))) (q (q (w 0x1a5417e85d70731 0x86615a804f00a2 0x12a41d884450abd 0x3ac0848075006a) (w 0x3fc1cd8171029a 0x35402f878c806b 0x157a11fc0e911f6 0x8fc0a681090102)) (q (w 0x9f43b1428181fe 0xc0c1408c6f0432 0x5340a7823f0212 0xd407f839b02e2) (w 0x230422f8168806b 0x17a458286690786 0xf6431b835d0bf6 0xee070803a82d3)))))))) (q (q (q (q (q (q (q (w 0xf1210cc5f10c21 0xf3427e423f8f6e 0x19e211fc23f0ea2 0xa0626f81710aa6) (w 0xa7e57883491671 0x1eda140c28101a1 0x18ea15cc7b3005e 0xae420b84130836)) (q (w 0x157406842b98eaa 0xb660178848857f 0x122a171c5fb0695 0x40c13e417382e6) (w 0x9f60d3802e8207 0x102179c56705f5 0xe1c143400f801e 0xa1e5b3802e8083))) (q (q (w 0x91217dc995005d 0x56c04d424586b2 0xc662b0838c8137 0x1182007c00f145d) (w 0x164c2e5433b865a 0xd26204802e868f 0x3921a5c563127d 0x150443740e58036)) (q (w 0x2be0ab80ae870b 0x2220a3c155028d 0x55421a40898022 0xe1e33484d082af) (w 0x2102002c17b0009 0xe3615a82e107fe 0x34214ac29501a1 0x1564068418b8316)))) (q (q (q (w 0xe6e2a980d08733 0x342150c2a101a1 0xa2406841e783ce 0x1fe03f80d08513) (w 0x342042c08501a1 0x644068407980f2 0x6e60dc80d08323 0x3420ddc1bb01a1)) (q (w 0x70c06841bd837a 0x7060e080d08387 0x3420c7c18f01a1 0x7cc06841bf837e) (w 0x7e60fc80d083e7 0x72a068c1f501a1 0x7440e641cb83a2 0x6760e8819c839b))) (q (q (w 0xba0e8cadd0635 0x261c3ab41f58612 0xc6e2b889a48613 0xef61b781930a1d) (w 0x1d4a1e1c4db03f1 0x1fc57743c58902 0x125c084407f857e 0x137c1cd81f287f3)) (q (w 0x1d4a0b6c16d02de 0x2fc27483231342 0x12d4170812b0d22 0xc4439c40bf8572) (w 0x6e41e2816f82c2 0x63c00f80bf0eb6 0x7ec0fc846702ea 0x1d2c1de8085080a))))) (q (q (q (q (w 0x8fc15c853f0a82 0x14540b683c70796 0x17e45cc401f8ea2 0x5b60048758817f) (w 0x7a188c74b0a82 0x1514240875309b6 0xc442ab87590012 0x1d6200fc7510572)) (q (w 0x7c18881930066 0xf1c05f875d0ea2 0xef43a5401f8796 0x5b429f85410a8a) (w 0xf1c05f875d047e 0x16bc1aa43118796 0x1d4c2ec857f0b76 0x143c28688b9080a))) (q (q (w 0x15143a580850902 0x8fc15c853f0a82 0xf2c1e380bf0eba 0x1d440b68311003e) (w 0xc461c18bfc803f 0x72a11bc2370ead 0x53c4e4435584c6 0x7c3b187570eb2)) (q (w 0xf1c3a9823f00fe 0x1d4425a801502e2 0x144c3ac407f8572 0xffe03f83bd89ea) (w 0x1d742b886550611 0x12d429f85450a12 0x1d2c1b787590012 0x5c41e3807f07fe)))) (q (q (q (w 0xf2c11f82b9002a 0xf1415c407f8ea2 0x7a0b8c07f0ea2 0x1d62184c7570e66) (w 0x35c14286d904ee 0x31840ba830701b2 0x15c404d850d0eb6 0x261c19183310652)) (q (w 0x1d740b883091262 0x8fc3a2853f0a8a 0x1d4425a874b00fe 0xef43a8816d0572) (w 0x7c11b840480ff 0x12d41e3823f010a 0x1d64004853f0572 0x20f43a8807f0502))) (q (q (w 0x2c1e38532803f 0xe6c3ab83cb0b36 0x1fe27783c88017 0x2a0b6c24f0271) (w 0x125401e400b8bf2 0x135201ec4e9088e 0x1d5a0b8c525130e 0x214082400b8016)) (q (w 0x8fe0df801e846f 0x6de3078351036d 0x872127c29503f5 0x61a140c2950512) (w 0x19fc07b86bd0006 0x1d34192832b0d06 0xbb40d882cb059a 0x61e15482eb03d6)))))) (q (q (q (q (q (w 0xaca0d8c4b50ed1 0x4c00f42b38cd2 0xcfa009c01d0032 0xbdc17e835f0bda) (w 0x17f40e0848f01de 0x76037801e8033 0x3f4166c0f9003d 0x17ac519877c81fb)) (q (w 0x17ec61486e70346 0x70c29b43098706 0x19b401c41c387da 0x172404a82be8073) (w 0x64416a40958b9a 0x2344082433f81d6 0x9340fc435183f6 0x7a126c2f705fa))) (q (q (w 0x52408881130146 0x64c20840a3828a 0xef60e084f885fb 0x23521e2c54712d9) (w 0x25fa016c02d0056 0xca400243c78daa 0x9521e4c8d5125a 0x112c24742558652)) (q (w 0x16fc32f43cb8922 0x6245b243ed8b66 0xc621ffc2791646 0x9340824403885e) (w 0x8662788218849b 0x70e15f859b0385 0x14410e818b03f5 0x15c18440518376)))) (q (q (q (w 0x15ec48681728613 0xbe2204c70d0a9a 0x1d4a17cc39b037a 0xe121e0c33f0782) (w 0x6563b088ab032a 0x7ca1c2c6130025 0x5c00f405180a2 0x7a008c01b0022)) (q (w 0x38c1ab401780f2 0x3ac11f401b81f6 0x17ec00d83570876 0x38e331881e8037) (w 0x3ae40580091019 0x81e0f784b5040d 0x6a1abc18b0889 0x6e1b782fd020e))) (q (q (w 0x4d2083cc110025 0x42209ac6690732 0x2fd4009401d803a 0x61c611835f097a) (w 0xbf642b866910a6 0xa24028801703f5 0xe6407484450682 0x5e0c9836f05b6)) (q (w 0x4a028c5270265 0x2840094037806e 0x4ce1ab830c8143 0x102e0f78481101d) (w 0x35c0c480510639 0x8fa028c1eb06c2 0x42417b891d01c2 0x54c042839501fe))))) (q (q (q (q (w 0xc76004878d047f 0x19a4429850705f9 0x14408b845d0c1a 0xaa44968207172e) (w 0x215c167831d01d6 0x962103c0090f1a 0x1d3416887130e9e 0x76627681d91596)) (q (w 0x12e423d82a10e4d 0x214c0ec814d029e 0x45c33486331206 0x2141038323065a) (w 0x215c42a82bf0c8a 0x18ca103c0090f1a 0x20342408117080e 0x96600888530f1a))) (q (q (w 0xbc14384b50079 0x88442b8050807b 0xf412c892d12a6 0x1c0a01ec2cf075a) (w 0x6c45bf88890856 0x146017834909fa 0x304408b8b9705f9 0x1dbc24082a90542)) (q (w 0x144429878d04b2 0xb3c01e814d029e 0xbc2278116807b 0xf2028c323065a) (w 0x150402882bf010a 0x7bc2408860807b 0x81c01e80b710e6 0x92c056403d857e)))) (q (q (q (w 0x6bc128806912ba 0x1ae436c868902a2 0x201c04383b50ce6 0x17443028c77047e) (w 0x67c3698a27085a 0x2224015870301ae 0xd243c384fd00be 0x150408b84b5104e)) (q (w 0x209407182971042 0xc54009403d807a 0x1baa034c1590f56 0x1db43c5847b07e2) (w 0x286c09a814d029e 0x21400888450cd2 0x3122056c84f0c1a 0x54c08482f7037e))) (q (q (w 0x68209ac0ff072a 0x7dc18082d305e6 0x67e49689530052 0x9dc275826b021d) (w 0x1ac41548b570d02 0x6be09a878a821f 0xb1c1498c990f81 0xb4436c8743021e)) (q (w 0x21240cf83250e9a 0x2f645cb84ed09ea 0x6bc40582a908ba 0x2b60428847015a) (w 0x43e11284dd18ed 0xc2c25b85730ed1 0x9ac1e5810f0d52 0x7dc0cc830106c2))))))) (q (q (q (q (q (q (w 0x9745cb8bd90052 0x4d440582a90d22 0x212404280ad0f16 0xf440f8843108e) (w 0x666203878a815b 0x178c5fc86eb0f15 0x202c4a981751316 0x4431983230332)) (q (w 0x202c04281348333 0xc2c0878268826b 0x97434880290552 0x213c3c58135021f) (w 0x207c42188490332 0x2b429f8541108a 0x93a01ec03d108e 0x11245fc40ad8316))) (q (q (w 0x243db878d0266 0x62e23d8500826b 0x5340a7876f0f1a 0x27640ca419f8f6e) (w 0x2b042748bd5079a 0x4d408b84b51836 0x214c276819f1596 0xf43228085001a)) (q (w 0xafc071885710aa 0x17b407941358012 0xdbc286850b079a 0x6ec1a840f38ae2) (w 0x6560428445020a 0x6be24183cd04e9 0x5a0ddc54110a5 0xac02640178022)))) (q (q (q (w 0x81e1a484fd00be 0x324410381bb10a9 0xe32127c0170443 0x9462fd83b106ae) (w 0x111412cc28903f5 0x40407d801f0322 0x93c008808504a2 0x3ee09a853f007a)) (q (w 0x405b80230375 0xc8c0d740018022 0xecc14082b705ae 0x45c008808503f6) (w 0x88429f836f0326 0x40400d80828203 0x4d401e80fb0002 0x64445081088003))) (q (q (w 0x1ecc074819502a6 0xf415f878b010a 0x601e837b0002 0x200dc32301e5) (w 0x135c00940018072 0x8c42f483388073 0xe6c042823703f2 0xe1c460403d8382)) (q (w 0x166c2fc86691096 0xe6c0e082330107 0x11ac1f580c881e7 0x252465280f3101a) (w 0x4401781170cd2 0x41cd859b0bf2 0xe6c01e840a8193 0x44064832d0256))))) (q (q (q (q (w 0xf440340c98002 0x3ce00080c90022 0x1cec2a583cf0cb1 0x121404b83b50e2a) (w 0x12d407980870906 0x38c14b8821105a 0x428a80c9104e 0x17fc262872a812f)) (q (w 0x45c25a862109c2 0x171431684670ae2 0x19b42cd839b007e 0x25c000801109b6) (w 0xa240de81f8807f 0x70401340978736 0x9b408b4027856a 0x326000803f0022))) (q (q (w 0x2f8c10e81970015 0xdbc2c482ff05f2 0x1914278847f0326 0x3ce0e1839b0bf2) (w 0x21404b81330f09 0xfc0008011004e 0x3ee26288b0804f 0x166c2fc819f09ca)) (q (w 0x2b404b821d096a 0x440138207010a 0x324000839b007e 0xec08d85c6804f) (w 0x13940a6878707ea 0x2c11980bf03ce 0xcfc1e082d50992 0x13ec06a86290646)))) (q (q (q (w 0xe6c32284fd00be 0x208c0e184b50c32 0x8742fc859b01f6 0xe6c04280ad012e) (w 0x9c41080e301e6 0xfc00080110192 0x1a62005c03f002a 0xa406e81f7038a)) (q (w 0x43c0c080a5004f 0xf6008803c8077 0x68c018403f8002 0x136426b895d052a) (w 0x1cfc4a4835f01ce 0xe6c2cd85f90cd2 0x1a4401d825c8063 0x44018884f0077))) (q (q (w 0x210c42480010a2a 0xc6005803f1016 0x136c33680ab0f15 0x2c0088031103e) (w 0x21404b81328063 0x4400080310f16 0x57c5c1400b8016 0xfe30289e08063)) (q (w 0x46436c40a58652 0x10e2056c6930cf6 0xd0205fc4f10a9e 0x98c10e81df02ea) (w 0xd4c1be40c98346 0xac42ea40dd86de 0x135c08a814681e7 0x4061748cda81f7)))))) (q (q (q (q (q (w 0x43e4508a73003d 0x121c65684b307a9 0xc06b8693055a 0x46616281168007) (w 0x54c16f82e30025 0x183433482b301fe 0x203408b878d0bf6 0xbc1af811b8022)) (q (w 0x6c40bb8128826b 0x364241881503de 0x60619684b51272 0x65663b81290361) (w 0x60609a81810015 0x26f41f584ad0025 0x166c32a84f106de 0x151c408880f0bf2))) (q (q (w 0x65e00580eb0a8a 0x6060c0835f06f6 0x20943c8866d06d1 0x1540298824833f) (w 0xb1c47181dc80a7 0x544314858700c6 0xbec369842b0ba2 0x1c7c06c83b507aa)) (q (w 0x12d430c805f09fa 0x65a02ac0090a8e 0x1c0435d805500a6 0xdc437986f90dea) (w 0x1c400485450a8e 0x4d41af800b0c8a 0x1bfc00140538302 0x77c0bb81c5119a)))) (q (q (q (w 0x10740d580450aca 0x1682001cd0103da 0x296c4b6845d01ae 0xc6202ac2a91a02) (w 0x6c460d85870856 0x305206bc2a903de 0x74c60d4135838a 0x86c2744177896a)) (q (w 0x5dc1cf86d309ca 0xd840e286df0e7a 0x186425a871f06ca 0x1d840bc868c8303) (w 0x6ac0868b4709da 0x7940038066835f 0x18a458484ff01b6 0x12d424283ad1836))) (q (q (w 0x36a003c6990d12 0x2f5c27b853d01e6 0x1aa40b88a690c06 0xe7c27284e9088e) (w 0xd840e28699000e 0x186425a871f06ca 0x151400140078f86 0x1b5425281348007)) (q (w 0x1e32033c36506c2 0x5e442980f3881e 0x77c012800300ce 0x215c2a281ed0356) (w 0x19140178119022e 0xe029800b06be 0xd9406b80070301 0x1032003c00906c2))))) (q (q (q (q (w 0x109c0ef830d0346 0x18a43b7822b0f1a 0x1c10f832f0b2a 0x12d41af80110012) (w 0xd841b2800301ae 0x214a003c00b00a6 0xf2c0d18855040a 0x1a8406d80c105de)) (q (w 0x10ac38183d50e12 0x1e7431485d10056 0xcbc62b8c611836 0x1c2a285470302) (w 0x186425a80d70e3e 0x2c1b083650006 0xbc038400380a6 0x2c2424440078006))) (q (q (w 0xac09440258a7a 0x12d46308c1b0c52 0x31840158c1a80cf 0x20942518790826b) (w 0x53427084c515fe 0x2d6407786d3144e 0x26942ff834f05de 0x4a41918c030c42)) (q (w 0x44322806711c6 0x186425a871f06be 0xac00485470a8a 0x19e005805f09fa) (w 0xbec1f485d1069d 0x9dc1ea83cb0922 0x1bdc37a87010e22 0x8040fe83730de6)))) (q (q (q (w 0x15142a3802b00ce 0x1c4004805f09fa 0x2c3228003000e 0x1d400f400380a6) (w 0x14e03a8c10800f 0x5c60ba80e905b9 0x257405286930b41 0x5e630c84b50e3e)) (q (w 0xd520c0c0151049 0x46a0d8c20500ba 0x20341ca8035065a 0x46e03883ab074a) (w 0x4a02ac32500a9 0x1541ec8431054a 0x19a4319890310a6 0xe9419188570022))) (q (q (w 0x2403880030016 0x2341ad86be80ab 0xe5c0ab41bb9822 0x3bc0dd84c100d2) (w 0x109c074805901f6 0x45c25a832d004a 0x1dbc3c6811b00aa 0xe94200814d0646)) (q (w 0x4403888570756 0x9600480030016 0x45c08d80550f19 0x2400183a5065e) (w 0x240384025804a 0x46e154858680ab 0x55e312822f0c41 0x96004802500e1))))))))) (q (q (q (q (q (q (q (q (w 0x5c20ddc0350755 0x6ac17581df054e 0xbc240837a82e3 0x14fc42a8a3f1022) (w 0x1441d241bd8a8a 0x2c01285470006 0x203c0d881968387 0x6f40e181bb032f)) (q (w 0x2c01285470006 0x440cf88108377 0xe120cfc00b0a8a 0x1f4432a815d08b6) (w 0x201c407866d0e92 0x2bfc2ff81f482bb 0xf7c24684c50996 0x208c25a84fd0caa))) (q (q (w 0xbc29f815d0a0a 0xe540d8880e82bb 0x151c008834902ba 0x5760cf80710016) (w 0x62a0ddc0250376 0x1dcc3c880510102 0x2c2a385450022 0x26944ca831880a3)) (q (w 0xbac12385d10317 0x81402e81a30396 0x109c00741bd85c2 0x151c008878f0ee2) (w 0xcbc0de400f8016 0x68c08b8b7b096a 0x70c00782050c66 0x10040a6832300a2)))) (q (q (q (w 0x151c00183ab074a 0x3e0dd800b004a 0xc8c145817310e5 0x25740eb895311aa) (w 0x542a2886d147e 0x942a28003104a 0x14600781bb0016 0x176c1458267022d)) (q (w 0x14d44a988d51046 0x68c0eb82050932 0xc008864512ba 0x942a385450a7e) (w 0x17e400781bb0016 0xbaa0b9c0510b36 0xdbc0d184d30636 0x10dc01b41bd840a))) (q (q (w 0x208c3e8866d0712 0x13f425a83cd037a 0x17e40b98071005e 0x440dd800f00a2) (w 0x2c01285470006 0x3e0d888528007 0x1cf40bb83a3027d 0x2b0436e867f0e4a)) (q (w 0xf3c1144025896a 0x7a441885d30556 0xe8c0ec403782fa 0x19ac0b48273006e) (w 0x45c3c684070c66 0x1c400180110c8a 0xdea01bc00b0012 0x9e401b802503de))))) (q (q (q (q (w 0x3ac42a827f04e6 0x2c004885700e2 0x19a465540378006 0x144012887280a3) (w 0x9cc13c877308f6 0x28fc0cf886d04fe 0xdc29f85450a8e 0xde00182710016)) (q (w 0x3bc06a812718dd 0x2420e892d0f1a 0x18cc61180f30646 0xc005827f0ede) (w 0x1a143a340518012 0x2d1c08684ed0b32 0x45c0d5805110a6 0x9cc13c885510ae))) (q (q (w 0x2c01b80030c8a 0x14600480710012 0x5e412580d7078d 0x186438f8d01014a) (w 0x215206bc4b5157a 0x9fc1398025035e 0x2af430c871f0012 0x19140058003096a)) (q (w 0x1744157818a81e7 0xf1c546803e821b 0x6ac106810d05d6 0x12d455e86190e3e) (w 0x3cc0c0820d035e 0x191425a871f01ae 0x14430c800b0006 0xbc42a403f806e)))) (q (q (q (w 0x9fc139802480a3 0x3432079c4b5157a 0x13f4033802b0252 0x2af4079807100be) (w 0x21b402884b500cf 0xfc2a2854703b6 0xde001800b006e 0x91201fc5f10105)) (q (w 0x1dbc3e48213047a 0x9fc0758119022e 0xc138800b0022 0x2401b859b0a2a) (w 0xe740f5405180aa 0x19ac13683b714b6 0x4408c81170362 0x2401b85150006))) (q (q (w 0x154005805105c2 0x3ac01a846c80a3 0x7bc3e18b230e4a 0x9cc13c80251582) (w 0x2442b84b504fe 0x2c001805100e2 0x30402c40258012 0xe84630813501b6)) (q (w 0x1f0c34d872508da 0x3cc56086d90dba 0x186438f827f04e6 0x1c402ac4b5157a) (w 0x2c322802501ae 0x9602880090006 0x203408b803f10a5 0x2c2a3853f0022)))))) (q (q (q (q (q (w 0x14540078118807f 0xdc017803f05c2 0x3e00580250a8e 0xdc240808f032d) (w 0x2c01285470a7e 0x218c0794037801e 0xc0128547006e 0x940ae800f0016)) (q (w 0x25741258a8c806f 0xdc38f8066807f 0x151c0078619096a 0x2c001802503b6) (w 0x3e2ca876c8007 0x27408880070179 0x5140498479035a 0x1a42b681490242))) (q (q (w 0x1db4003c15501fe 0x213c008832d0b2a 0xc0058aad0f16 0x202c012c37b072a) (w 0x3fc03440378006 0x1e2c159803880a3 0x19a42fd801108be 0xe61ca8003109e)) (q (w 0xaec00f81ad00a5 0x1b40e6891b057a 0x11e40468b8700ae 0x13643b6801302aa) (w 0x44196859509ae 0xdc01c878b098a 0xc00588431016 0xde001880b06f6)))) (q (q (q (w 0x2c2c42285570331 0xe600188490016 0xc840ff811d0025 0xea407382a5056e) (w 0xe41ec835d0422 0x443068669053a 0x14e0018037108e 0x1a4408d802704b9)) (q (w 0x9fc03281ec804f 0x514088810f0eda 0x16601081531142 0x2f02033c3ff0d4d) (w 0x1db4138808108f6 0x39c20083ab02a6 0x19c340805906be 0x300c42480110c7a))) (q (q (w 0xc0058bd90356 0x22403a810680b3 0x4ec03580b280d3 0x1a4087801f01ce) (w 0x394074814701f6 0x5340a7876d084e 0x213c3c5802700b2 0x300c424801100a6)) (q (w 0x2c01b88470356 0x3a029c0031086 0x2541918343035a 0x8c1ae884503fe) (w 0x4433485810072 0x3e23a80030016 0x19c25785c30e2d 0x6ac31e84e509ce))))) (q (q (q (q (w 0x1db404085008047 0x54c0138023029e 0x11d4007884f0f16 0x135c26c80130842) (w 0x6ac6018053098a 0x444238843006e 0x3e001800b1092 0x4ba011c17d00fd)) (q (w 0x95404680d514fa 0x9cc0af837700a2 0x12ac233835f04e2 0x139427383a7075a) (w 0x202c4248645044a 0xcb42ca876d098a 0x129a013c0030016 0x8c422820514ba))) (q (q (w 0x304201bc4211086 0x14401b82710102 0x1db4013814d072a 0x1e2c427832d0b2a) (w 0x94005800f0f2a 0x1192012c0031016 0x202c0078025072a 0xdfc3c540258006)) (q (w 0xe3c26b84d90026 0x19a439f8949066e 0x9e2cd85f90022 0x5ec422865d01bd) (w 0x1a44196811b02fa 0x21244218027109e 0x2c012800f0006 0xde0018842804f)))) (q (q (q (w 0x9ac38b84cb08d1 0xd940c486d90202 0x16542008217064e 0x160a01cc63d04fe) (w 0x39c03583790116 0x1a4087801f072e 0x4407d842701ca 0xe2028c15301d2)) (q (w 0x9b40284039829e 0x4f409640518022 0x1d0405c837907ee 0x4c23c808d170e) (w 0x109c02884d709b2 0x1e2c01c876d02aa 0x9c01b826d109e 0xc00588490022))) (q (q (w 0x1232007c025001e 0x441ca8007098a 0x1db43c5865507be 0x1e54427832d0b2a) (w 0x151c4228843011e 0x2c0078545108e 0x11d410740258006 0x72c12d89bd0026)) (q (w 0x17e429f80250362 0xfac02e82050b36 0x211c2a388450caa 0xc005800f0a8a) (w 0x96048819c801f 0x5d412085570a15 0xaec1648041043a 0x211415385eb0bbe))))))) (q (q (q (q (q (q (w 0x15c18486e70986 0xc8c00a83830cda 0x17ec008800f103e 0x131434740278006) (w 0x207c3368311004e 0xc4218847001e 0x4c3d5878a804f 0x21140778243086e)) (q (w 0xebc585841d06be 0x207c3368849002a 0x6ac2a28003001e 0x211c013880b0016) (w 0x1f44009400b8006 0xfcc3098011086e 0x3c40f866d0712 0xe001800b0b36))) (q (q (w 0x2ea005c15f1821 0x2e0aa800b0142 0x4a007c01104c1 0xb433b402788e6) (w 0x32040f586a30912 0xb634982a902c6 0x128201bc18f03f5 0x5841dc40398226)) (q (w 0x1460ad88de8083 0x136c1dc405389b6 0x7a418c405986be 0x9540b6405d8b0e) (w 0x129c220802480cf 0x12d4416402587ae 0x211a035c81f00d3 0x2142036c873096a)))) (q (q (q (w 0x4410e4075816a 0x20e008898080ff 0xcf2044c0110dd5 0x441d4408b8022) (w 0x246008881c811b 0x2322049c0110fa1 0x444b240958022 0x286008883e813b)) (q (w 0xc32059c0110d29 0x4422240b58022 0x2ee00888ee8173 0x39a05ec01105cd) (w 0x4438640c18022 0x36e008818281af 0x6b2023c011008d 0x4437d40df8022))) (q (q (w 0x2be00880ae81cb 0x1402073c011061d 0x4405140f38022 0x3ee00881328147) (w 0x5ba055c0110155 0x4447b41018022 0x4360088408820f 0x1a064c0110191)) (q (w 0xe6401b40078022 0xde007882a8023 0x219a055c66d0155 0x22a087c1ef0902) (w 0x13c42a6809b0b72 0x46621586a88137 0x220a08ec3eb0809 0x136c0554037806e))))) (q (q (q (q (w 0x486463884c8157 0x39633680e50f2d 0xe2404984290e91 0xdc07281208127) (w 0x71c44140379056 0x15e400282c881cb 0x28a078c2a901e2 0xe404a40a38586)) (q (w 0x3fc17b83b90546 0x17a01cc1610702 0x13344268909076a 0x216c44281850db2) (w 0x39419488770662 0xe440b4095806e 0xdc3cb8323012a 0x12b443340959056))) (q (q (w 0x21c404880b10852 0x178408983751982 0xe240498299051a 0x191443b8a8301ce) (w 0x19b408388170156 0x1e5c04a882b02c2 0xde01b832301ca 0xba048c391051d)) (q (w 0xdc42d884d119e 0x25604f89de8127 0x36424181ef0329 0xaa404fc4b5068a) (w 0x21340178037102e 0x8fc3cb40ab90b6 0x1dda058c0ab0126 0xcb426280070b2a)))) (q (q (q (w 0x213401780b10f2e 0x24c1ca885b006e 0xfb408740078156 0x2c1f8829b0106) (w 0xa1c0a787770102 0x54c3d58b4f000e 0x2ac2fd839501fe 0x213401787970126)) (q (w 0x1392003c85b006e 0x13cc270403780fa 0x58c643407d89ca 0x24e05b88728107) (w 0x4e44468143149d 0xcc42ba811e8157 0x3962b18c2e8163 0x2fea073c64d1031))) (q (q (w 0xbb2083c32b0962 0xaa41b582f50336 0x2a640ea83c4821f 0x100a090c601000e) (w 0x20c4b8412786c6 0x2d74234408386ce 0x992096c74d0d52 0xcd2097cbe30b4e)) (q (w 0xb6442b413382ea 0x4ee001849a826b 0x138a09ec00310a1 0xccc636413f896e) (w 0x8b44898118828b 0x2ac09c83e30b4a 0x5f409080b105ea 0x6d400440ab8c02)))))) (q (q (q (q (q (w 0x31a208cc02f0163 0x724406835f0382 0x82a090c855063e 0xa413441398736) (w 0xa615482cb0592 0x14e266888d00a6 0x20820a3c3bd1019 0x27c41741218242)) (q (w 0x1c154800310a2 0xd2417d805a813f 0x180418f881f1042 0x16e0038b7f013e) (w 0x20c13882530dc9 0xb40ba847d01a2 0x68c421826f03d6 0xd9c08389330416))) (q (q (w 0x45c09a82970936 0x1454042839b00b6 0x20e00382a90006 0x30bc2bc81cf0919) (w 0x180412b8249099a 0x536007811681a3 0x68c4a9805112b9 0x136c0fd81f902ea)) (q (w 0x14604180850736 0x6440389891015 0x932041c4cd00a2 0x5760e085fd01fe) (w 0x1c02880031036 0x45a0afc39b010a 0x45c090815f0106 0x1932041c15f0a2a)))) (q (q (q (w 0x2141cd808302ba 0x14bc247408380a2 0x48649d84cd00be 0x1441de815d9016) (w 0x20c0a3815f0106 0x21b401d405180a2 0xee0288873104a 0x33c0e886b10215)) (q (w 0xa42bc836d07c6 0x30bc01d8249141e 0xa626686010ca2 0x10417b81b90115) (w 0xc8c00880a08077 0x6cc04f812b09b6 0x214440d8009005e 0x21400380510002))) (q (q (w 0x204418f88248083 0x464014880a8107 0x13345bf818d0106 0x180430c800700a2) (w 0xd344f540298082 0x20e14b8367099a 0xa408b809301ce 0x2042014c04100a2)) (q (w 0x22e020805101a2 0x133400380b100a5 0x14c0da80ea80a7 0xa400384cd0116) (w 0xa6014814d0082 0x6e400881010f35 0x120441783c309b6 0xbc042853f0366))))) (q (q (q (q (w 0x14400088510012 0x211a008c029000e 0x6d407140418242 0x422029c4cd000e) (w 0x54c07f807b03e2 0x24c43c584b7095e 0x214029832d13c2 0xb8402884cd0082)) (q (w 0x14e00886010052 0xbdc082838b03f1 0x54c624810880f7 0xafc03d81bf0f16) (w 0xbc01480ff010a 0x144020405380a6 0x106008802905c2 0xd7c02b803b0f15))) (q (q (w 0xa426684db199a 0x133405880530022 0x460208011000e 0x14c00880a7022d) (w 0x262442f40118052 0x210c00380510002 0x16401640298022 0x12d40b089e10646)) (q (w 0x210c3c680291042 0x4008885f0c02 0x210a01dc00700a2 0x10642f860112f2) (w 0x24c43c683230071 0x208401cc4b510be 0x401d880d0052 0x1440088843000e)))) (q (q (q (w 0x2d7432589e88053 0x1dc25982d113fa 0x61c016892d08fa 0x215c421891303d6) (w 0x215415480d3020e 0x4442f836702c6 0xee00380510002 0x34c01d8541030d)) (q (w 0xaa442a88571086 0x4008885f06ce 0x1ea000c00700a2 0x38415c81bf057e) (w 0x54c042891d0212 0x39c08b821301fe 0xa5a000c0290002 0x40148117001e))) (q (q (w 0x3e195812c8003 0x44398b1110d1 0x24c588866a8023 0x2352008c0010022) (w 0x283c002895308c6 0x4d41a784cd0af2 0x1600083070552 0x1bf402588ff027d)) (q (w 0x174156848f1276 0x24c408f818d06c6 0x6143008ccd099a 0x952014c32d0002) (w 0x1b8c065403b821e 0x2be4174826b0926 0x283c36c83c90cf6 0x333426680e50076)))))))) (q (q (q (q (q (q (w 0xaa41a7811b060e 0x4cc05b403b8002 0x126c00083fd04de 0x12e42180070006) (w 0xebc1af8291077d 0x19bc06b810d0126 0x4025829702b6 0x33041ee404b822e)) (q (w 0x6dc08985e1165a 0x1cd433780af008e 0x84c14b835f02c2 0x296c137832303d6) (w 0x44335817d076e 0x3ac00088430096 0x45c00380030936 0xc14226893a8023))) (q (q (w 0xff41b385790ca6 0x2400284cd020e 0x45c24d83070022 0x1c07580030002) (w 0x7841638c60800b 0x168405689c5008a 0x340418389310d26 0x210c42f84b5014a)) (q (w 0x1408d800310ae 0x46003800101d6 0x44004803b10a1 0x1c0758003000a) (w 0x1dbc35f8090800b 0x419180890b2a 0x2ea008c15301fe 0x2da4007403b82c2)))) (q (q (q (w 0x165453580ed064a 0x59a007c001029e 0x2cc04e8141024a 0x22420f863f0c76) (w 0xc23b80810122 0x3fc2bd85f1000e 0x2cc04a404782a6 0x3fc1ac80890022)) (q (w 0x11c25c401182a6 0x1c09d8857001e 0x1fc059852a80a3 0x3fc04080910c7e) (w 0x12e4039801100a7 0x1401d80e3001e 0x1c001813b10ae 0x3e42e88430426))) (q (q (w 0x3c00380030081 0x1c401c88428023 0x3c00280111042 0x146c0d080f4801f) (w 0x181c49d859707ca 0x1a0c3a78c8304d6 0x5ac0b28123006e 0x11c25c814f01da)) (q (w 0x133400282e10426 0x212400188510002 0x1c0078009109e 0x1c1c1e98aec8023) (w 0x109403280631876 0x7944b680ed02ca 0x14c25c827f029e 0x1417083230656))))) (q (q (q (q (w 0x84c0a984cd15c2 0x5f4424800310a2 0x1c00780090002 0x8c2118950806f) (w 0x133400080371062 0x1c004800310a2 0x213c0088845001e 0x46003800f0012)) (q (w 0x214400282e10051 0x3c00488490006 0x38a008c011000e 0x444278005014e) (w 0x8e00780070012 0x11ec1dc85b10b8d 0x2400188510546 0x1c00880e3001e))) (q (q (w 0x144400f40298046 0x128406a891d0222 0xa403380ff09f2 0x1e2c1af858f02c2) (w 0x155c0c28ccd185e 0x2124001885105c2 0x8c002801101c6 0xa6003800f0012)) (q (w 0xb8401480ab1089 0x212400188510002 0x1c008800f0012 0x822002c023000a) (w 0xf6c0ce80f1043e 0xcd42bc848f06ce 0x12c266820b0432 0x24c09a853f060e)))) (q (q (q (w 0x4ec00080050a8a 0x3e0738007022e 0x34040c2834f0159 0x21b403682a90492) (w 0x2044423885510ea 0x430c80050a8a 0x171a008c0070006 0x9c4009889708b2)) (q (w 0x7743d381490152 0x3bc02284c502a2 0x1adc210818d0da6 0x15c418c82850086) (w 0x1b541af828b058e 0x12144c38693015a 0x16c3c6815b005a 0x2943008249060e))) (q (q (w 0x12040958d01096a 0x215c421885f101a 0x142a285470a7e 0x8e00380030002) (w 0x4c2be84750049 0x1e2c2558131022a 0x3541da8323130e 0x1b6407883190886)) (q (w 0x123c0c683050792 0xd3c0ad8a0f0af2 0x133461782a900b6 0x5743008249060e) (w 0x142a2854701ca 0x3c01180070002 0x4c22c811c804b 0x18426287a70292)))))) (q (q (q (q (q (w 0x289c1af81dd09c2 0x3bc4ae803f0842 0x9ec1e68b59058e 0x16c1a7815b0476) (w 0x1e6c0a286930552 0x4ac68084fd00be 0x1d440d887f0902 0x44011802510a2)) (q (w 0x142a285470a7e 0x186400380030002 0x12d4056400f801e 0x45c1248087030a) (w 0x214c435880f1a02 0x3c42288630cd6 0xc00080050a8e 0x1443c6400f800e))) (q (q (w 0x3c05382971086 0x183c24f86408023 0x2bd431d8239057a 0xcd41ee83db033a) (w 0x151c01788a90432 0x17f408b80bf0be2 0x24c00784f10ef6 0x14fc00380010a8a)) (q (w 0x4608b8011000a 0x1204410809b0f19 0x151429f88551086 0x4008800f000a) (w 0xfec2994023800e 0x30bc27885fd0b1e 0x151429f8851108e 0x4008800f000a)))) (q (q (q (w 0x9601180070006 0x21d43cd809b105d 0x51406c8129130e 0x120425a805f09fa) (w 0x151c29f8023004a 0xc00080050a8a 0x46008800f000e 0x2114429812110d5)) (q (w 0xc00782e10022 0x1c00080050a8e 0x13a002c00d0003 0x6fc0f9810501b6) (w 0x6c4c340078732 0x7c03c8350801b 0x3dc3558714801f 0x146c1588ac507ce))) (q (q (w 0x14c449982f10b22 0x461b381ab05ca 0x2f4018802707e1 0x416080e902b2) (w 0x1ac00689e08037 0x360008601103e 0x232011c0151055 0x3c1dd806f04b2)) (q (w 0xb6c1cc83351316 0x96000819306de 0x1e6c013cb550f09 0xc00b8025022e) (w 0x1e8200bc001000a 0xd9c50e80258416 0xa42a280248053 0x2d5408b83670aae))))) (q (q (w 0x18041a4858c804b 0x202c073864d0726 0x622012c4f5004a 0x31e444d83cb0506) (w 0x26946288491065e 0x15c401586210c52 0xf3443a84d300be 0x45c00484830a8a)) (q (w 0x214440d887f0d8e 0xdbc00b80250276 0x5e00080050006 0x406685ed01b9) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,2089081),(2,1876054),(3,8449460066704868565032),(4,66527433515093),(5,8043717261627418091656),(6,623991905946842874097198669888),(7,70126183859667700460601384),(8,38387232159449852865339433),(9,14631420108),(10,1581108),(11,125906296184897),(12,8523219990610918957096),(13,9335043413072359334024),(14,5903633724904821522472),(15,9798992004),(17,8053588020),(18,1044961019242455188),(19,6715317474199524270145),(20,626467782261881484507680792617),(23,8322211925),(24,8117490733720443977873),(25,544992185599828009),(26,100609676443681),(30,140203236188200),(38,299608693548119660715867176964),(42,37782068102213908172251177),(52,1135012665455452224),(62,12396635406480561504321),(65,9334917262251389542455),(66,1122344),(71,127008962437172),(73,15436054630),(75,127005338173480),(76,125906363392052),(81,67102393526067036200927352),(90,1148513574035103796),(92,95668518756404),(94,9335043388883103547537),(96,17114325164),(97,38388006873149258003284014),(98,720657313367621718),(99,38388006936220543641698364),(100,40545328237576083552701043664633593897),(103,38388006958739093413380140),(111,12483698833),(113,105561237291072),(114,69827377848407),(115,12214829110),(116,10537312308),(117,100063679152182),(118,571992889958408224),(121,77076695566629534834950196),(125,1148513573027610664),(126,1237124),(129,945856537599049875),(139,2064508),(143,69827377856572),(147,314469716896838773715000213548),(151,1148545463832142014),(155,4686036001857030864941),(156,8522967767039405908008),(158,8456708180),(161,4095636603756207259692),(165,999912929481638033),(171,68727664771117),(184,40545267353190028844833736699784069161),(191,463926292660953093),(194,69827377684527),(196,14905446628856175190060),(198,68727664787533),(200,90718635196456),(201,125905154768936),(211,572025877991956512),(224,127005875298344),(257,15089999660526313381934),(265,2072732),(273,35738289020960),(275,1148548762098712766),(282,9799016568),(303,1824070556141174862),(315,1787976884513071108),(318,69824827531296),(323,51682885672992),(331,16980115520),(335,21104030036375405529333700403168378912),(346,12282388532),(351,1908776),(352,139100905775156),(353,10134519928),(358,10134536324),(365,134151425646644),(385,950360136756658228),(393,8412287309745651982391),(395,1031427681042202664),(413,9002812817429047550013),(415,103363018915880),(419,4685941425715099918383),(420,66526561099861),(421,4095636601008770613294),(430,16980549684),(439,16443547700),(445,17114259508),(496,463922444504784918),(503,1099005318040232005),(504,936844940499099784),(508,720657313367621686),(522,21104030036375405381759747813491965984),(532,140202699489400),(537,139100503121972),(553,139098758209588),(554,1044961022799028276),(555,572004987136647223),(648,10738630791),(655,8486529200182671515712),(714,35738154770449),(719,15503843494),(794,69826370822199),(797,139102852333772),(798,562985690569449504),(799,779210707002597512),(806,16980033590),(821,16980410468),(867,1143983580826493013),(876,1783483730447679532),(877,51683221053457),(914,3318097),(943,571992890495279121),(979,999919526551462038),(1023,50583239761952),(1094,69827377741886),(1121,3837377684775725506565),(1161,8523571262),(1170,10134519894),(1176,69827377725500),(1185,572008834085085206),(1219,69827377856604),(1246,1148553160883396798),(1264,68727664713788),(1269,572008833883758630),(1319,69827377872958),(1333,69825095966752),(1336,37480611392548597437677612),(1412,468400752277233669),(1434,562985691509088288),(1447,14631444600),(1449,6752310062980900307046),(1450,572025877991792695),(1455,292764215503298592),(1472,69827377872990),(1542,571992890495352854),(1543,234198726703366148),(1613,14905541226988472623148),(1628,234199826416320516),(1668,906210193720700407676339077161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x54c11384550145 0x1dda015c0010182 0x15f42e380df0db6 0x131426b8429169e) (w 0x2d410a85a30056 0x155c3cb80e9004a 0x4426802f096a 0x213440b8457110a)) (q (w 0x3200bc017000a 0x38c29f82970326 0x207c0178003105e 0x2092006c001002a) (w 0x1514241898707de 0x20bc071836f001a 0x207c034802f0006 0x140008015052e))) (q (q (w 0x400b8023002e 0x40aa80f2801b 0x8e000835c802f 0xad2012c00106dd) (w 0x4160402b8002 0xde000837a805b 0x303a01cc00114e1 0x404c403b8002)) (q (w 0x1060008cb8807f 0x2e2021c0010865 0x422940478002 0x13e000808e8097) (w 0xc0a028c0010185 0x407440538002 0x166000819280af 0x13200ac0010029)))) (q (q (q (w 0x40c8404d8002 0xd6000803480b7 0xc5a02ec00105b5 0x419f405f8002) (w 0x18e00080fa80c3 0x322032c00102e1 0x402a40678002 0xc9c19781428003)) (q (w 0x156063888d149e 0x217a034c13d1099 0x7a035c85b0006 0x164012803f00ba) (w 0x17c02c8007001a 0x15c3cb4007801a 0x21d40198884803f 0x1a4003800d009e))) (q (q (w 0x34021878a8067 0x9cc13c8126807f 0xeb408f83a71262 0x1a401f81170676) (w 0x1c015802509ea 0x9f2012c00d006a 0xca01fc00d006a 0x34012803f006e)) (q (w 0x15140714005800a 0x13c00a88251056 0x160028007001a 0x102003c34b0c69) (w 0x2c2417881e3008a 0x402a8485034a 0x441b38857096a 0x3625f801a8003))))) (q (q (q (q (w 0x7200dc4b30ffd 0xb40258061124a 0x184062401d80ae 0x18044f08323010a) (w 0x15c0a9801d022e 0x45431d401d8f1a 0x12ac2cf81310062 0x230c0208855090a)) (q (w 0x173c02481a30356 0xd9c328894313d6 0x1dbc0ac88530a8e 0x210c410801d0ebe) (w 0x14016805710b6 0xe40088006804b 0xe9c07682230036 0x151c1b3891310ae))) (q (q (w 0x18ea003c00510a6 0x363d3814b001a 0x167c25f84bd0c75 0x18fc1f88067017a) (w 0x19442a802308f6 0x8c429885b0a8e 0x2f2008c005005a 0x11ec1f8800b097a)) (q (w 0xec242400b84e2 0xbc401082b10352 0xd9c07780fd181a 0x2c008800c8043) (w 0x8402b81590102 0x1314267800709ba 0x1dbc1b38117004a 0x210c410801d0ebe)))) (q (q (q (w 0x151c000400790b6 0x4003878c8003 0x210c4108853003a 0x1052000c00510b6) (w 0x29ac30084b502ae 0x45c021878c800f 0x74076801b000e 0x4406803510ae)) (q (w 0x600a88431042 0x1e00283131045 0x45c005c0830001 0x465aa8000801b) (w 0xdac09b80cf00a1 0x147c4468b81068e 0x145400084cd1056 0x34008800509da))) (q (q (w 0x4e2003c001000e 0x414b884706ce 0x40178117000e 0x42402d82cc801b) (w 0x15c0a980470a22 0x21404b8787010a 0x340008b55104a 0x10c1094007800e)) (q (w 0x36003811701ce 0x326c067872500f9 0x158c2c88137031a 0x13b44468b8106c6) (w 0x4630084cd0a82 0x203c01a81a71089 0xfe2008c0050022 0x25c023815300b6)))))) (q (q (q (q (q (w 0x6e02b8811010a 0x642668287108d 0x9a00ec4cd006a 0x46008801d0036) (w 0x14411854101c5 0x6c00c88248037 0x462668011100e 0x205c01a827d1099)) (q (w 0x400680111056 0x15440494007800e 0x10c326800b0052 0x1c08b866b0a8e) (w 0x4017881f109a 0x2e08b8213000a 0x6340c2863d053d 0x407284cd0c02))) (q (q (w 0x203c2a380ea801b 0x45aa800d006a 0x40c11a400d800a 0x54c07f80530212) (w 0x115c00f88170f2e 0x6000800d109a 0x208c415854701c5 0x1c0058001000a)) (q (w 0xc4354001802a 0x1e000800510ce 0x1a2005c00100d5 0x2c00385410012) (w 0xafc00740078002 0x42416180f900b6 0x21402b81530a22 0x3600385150f2e)))) (q (q (q (w 0x2212007c4cb07c1 0x40068007006e 0x36000885e800f 0x132008c00110a1) (w 0x1b1c1a4848307a2 0x44002800110d6 0xc000881b001a 0x25c0318796801b)) (q (w 0x22140038871010a 0x21d2006c001001a 0x2d4a008c0010006 0xac00881c101fe) (w 0x4600680070002 0x44442803d10e1 0x1e0008007001a 0x1a006c00100d1))) (q (q (w 0x24035401196be 0x34442886b0a8e 0x2600280070002 0x4003800f1a11) (w 0x40bf82768003 0x2cd410186d90e9e 0x53c2ca863d0022 0x60068007005e)) (q (w 0x3e040847b002d 0x4a008c2870019 0x6244de812f04be 0x132c1d585f906be) (w 0x166c2a88011098e 0x53c31e800110e2 0x21dc007877704fe 0x1c001802f10ce))))) (w 0xc3cb8005001a 0xc40b800b1056 0x5400480370012 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h15 h28 h33 h41 h44 h48 h58 h59 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4047 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u108 (R u100 Z1861 100) 108),(R u57 Z3106 57)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4161,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R Z1205 u56 56),Z2135,Z3325⟩,⟨(R u76 Z546 76),Z1393,(R (R Z2562 u58 58) u178 178),Z3633⟩,⟨Z901,(R u79 Z1585 79),(R u120 Z2793 120),(R Z3943 u14 14)⟩⟩,⟨⟨⟨Z35,(R Z4069 u107 107),Z35,Z35⟩,(R u21 Z1077 21),Z1905,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R u120 Z1227 120),(R u101 Z2311 101),Z3420⟩,⟨Z702,Z1496,Z2613,Z3670⟩,⟨Z934,Z1614,(R u120 Z2840 120),Z3983⟩⟩,⟨⟨⟨Z87,Z4102,Z87,Z87⟩,(R u85 Z1111 85),Z1957,Z3209⟩,⟨(R u1 Z408 1),Z1288,(R (R Z2376 u106 106) u112 112),Z3491⟩,⟨(R u79 Z771 79),Z1532,Z2649,Z3816⟩,⟨Z971,(R Z1657 u92 92),(R u120 Z2905 120),Z4005⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R u85 Z1159 85),(R u101 Z1999 101),Z3260⟩,⟨(R u76 Z486 76),Z1341,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3545⟩,⟨(R u76 Z815 76),Z1554,(R u37 (R u21 Z2710 21) 37),Z3898⟩,⟨(R (R Z1013 u28 28) u148 148),Z1782,(R u121 Z2935 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u57 Z3118 57)⟩,⟨Z284,(R u120 Z1215 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3351⟩,⟨(R (R u76 Z612 76) u92 92),(R u21 Z1456 21),Z2588,Z3641⟩,⟨Z908,(R u79 Z1589 79),Z2797,(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1082 21),(R u37 Z1910 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z353,(R u57 Z1239 57),Z2325,Z3428⟩,⟨Z715,Z1507,(R (R Z2619 u59 59) u179 179),Z3746⟩,⟨Z944,(R (R Z1630 u64 64) u160 160),Z2850,Z3987⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4118 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z3227⟩,⟨(R (R Z429 u41 41) u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u48 Z2385 48),Z3498⟩,⟨(R u79 Z775 79),Z1538,(R (R Z2668 u36 36) u56 56),Z3822⟩,⟨Z982,(R u101 (R u65 Z1703 65) 101),(R u120 Z2909 120),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4146,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u85 Z1169 85),(R u48 Z2020 48),(R u120 Z3292 120)⟩,⟨(R u76 Z497 76),Z1358,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3599⟩,⟨(R u21 (R u1 Z847 1) 21),Z1562,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z1021,(R (R Z1788 u33 33) u36 36),(R u121 Z2939 121),(R Z4031 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z3138 121)⟩,⟨Z291,Z1219,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3359⟩,⟨(R u79 Z645 79),(R Z1470 u157 157),Z2592,Z3647⟩,⟨Z923,(R u79 Z1596 79),Z2823,(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4082 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),(R u37 Z1915 37),Z3197⟩,⟨Z395,(R u57 Z1251 57),Z2335,Z3447⟩,⟨Z720,Z1518,Z2640,Z3767⟩,⟨Z956,Z1640,(R u120 Z2889 120),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4123 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),Z1322,Z2394,Z3505⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1542,(R u120 (R u100 Z2679 100) 120),Z3854⟩,⟨Z989,Z1732,(R u57 Z2925 57),Z4015⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4151 u124 124),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1182,(R u100 Z2044 100),(R (R Z3313 u112 112) u124 124)⟩,⟨Z528,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3604⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1576 u15 15),Z2753,Z3910⟩,⟨(R Z1036 u92 92),(R u100 Z1845 100),(R u121 Z2977 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u101 Z1896 101),Z3158⟩,⟨(R Z298 u69 69),(R u120 Z1223 120),(R u37 Z2290 37),Z3412⟩,⟨Z651,(R u85 Z1482 85),Z2604,Z3663⟩,⟨Z927,Z1601,(R Z2830 u56 56),(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4093,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u101 Z1937 101),Z3205⟩,⟨Z403,(R u121 Z1271 121),Z2346,Z3471⟩,⟨(R u79 Z757 79),(R Z1526 u14 14),Z2644,Z3793⟩,⟨Z967,(R Z1653 u92 92),(R u120 Z2895 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),(R u101 Z1988 101),Z3246⟩,⟨Z479,(R Z1337 u92 92),(R u79 Z2428 79),Z3521⟩,⟨(R u79 (R u76 Z808 76) 79),Z1546,(R u120 Z2686 120),Z3870⟩,⟨Z995,(R u100 Z1751 100),(R u121 Z2931 121),Z4019⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4157 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1193,(R u120 Z2053 120),Z3320⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1389 u92 92),Z2551,Z3611⟩,⟨Z896,Z1580,(R Z2777 u56 56),Z3916⟩,⟨(R Z1040 u92 92),(R u108 (R u100 Z1853 100) 108),(R u121 Z3036 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1049 21),(R u108 (R u100 Z1864 100) 108),(R u57 Z3111 57)⟩,⟨⟨(R u100 Z186 100),(R Z4165 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1206 u56 56),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3326⟩,⟨(R u79 Z550 79),Z1447,(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨Z903,Z1586,(R u120 Z2794 120),(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z343 79),(R u120 Z1228 120),(R u101 Z2313 101),Z3424⟩,⟨Z705,Z1500,(R (R Z2615 u59 59) u179 179),Z3689⟩,⟨Z936,Z1620,(R u120 Z2841 120),Z3984⟩⟩,⟨⟨⟨Z88,(R (R Z4114 u106 106) u107 107),Z88,Z88⟩,(R u85 Z1112 85),Z1958,Z3210⟩,⟨(R u1 Z414 1),Z1294,(R (R Z2377 u106 106) u112 112),Z3493⟩,⟨(R u79 Z772 79),Z1533,Z2651,Z3817⟩,⟨Z972,(R Z1658 u92 92),(R u120 Z2906 120),Z4006⟩⟩,⟨⟨⟨Z147,Z4142,Z147,Z147⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z3261⟩,⟨(R u76 Z488 76),Z1352,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3546⟩,⟨Z830,Z1557,(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R (R Z1014 u28 28) u148 148),Z1784,(R u121 Z2936 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4054 u106 106),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1060 85),(R u37 Z1876 37),Z3129⟩,⟨Z287,Z1216,Z2188,Z3352⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1458 21),Z2589,Z3642⟩,⟨Z920,(R u79 Z1591 79),Z2799,(R (R Z3950 u14 14) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),(R u37 Z1911 37),Z3187⟩,⟨Z370,(R u57 Z1242 57),Z2329,Z3430⟩,⟨Z717,Z1511,(R (R Z2620 u59 59) u179 179),Z3752⟩,⟨Z945,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2851,Z3988⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4119 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u37 Z1969 37),Z3231⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u48 Z2387 48),Z3500⟩,⟨(R u79 Z776 79),Z1539,(R (R Z2670 u36 36) u56 56),Z3823⟩,⟨Z983,(R u101 (R u65 Z1704 65) 101),(R u120 Z2910 120),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4147,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1170 85),(R u48 Z2026 48),Z3294⟩,⟨(R u76 Z499 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2488,Z3601⟩,⟨(R u21 (R u1 Z849 1) 21),Z1566,(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨Z1022,(R u100 Z1797 100),(R u121 Z2941 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u101 Z1890 101),(R u121 Z3143 121)⟩,⟨Z293,Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u79 Z647 79),(R u85 Z1475 85),Z2593,Z3649⟩,⟨Z924,Z1597,Z2824,(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4084 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u101 Z1933 101),Z3200⟩,⟨Z400,Z1256,(R u48 Z2340 48),Z3449⟩,⟨Z721,(R Z1521 u14 14),Z2641,Z3769⟩,⟨Z957,Z1641,(R u120 Z2892 120),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4125 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z455,Z1331,Z2399,Z3506⟩,⟨(R u79 (R u76 Z804 76) 79),Z1543,(R u120 Z2680 120),Z3866⟩,⟨Z990,(R (R Z1734 u33 33) u36 36),(R u57 Z2927 57),Z4016⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4152,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1187,(R u120 Z2047 120),Z3317⟩,⟨Z532,(R (R Z1367 u59 59) u155 155),Z2537,Z3608⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1577 u15 15),Z2770,Z3911⟩,⟨(R Z1037 u92 92),(R u108 (R u100 Z1846 100) 108),(R u121 Z2979 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R u101 Z1898 101),Z3166⟩,⟨(R (R Z326 u5 5) u15 15),(R u120 Z1224 120),(R (R Z2299 u41 41) u173 173),Z3415⟩,⟨Z654,(R u85 Z1484 85),Z2606,Z3665⟩,⟨Z929,Z1606,(R u120 Z2837 120),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u101 Z1938 101),Z3206⟩,⟨Z404,(R u121 Z1274 121),(R Z2354 u14 14),Z3473⟩,⟨(R u79 Z764 79),Z1527,Z2645,Z3800⟩,⟨Z968,(R Z1654 u92 92),(R u120 Z2899 120),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4130 u107 107) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),(R u101 Z1995 101),Z3247⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1338 u92 92),(R (R Z2429 u107 107) u112 112),Z3522⟩,⟨(R u79 (R u76 Z809 76) 79),Z1550,(R u100 Z2689 100),Z3871⟩,⟨Z996,(R u100 Z1754 100),(R u121 Z2932 121),Z4021⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4158,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1194,(R u120 (R u100 Z2056 100) 120),Z3321⟩,⟨(R u76 Z541 76),(R Z1390 u92 92),Z2553,Z3612⟩,⟨Z897,(R u79 Z1582 79),(R u120 Z2790 120),Z3917⟩,⟨(R Z1041 u92 92),(R u108 (R u100 Z1855 100) 108),(R u121 Z3038 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4049,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1050 21),(R u100 Z1867 100),(R u57 Z3112 57)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4166 u124 124),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1213,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3327⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),(R (R Z2565 u58 58) u178 178),Z3637⟩,⟨Z904,(R u79 Z1587 79),(R u120 Z2795 120),(R Z3945 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4072,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z346 79),Z1229,(R u101 Z2317 101),Z3425⟩,⟨Z706,Z1501,(R (R Z2616 u59 59) u179 179),Z3694⟩,⟨Z941,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2842 120),Z3985⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4116 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1128,(R u37 Z1959 37),Z3211⟩,⟨(R u1 Z417 1),Z1296,Z2382,Z3495⟩,⟨(R u79 Z773 79),Z1536,Z2656,Z3818⟩,⟨Z979,(R u101 (R u65 Z1692 65) 101),(R u120 Z2907 120),Z4007⟩⟩,⟨⟨⟨Z153,Z4143,Z153,Z153⟩,(R u85 Z1167 85),Z2009,Z3262⟩,⟨Z491,Z1353,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3560⟩,⟨(R u21 (R u1 Z836 1) 21),Z1558,(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨(R (R Z1015 u28 28) u148 148),Z1785,(R u121 Z2937 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4055 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u37 Z1879 37),(R u121 Z3132 121)⟩,⟨Z288,(R u120 Z1217 120),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3353⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u21 Z1461 21),Z2590,Z3644⟩,⟨Z921,Z1592,Z2804,(R (R Z3951 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1084 21),(R u37 Z1912 37),Z3192⟩,⟨(R Z376 u136 136),(R u57 Z1245 57),(R u48 Z2330 48),Z3441⟩,⟨Z718,Z1513,Z2627,Z3756⟩,⟨Z946,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2852,Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4121 u106 106) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u48 Z2388 48),Z3501⟩,⟨Z777,Z1540,(R u120 Z2674 120),Z3824⟩,⟨Z985,Z1712,(R u120 Z2911 120),Z4013⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4148,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1171 85),(R (R Z2034 u36 36) u56 56),(R u120 Z3299 120)⟩,⟨Z502,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3602⟩,⟨(R u85 (R u65 Z862 65) 85),Z1571,(R u101 (R u85 Z2745 85) 101),(R Z3907 u106 106)⟩,⟨Z1027,(R u100 Z1801 100),(R u121 Z2943 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u121 Z3144 121)⟩,⟨(R Z296 u69 69),(R u120 Z1221 120),(R u37 Z2278 37),Z3384⟩,⟨(R u79 Z648 79),(R u85 Z1478 85),Z2594,Z3651⟩,⟨Z925,(R u79 Z1598 79),(R Z2827 u56 56),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z3201⟩,⟨Z401,(R u121 Z1265 121),(R u48 Z2341 48),Z3469⟩,⟨Z722,(R Z1524 u14 14),Z2642,Z3773⟩,⟨Z959,Z1646,(R u120 Z2893 120),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4126 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R (R Z3237 u59 59) u191 191)⟩,⟨Z459,(R Z1335 u92 92),(R Z2408 u15 15),Z3517⟩,⟨(R u79 Z805 79),Z1544,(R u100 Z2683 100),Z3867⟩,⟨Z992,(R (R Z1735 u33 33) u36 36),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4017⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4153,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1188,(R u120 (R u100 Z2049 100) 120),Z3318⟩,⟨(R (R Z533 u12 12) u15 15),Z1387,Z2541,Z3609⟩,⟨Z883,(R Z1578 u15 15),Z2771,Z3913⟩,⟨Z1038,(R u108 (R u100 Z1849 100) 108),(R u121 Z2981 121),(R Z4039 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),Z3167⟩,⟨(R u79 Z331 79),Z1225,(R u101 Z2304 101),Z3417⟩,⟨(R u79 Z660 79),(R u85 Z1487 85),Z2607,Z3666⟩,⟨Z930,Z1608,(R u120 Z2838 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u101 Z1939 101),Z3207⟩,⟨Z405,(R u121 Z1277 121),Z2365,Z3488⟩,⟨(R u79 Z765 79),Z1529,Z2646,Z3810⟩,⟨Z969,(R Z1655 u92 92),(R u120 Z2900 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z3258⟩,⟨(R (R Z481 u12 12) u14 14),Z1339,(R u48 Z2439 48),Z3524⟩,⟨(R u79 Z811 79),Z1551,(R u120 (R u100 Z2692 100) 120),Z3872⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1763 u106 106),(R u121 Z2933 121),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4159,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1196,(R u121 Z2109 121),Z3322⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1391 u92 92),Z2557,Z3613⟩,⟨Z898,Z1583,(R u120 Z2791 120),(R Z3941 u14 14)⟩,⟨(R u21 Z1044 21),(R u100 Z1857 100),(R u121 Z3040 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4050,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1053 21),(R u37 Z1873 37),(R u57 Z3117 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4167,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1214,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3328⟩,⟨(R u108 (R u76 Z595 76) 108),(R u21 Z1452 21),(R (R Z2567 u58 58) u178 178),Z3639⟩,⟨Z906,Z1588,Z2796,(R Z3946 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4073,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z349 u69 69),Z1235,(R u101 Z2320 101),Z3427⟩,⟨Z713,Z1504,(R (R Z2618 u59 59) u179 179),Z3696⟩,⟨Z943,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2849,Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4117 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z1960 37),Z3226⟩,⟨(R u1 Z420 1),Z1305,(R u48 Z2383 48),Z3496⟩,⟨(R u79 Z774 79),Z1537,Z2662,Z3820⟩,⟨Z980,(R u101 (R u65 Z1698 65) 101),(R u120 Z2908 120),Z4008⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4145 u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1168 85),Z2011,Z3263⟩,⟨(R u76 Z496 76),Z1355,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3598⟩,⟨(R u21 (R u1 Z842 1) 21),Z1560,(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨Z1016,(R (R Z1787 u33 33) u36 36),(R u121 Z2938 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u37 Z1880 37),(R u121 Z3137 121)⟩,⟨Z290,(R u120 Z1218 120),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3357⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1462 21),Z2591,Z3645⟩,⟨Z922,(R u79 Z1595 79),Z2806,(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4078,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1085 21),(R u37 Z1913 37),Z3196⟩,⟨Z392,(R u57 Z1248 57),(R u48 Z2332 48),Z3445⟩,⟨Z719,Z1515,Z2632,Z3765⟩,⟨Z954,Z1634,(R u120 Z2888 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4122 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u37 Z1971 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u48 Z2390 48),Z3503⟩,⟨(R u48 Z797 48),Z1541,(R u100 Z2676 100),Z3825⟩,⟨Z988,Z1729,(R u57 Z2923 57),Z4014⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4149,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1180,(R u120 (R u100 Z2043 100) 120),(R u120 Z3305 120)⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2511 u33 33),Z3603⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1574 u15 15),(R u101 (R u85 Z2746 85) 101),(R Z3908 u107 107)⟩,⟨Z1028,(R Z1817 u107 107),(R u121 Z2945 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u121 Z3150 121)⟩,⟨(R Z297 u69 69),Z1222,(R u37 Z2284 37),Z3385⟩,⟨Z650,(R u85 Z1481 85),Z2600,Z3661⟩,⟨Z926,(R u79 Z1599 79),(R Z2829 u56 56),(R (R Z3958 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z3202⟩,⟨Z402,(R u121 Z1268 121),(R u48 Z2343 48),Z3470⟩,⟨Z723,(R Z1525 u14 14),Z2643,Z3774⟩,⟨Z962,Z1647,(R u120 Z2894 120),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4127 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z3241⟩,⟨Z469,(R Z1336 u92 92),(R u79 Z2424 79),Z3519⟩,⟨(R u79 Z806 79),Z1545,(R u120 (R u100 Z2685 100) 120),Z3868⟩,⟨Z993,(R u100 Z1750 100),(R u121 Z2930 121),Z4018⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4156 u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1190,(R u100 Z2050 100),Z3319⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1388 u92 92),Z2547,Z3610⟩,⟨Z894,(R Z1579 u15 15),(R Z2776 u56 56),(R Z3915 u124 124)⟩,⟨(R Z1039 u92 92),(R u108 (R u100 Z1852 100) 108),(R (R Z2998 u106 106) u124 124),(R Z4040 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4068 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z3168⟩,⟨(R u79 Z334 79),(R u120 Z1226 120),(R u101 Z2310 101),Z3418⟩,⟨(R Z669 u69 69),(R u85 Z1488 85),Z2610,Z3668⟩,⟨Z932,Z1609,(R u120 Z2839 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R u101 Z1941 101),Z3208⟩,⟨Z406,(R u121 Z1280 121),Z2375,Z3489⟩,⟨(R u79 Z767 79),Z1530,Z2647,Z3811⟩,⟨Z970,Z1656,(R u120 Z2903 120),Z4004⟩⟩,⟨⟨⟨Z139,(R Z4132 u107 107),Z139,Z139⟩,(R u85 Z1158 85),(R u101 Z1998 101),Z3259⟩,⟨(R (R Z482 u12 12) u14 14),(R Z1340 u92 92),(R u48 Z2444 48),Z3525⟩,⟨(R u76 Z814 76),Z1553,Z2700,(R Z3896 u14 14)⟩,⟨(R (R Z1011 u28 28) u148 148),Z1765,(R u121 Z2934 121),(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4160,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1199,(R (R Z2112 u106 106) u107 107),Z3323⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1392 u92 92),Z2560,Z3632⟩,⟨Z899,Z1584,(R u120 Z2792 120),(R Z3942 u14 14)⟩,⟨(R u21 Z1045 21),(R u108 (R u100 Z1859 100) 108),Z3105,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
